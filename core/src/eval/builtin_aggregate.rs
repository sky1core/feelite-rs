// SPDX-License-Identifier: Apache-2.0
mod aggregate_sort;
mod variance;

#[cfg(test)]
mod tests;

use super::*;
use crate::{
    syntax::{Aggregate, Extremum, NumericAggregate},
    value::ValueLayout,
};
use feelite_decnum::{
    DecimalScale,
    fixed_division::mean_quotient,
    fixed_exact::{FixedExactDecimal, fixed_product},
    fixed_sqrt::sample_ratio,
    wide::{
        WideRead, borrow_fixed_wide,
        mean::{
            add_aligned_to, decimal_alignment_steps, exponent_gap,
            limb_workspace::{SignedWords, scale_into},
            right_alignment, store_sum,
        },
    },
};
use std::cmp::Ordering;
use std::num::NonZeroU64;

fn issue(
    span: Span,
    name: &str,
    code: &'static str,
    message: &str,
    cause: &'static str,
) -> EvaluationFailure {
    semantic_stop(
        Diagnostic::new(span, code, message)
            .at_operation(name)
            .with_cause(cause),
    )
}

pub(super) enum BoundAggregate<'a> {
    EmptyExtremum,
    NumberExtremum(Extremum, &'a Number, &'a [Value]),
    StringExtremum(Extremum, &'a Arc<str>, &'a [Value]),
    Numeric(NumericAggregate, &'a [Value]),
}

pub(super) fn inputs<'a>(
    operation: Aggregate,
    span: Span,
    args: BuiltinArguments<'a>,
    name: &str,
) -> EvaluationResult<BoundAggregate<'a>> {
    let invalid = |message| issue(span, name, "INVALID_ARGUMENT", message, NUMERIC_CAUSE);
    use crate::value::Kinds;
    let (values, kinds) = match args.values {
        [] => {
            return Err(issue(
                span,
                name,
                "INVALID_ARITY",
                "this function needs an input argument",
                NUMERIC_CAUSE,
            ));
        }
        [Value::Null] => return Err(invalid("null is not an aggregate input list")),
        [Value::List(list)] => (list.as_slice(), list.layout().child_kinds),
        values => (values, args.kinds),
    };
    match operation {
        Aggregate::Extremum(direction) => {
            let Some((first, tail)) = values.split_first() else {
                return Ok(BoundAggregate::EmptyExtremum);
            };
            let bound = match first {
                Value::Number(number) => BoundAggregate::NumberExtremum(direction, number, tail),
                Value::String(text) => BoundAggregate::StringExtremum(direction, text, tail),
                _ => return Err(invalid_extrema(span, name)),
            };
            if !kinds.fits(Kinds::of(first.kind())) {
                return Err(mixed_extrema(span, name));
            }
            Ok(bound)
        }
        Aggregate::Numeric(numeric) => {
            validate_numeric_inputs(values, kinds, args.values.len(), name, span)?;
            Ok(BoundAggregate::Numeric(numeric, values))
        }
    }
}

pub(super) fn evaluate_at_boundary(
    state: &mut Evaluation<'_, '_>,
    span: Span,
    bound: BoundAggregate<'_>,
    name: &str,
) -> EvaluationResult<Value> {
    let (numeric, values) = match bound {
        BoundAggregate::EmptyExtremum => return Ok(Value::Null),
        BoundAggregate::NumberExtremum(direction, first, tail) => {
            return Ok(Value::Number(
                number_extremum(direction, first, tail).clone(),
            ));
        }
        BoundAggregate::StringExtremum(direction, first, tail) => {
            return Ok(Value::String(Arc::clone(string_extremum(
                direction, first, tail,
            ))));
        }
        BoundAggregate::Numeric(numeric, values) => (numeric, values),
    };
    let mut boundary = AggregateBoundary { state, span, name };
    let limits = boundary.state.value_limits();
    let scale = boundary.state.automatic_scale;
    if values.is_empty() {
        return Ok(if numeric == NumericAggregate::Mode {
            Value::List(Collection::with_layout(Vec::new(), ValueLayout::empty()))
        } else {
            Value::Null
        });
    }
    if values.len() == 1 && numeric == NumericAggregate::Stddev {
        return Ok(Value::Null);
    }

    let (purpose, terms) = match numeric {
        NumericAggregate::Sum | NumericAggregate::Mean => {
            let purpose = if numeric == NumericAggregate::Sum {
                SumPurpose::Exact
            } else {
                SumPurpose::Rounded(NonZeroU64::MIN.saturating_add((values.len() - 1) as u64))
            };
            (
                purpose,
                prepare_terms(values.len(), values.iter().filter_map(Value::as_number)),
            )
        }
        NumericAggregate::Product => {
            let numbers = number_references(values);
            return product(numbers[0], &numbers[1..], name, span).map(Value::Number);
        }
        NumericAggregate::Median => {
            let mut numbers = number_references(values);
            aggregate_sort::sort(&mut numbers);
            let (higher, lower) = median_pair(&numbers);
            let Some(lower) = lower else {
                return Ok(Value::Number(higher.clone()));
            };
            (
                SumPurpose::Rounded(NonZeroU64::MIN.saturating_add(1)),
                prepare_terms(2, [lower, higher]),
            )
        }
        NumericAggregate::Mode => {
            let mut numbers = number_references(values);
            aggregate_sort::sort(&mut numbers);
            return mode(&numbers, limits.collection_size(), name, span);
        }
        NumericAggregate::Stddev => {
            let numbers = number_references(values);
            let plan = variance::Plan::prepare(&numbers);
            let (samples, alignment) = plan.alignment_dimensions();
            let units = samples.saturating_mul(wide_work_units(alignment));
            account_data(boundary.state, span, name, units)?;
            let (numerator, denominator) = plan.calculate();
            let radicand = coefficient_digits_bound(numerator.coefficient_words());
            account_data(boundary.state, span, name, wide_work_units(radicand))?;
            return stddev(numerator, denominator, scale, name, span);
        }
    };
    let total = boundary.expanded_sum(&terms, purpose)?;
    let result = match purpose {
        SumPurpose::Exact => store_sum(total),
        SumPurpose::Rounded(divisor) => mean_quotient::calculate(total, -scale.get(), divisor),
    }
    .map_err(|_| numeric::range_overflow(span, name))?;
    Ok(Value::Number(Number::from_exact(result)))
}

struct AggregateBoundary<'state, 'input, 'expr> {
    state: &'state mut Evaluation<'input, 'expr>,
    span: Span,
    name: &'state str,
}

impl<'state, 'input, 'expr> AggregateBoundary<'state, 'input, 'expr> {
    fn expanded_sum(
        &mut self,
        terms: &[FixedExactDecimal],
        purpose: SumPurpose,
    ) -> EvaluationResult<Wide> {
        if let (SumPurpose::Exact, [low, high]) = (purpose, terms)
            && feelite_decnum::fixed_exact::separated_fixed_sum_cannot_fit(
                exponent_gap(high.exponent, low.exponent).unsigned_abs(),
            )
        {
            return Err(numeric::range_overflow(self.span, self.name));
        }
        let mut bands =
            terms.chunk_by(|a, b| exponent_gap(b.exponent, a.exponent) < CARRY_SEPARATION);
        let Some(first) = bands.next() else {
            return Ok(Wide::default());
        };
        let mut scratch = Vec::new();
        let first = self.fold_band(first, &mut scratch)?;
        let Some(next) = bands.next() else {
            return Ok(first);
        };
        let mut survivors = Vec::with_capacity(terms.len());
        if !first.coefficient_words().is_empty() {
            survivors.push(first);
        }
        for band in std::iter::once(next).chain(bands) {
            let subtotal = self.fold_band(band, &mut scratch)?;
            if !subtotal.coefficient_words().is_empty() {
                survivors.push(subtotal);
            }
        }
        if matches!(purpose, SumPurpose::Exact) && separated_sum_cannot_fit(&survivors) {
            return Err(numeric::range_overflow(self.span, self.name));
        }
        let mut survivors = survivors.into_iter();
        let mut total = survivors.next().unwrap_or_default();
        for next in survivors {
            self.merge(&mut total, next.read(), &mut scratch)?;
        }
        Ok(total)
    }

    fn fold_band(
        &mut self,
        band: &[FixedExactDecimal],
        scratch: &mut Vec<u64>,
    ) -> EvaluationResult<Wide> {
        let mut total = Wide::default();
        for term in band {
            self.merge(&mut total, borrow_fixed_wide(term), scratch)?;
        }
        Ok(total)
    }

    fn merge(
        &mut self,
        lhs: &mut Wide,
        rhs: WideRead<'_>,
        scratch: &mut Vec<u64>,
    ) -> EvaluationResult<()> {
        let plan = right_alignment(lhs.read(), rhs);
        let lhs_words = lhs.coefficient_words();
        let rhs_words = rhs.coefficient_words();
        let digits_upper_bound =
            lhs_words.len().max(rhs_words.len()) as u128 * 20 + u128::from(plan.right_shift);
        if !lhs_words.is_empty() && wide_work_units(digits_upper_bound) != 0 {
            let width = coefficient_digits_bound(lhs_words)
                .max(coefficient_digits_bound(rhs_words) + u128::from(plan.right_shift));
            account_data(self.state, self.span, self.name, wide_work_units(width))?;
        }
        let right = rhs.signed_words();
        let words = if plan.right_shift == 0 {
            right.words
        } else {
            let steps = decimal_alignment_steps(u128::from(plan.right_shift)) as usize;
            scratch.resize(right.words.len() + steps, 0);
            let used = scale_into(right.words, plan.right_shift, scratch);
            &scratch[..used]
        };
        add_aligned_to(
            lhs,
            plan.exponent,
            SignedWords {
                words,
                negative: right.negative,
            },
        );
        Ok(())
    }
}

// For surviving bands in increasing disjoint exponent order, their upper
// subtotal is nonzero: the last band's minimum place dominates the total
// of all earlier operands. Every upper term is divisible by the second
// band's minimum place, while the lowest surviving subtotal is strictly
// smaller. Its exact padding and magnitude are bounded by its limb count
// without scanning or materializing the full cross-band coefficient.
fn separated_sum_cannot_fit(bands: &[Wide]) -> bool {
    let [low, next, ..] = bands else {
        return false;
    };
    let gap = feelite_decnum::wide::mean::exponent_gap(next.exponent(), low.exponent());
    let lower_digits = (low.coefficient_words().len() as u128) * 20;
    // Every limb contains at most twenty digits. A nonzero coefficient
    // therefore has fewer than lower_digits trailing zeros and magnitude
    // strictly less than half of 10^(lower_digits+1).
    feelite_decnum::fixed_exact::separated_exact_sum_cannot_fit(
        gap.unsigned_abs(),
        lower_digits + 1,
        lower_digits - 1,
    )
}

const CARRY_SEPARATION: i128 = 78 + 20;

fn coefficient_digits_bound(words: &[u64]) -> u128 {
    words.split_last().map_or(0, |(top, lower)| {
        let bits = lower.len() as u128 * 64 + u128::from(top.ilog2() + 1);
        // 30103/100000 is a strict upper bound on log10(2).
        (bits * 30_103).div_ceil(100_000)
    })
}

fn validate_numeric_inputs(
    values: &[Value],
    kinds: crate::value::Kinds,
    arg_count: usize,
    name: &str,
    span: Span,
) -> EvaluationResult<()> {
    use crate::{ValueKind, value::Kinds};
    let number_or_null = Kinds::nullable(ValueKind::Number);
    if !kinds.fits(number_or_null) {
        if matches!(values, [Value::List(single)] if arg_count == 1 && single.layout().child_kinds.fits(number_or_null))
        {
            return Err(EvaluationFailure::SubsetStop(
                Diagnostic::new(
                    span,
                    "SUBSET_UNSUPPORTED",
                    "this subset does not unwrap a list argument for this call",
                )
                .at_operation(name),
            ));
        }
        return Err(issue(
            span,
            name,
            "TYPE_MISMATCH",
            "argument types do not match this function",
            "",
        ));
    }
    if kinds.contains(ValueKind::Null) {
        return Err(issue(
            span,
            name,
            "INVALID_ARGUMENT",
            "numeric aggregation accepts numbers only",
            NUMERIC_CAUSE,
        ));
    }
    Ok(())
}

fn number_references(values: &[Value]) -> Vec<&Number> {
    let mut numbers = Vec::with_capacity(values.len());
    numbers.extend(values.iter().filter_map(Value::as_number));
    numbers
}

fn mixed_extrema(span: Span, name: &str) -> EvaluationFailure {
    issue(
        span,
        name,
        "INVALID_ARGUMENT",
        "extrema cannot mix incomparable element types",
        NUMERIC_CAUSE,
    )
}

fn invalid_extrema(span: Span, name: &str) -> EvaluationFailure {
    issue(
        span,
        name,
        "INVALID_ARGUMENT",
        "extrema need numeric or string elements",
        NUMERIC_CAUSE,
    )
}

impl Extremum {
    fn improves(self, order: Ordering) -> bool {
        match self {
            Self::Minimum => order == Ordering::Less,
            Self::Maximum => order == Ordering::Greater,
        }
    }
}

fn number_extremum<'a>(direction: Extremum, first: &'a Number, tail: &'a [Value]) -> &'a Number {
    let mut best = first;
    for number in tail.iter().filter_map(Value::as_number) {
        if direction.improves(number.compare(best).cmp(&0)) {
            best = number;
        }
    }
    best
}

fn string_extremum<'a>(
    direction: Extremum,
    first: &'a Arc<str>,
    tail: &'a [Value],
) -> &'a Arc<str> {
    use crate::comparison::without_trailing_nuls;
    let mut best = first;
    let mut best_key = without_trailing_nuls(first);
    for text in tail.iter().filter_map(|value| match value {
        Value::String(text) => Some(text),
        _ => None,
    }) {
        let key = without_trailing_nuls(text);
        if direction.improves(key.cmp(best_key)) {
            best = text;
            best_key = key;
        }
    }
    best
}

#[derive(Clone, Copy)]
enum SumPurpose {
    Exact,
    Rounded(NonZeroU64),
}

fn prepare_terms<'a>(
    count: usize,
    values: impl IntoIterator<Item = &'a Number>,
) -> Vec<FixedExactDecimal> {
    let mut terms = Vec::with_capacity(count);
    for value in values {
        let term = value.logical_operand();
        if !term.coefficient.is_zero() {
            terms.push(term);
        }
    }
    aggregate_sort::sort_exponents(&mut terms);
    terms
}

fn product(first: &Number, rest: &[&Number], name: &str, span: Span) -> EvaluationResult<Number> {
    let result = fixed_product(
        first.exact_operand(),
        rest.iter().map(|n| n.exact_operand()),
    )
    .map_err(|_| numeric::range_overflow(span, name))?;
    Ok(Number::from_exact(result))
}

fn median_pair<'a>(order: &[&'a Number]) -> (&'a Number, Option<&'a Number>) {
    let mid = order.len() / 2;
    let higher = order[mid];
    let lower = order.len().is_multiple_of(2).then(|| order[mid - 1]);
    (higher, lower)
}

fn mode(
    order: &[&Number],
    mut size: iteration_output::Size,
    name: &str,
    span: Span,
) -> EvaluationResult<Value> {
    let maximum = numeric_runs(order).map(|(_, n)| n).max().unwrap_or(0);
    let mut out = Vec::new();
    for (number, count) in numeric_runs(order) {
        if count == maximum {
            let value = Value::Number(number.clone());
            size.check_value(&value)
                .map_err(|limit| super::collection_size_limit(limit, span, name))?;
            out.push(value);
        }
    }
    Ok(Value::List(Collection::with_layout(
        out,
        size.collection_layout(),
    )))
}

fn numeric_runs<'a, 'n>(
    values: &'a [&'n Number],
) -> impl Iterator<Item = (&'n Number, usize)> + 'a {
    let mut rest = values;
    std::iter::from_fn(move || {
        let (&first, tail) = rest.split_first()?;
        let count = 1 + tail
            .iter()
            .take_while(|value| first.compare(value) == 0)
            .count();
        rest = &rest[count..];
        Some((first, count))
    })
}

fn stddev(
    numerator: variance::VarianceNumerator,
    denominator: NonZeroU64,
    scale: DecimalScale,
    name: &str,
    span: Span,
) -> EvaluationResult<Value> {
    let raw = sample_ratio(
        numerator.coefficient_words(),
        denominator,
        numerator.exponent(),
        scale,
    )
    .map_err(|_| numeric::range_overflow(span, name))?;
    Ok(Value::Number(Number::from_exact(raw)))
}

#[cfg(test)]
#[path = "../../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;

// For two samples, stddev(x, 2) = |x−2|/sqrt(2).
#[cfg(test)]
#[test]
fn stddev_preserves_sign_of_three_limb_padded_input() {
    use crate::{Declaration, Environment, Number, Shape, Value};
    use feelite_decnum::Uint256;

    let environment = Environment::from_declarations_with_automatic_rounding_scale(
        [Declaration::new("x", Shape::number())],
        12,
    )
    .unwrap();
    let program = environment.compile("stddev([x,2])").unwrap();
    for (negative, reference) in [
        (
            false,
            "0.70710678118654752440084436210484903928483593768847403658833986",
        ),
        (
            true,
            "2.12132034355964257320253308631454711785450781306542210976501960",
        ),
    ] {
        // The three-limb 10^39 at exponent -39 is ±1, preserving the original input.
        let magnitude = Uint256([6_873_995_514_006_732_800, 17_316_620_476_856_118_468, 2, 0]);
        let number = Number::from_fixed(magnitude, -39, negative);
        assert_eq!(number.exact_operand().negative(), negative);
        let input = environment
            .prepare_input([("x", Value::Number(number))])
            .unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        let text = result.as_number().unwrap().to_decimal_text(41).unwrap();
        general_decimal::assert_general(&text, reference, 12, "stddev with 10^39 cohort");
    }
}
