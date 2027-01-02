// SPDX-License-Identifier: Apache-2.0
mod aggregate_sort;
mod variance;

#[cfg(kani)]
mod aggregate_inputs_kani;
#[cfg(kani)]
mod sum_guard_kani;
#[cfg(test)]
mod tests;

use super::{builtin_binding::ItemDomain, *};
use crate::{
    syntax::{Aggregate, Extremum, NumericAggregate},
    value::{Kinds, ValueKind},
};
use feelite_decnum::{
    DecimalScale,
    fixed_compare::exact_decimal_order,
    fixed_division::mean_quotient,
    fixed_exact::{
        ExactDecimal, FixedExactDecimal, FixedExactError, MedianPositions, SumPath, fixed_product,
        median_positions, sum_by_width,
    },
    fixed_sqrt::sample_ratio,
    wide::{
        Wide, WideRead, borrow_fixed_wide,
        mean::{
            add_aligned_to, decimal_alignment_steps, exponent_gap,
            limb_workspace::{SignedWords, scale_into},
            right_alignment, store_sum,
        },
    },
};
use std::cmp::Ordering;
use std::num::{NonZeroU64, NonZeroU128};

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
) -> EvaluationResult<Option<BoundAggregate<'a>>> {
    let domain = match operation {
        Aggregate::Numeric(_) => ItemDomain::Number,
        Aggregate::Extremum(_) => ItemDomain::Comparable,
    };
    let Some((values, kinds)) = builtin_binding::call_items(span, name, args, domain)? else {
        return Ok(None);
    };
    let only = |kind| kinds.fits(Kinds::of(kind));
    let refused = || {
        if domain.takes(kinds) {
            Ok(None)
        } else {
            Err(builtin_binding::item_type_error(span, name, args, domain))
        }
    };
    Ok(Some(match operation {
        Aggregate::Numeric(numeric) if only(ValueKind::Number) => {
            BoundAggregate::Numeric(numeric, values)
        }
        Aggregate::Numeric(_) => return refused(),
        Aggregate::Extremum(direction) => match values.split_first() {
            None => BoundAggregate::EmptyExtremum,
            Some((Value::Number(first), tail)) if only(ValueKind::Number) => {
                BoundAggregate::NumberExtremum(direction, first, tail)
            }
            Some((Value::String(first), tail)) if only(ValueKind::String) => {
                BoundAggregate::StringExtremum(direction, first, tail)
            }
            Some(_) => return refused(),
        },
    }))
}

pub(super) fn evaluate(
    state: &mut super::Evaluation<'_>,
    bound: BoundAggregate<'_>,
    span: Span,
    name: &str,
) -> EvaluationResult<Value> {
    let scale = state.automatic_scale;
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
    if values.is_empty() {
        return if numeric == NumericAggregate::Mode {
            state.list(span, name, Vec::new())
        } else {
            Ok(Value::Null)
        };
    }
    if values.len() == 1 && numeric == NumericAggregate::Stddev {
        return Ok(Value::Null);
    }

    let result = match numeric {
        NumericAggregate::Sum | NumericAggregate::Mean => {
            let purpose = if numeric == NumericAggregate::Sum {
                SumPurpose::Exact
            } else {
                SumPurpose::Rounded(NonZeroU64::MIN.saturating_add((values.len() - 1) as u64))
            };
            aggregate_sum(
                values.len(),
                values.iter().filter_map(Value::as_number),
                purpose,
                scale,
            )
        }
        NumericAggregate::Product => {
            return product(&mut state.wide_slots, values, name, span).map(Value::Number);
        }
        NumericAggregate::Median => {
            let (higher, lower) = median_pair(values);
            let Some(lower) = lower else {
                return Ok(Value::Number(higher.clone()));
            };
            aggregate_sum(
                2,
                [lower, higher].into_iter(),
                SumPurpose::Rounded(NonZeroU64::MIN.saturating_add(1)),
                scale,
            )
        }
        NumericAggregate::Mode => {
            let mut numbers = number_references(values);
            aggregate_sort::sort(&mut numbers);
            return mode(state, &numbers, name, span);
        }
        NumericAggregate::Stddev => {
            let (numerator, denominator) =
                variance::Plan::prepare(values.len(), values.iter().filter_map(Value::as_number))
                    .calculate();
            return stddev(
                &mut state.wide_slots,
                numerator,
                denominator,
                scale,
                name,
                span,
            );
        }
    }
    .map_err(|_| numeric::range_overflow(span, name))?;
    numeric::store_exact(&mut state.wide_slots, span, name, result).map(Value::Number)
}

#[inline]
fn aggregate_sum<'a>(
    count: usize,
    numbers: impl Iterator<Item = &'a Number> + Clone,
    purpose: SumPurpose,
    scale: DecimalScale,
) -> Result<ExactDecimal, FixedExactError> {
    let operands = numbers.clone().map(|number| number.exact_operand_ref());
    match sum_by_width(operands) {
        SumPath::Scalar(total) => match purpose {
            SumPurpose::Exact => total.exact(),
            SumPurpose::Rounded(divisor) => total.rounded(divisor, scale),
        },
        SumPath::Expanded => {
            let terms = prepare_terms(count, numbers);
            let total = expanded_sum(&terms, purpose)?;
            match purpose {
                SumPurpose::Exact => store_sum(total),
                SumPurpose::Rounded(divisor) => {
                    mean_quotient::calculate(total, -scale.get(), divisor)
                }
            }
            .map(ExactDecimal::from_fixed)
        }
    }
}

fn expanded_sum(terms: &[FixedExactDecimal], purpose: SumPurpose) -> Result<Wide, FixedExactError> {
    if let (SumPurpose::Exact, [low, high]) = (purpose, terms)
        && feelite_decnum::fixed_exact::separated_fixed_sum_cannot_fit(
            exponent_gap(high.exponent, low.exponent).unsigned_abs(),
        )
    {
        return Err(FixedExactError::Unrepresentable);
    }
    let mut bands = terms.chunk_by(|a, b| exponent_gap(b.exponent, a.exponent) < CARRY_SEPARATION);
    let Some(first) = bands.next() else {
        return Ok(Wide::default());
    };
    let mut scratch = Vec::new();
    let first = fold_band(first, &mut scratch);
    let Some(next) = bands.next() else {
        return Ok(first);
    };
    let mut survivors = Vec::with_capacity(terms.len());
    if !first.coefficient_words().is_empty() {
        survivors.push(first);
    }
    for band in std::iter::once(next).chain(bands) {
        let subtotal = fold_band(band, &mut scratch);
        if !subtotal.coefficient_words().is_empty() {
            survivors.push(subtotal);
        }
    }
    if matches!(purpose, SumPurpose::Exact) && separated_sum_cannot_fit(&survivors) {
        return Err(FixedExactError::Unrepresentable);
    }
    let mut survivors = survivors.into_iter();
    let mut total = survivors.next().unwrap_or_default();
    for next in survivors {
        merge(&mut total, next.read(), &mut scratch);
    }
    Ok(total)
}

fn fold_band(band: &[FixedExactDecimal], scratch: &mut Vec<u64>) -> Wide {
    let mut total = Wide::default();
    for term in band {
        merge(&mut total, borrow_fixed_wide(term), scratch);
    }
    total
}

fn merge(lhs: &mut Wide, rhs: WideRead<'_>, scratch: &mut Vec<u64>) {
    let plan = right_alignment(lhs.read(), rhs);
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

fn number_references(values: &[Value]) -> Vec<&Number> {
    let mut numbers = Vec::with_capacity(values.len());
    numbers.extend(values.iter().filter_map(Value::as_number));
    numbers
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
    let mut best_operand = first.exact_operand_ref();
    for number in tail.iter().filter_map(Value::as_number) {
        let operand = number.exact_operand_ref();
        if direction.improves(exact_decimal_order(operand, best_operand).cmp(&0)) {
            best = number;
            best_operand = operand;
        }
    }
    best
}

fn string_extremum<'a>(
    direction: Extremum,
    first: &'a Arc<str>,
    tail: &'a [Value],
) -> &'a Arc<str> {
    let mut best = first;
    for text in tail.iter().filter_map(|value| match value {
        Value::String(text) => Some(text),
        _ => None,
    }) {
        if direction.improves(crate::comparison::compare_strings(text, best)) {
            best = text;
        }
    }
    best
}

#[derive(Clone, Copy)]
enum SumPurpose {
    Exact,
    Rounded(NonZeroU64),
}

fn nonzero_terms<'a>(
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
    terms
}

fn prepare_terms<'a>(
    count: usize,
    values: impl IntoIterator<Item = &'a Number>,
) -> Vec<FixedExactDecimal> {
    let mut terms = nonzero_terms(count, values);
    aggregate_sort::sort_exponents(&mut terms);
    terms
}

fn product(
    slots: &mut WideSlots,
    values: &[Value],
    name: &str,
    span: Span,
) -> EvaluationResult<Number> {
    let operands = values
        .iter()
        .filter_map(|value| value.as_number().map(|number| number.exact_operand_ref()));
    let result = fixed_product(operands).map_err(|_| numeric::range_overflow(span, name))?;
    numeric::store_exact(slots, span, name, result)
}

fn median_pair(values: &[Value]) -> (&Number, Option<&Number>) {
    let operands = values.iter().map(|value| {
        value
            .as_number()
            .expect("numeric aggregate input")
            .exact_operand_ref()
    });
    let MedianPositions { higher, lower } = median_positions(operands, values.len());
    let at = |position: usize| {
        values[position]
            .as_number()
            .expect("numeric aggregate input")
    };
    (at(higher), lower.map(at))
}

fn mode(
    state: &mut super::Evaluation<'_>,
    order: &[&Number],
    name: &str,
    span: Span,
) -> EvaluationResult<Value> {
    let maximum = numeric_runs(order).map(|(_, n)| n).max().unwrap_or(0);
    let rows = numeric_runs(order)
        .filter(|(_, count)| *count == maximum)
        .map(|(number, _)| Value::Number(number.clone()))
        .collect();
    state.list(span, name, rows)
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
    slots: &mut WideSlots,
    numerator: variance::VarianceNumerator,
    denominator: NonZeroU128,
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
    numeric::store(slots, span, name, raw).map(Value::Number)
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
        let number = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            magnitude,
            -39,
            negative,
        );
        assert_eq!(number.exact_operand().negative(), negative);
        let input = environment
            .prepare_input([("x", Value::Number(number))])
            .unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        let text = result.as_number().unwrap().to_decimal_text().unwrap();
        general_decimal::assert_general(&text, reference, 12, "stddev with 10^39 cohort");
    }
}

#[cfg(test)]
#[test]
fn stddev_publishes_general_values_across_the_eight_word_boundary() {
    use crate::{Declaration, Environment, Shape, Value};

    let environment = Environment::from_declarations_with_automatic_rounding_scale(
        [Declaration::new("x", Shape::number())],
        0,
    )
    .unwrap();
    let max = Value::new_number(&"9".repeat(38)).unwrap();
    let input = environment.prepare_input([("x", max)]).unwrap();
    for (samples, floor) in [
        (12, 28_867_513_459_481_288_225_457_439_025_097_872_782_u128),
        (13, 27_735_009_811_261_456_100_917_086_672_849_968_817_u128),
        (135, 8_606_629_658_238_704_189_287_256_443_960_888_023_u128),
        (136, 8_574_929_257_125_441_868_932_577_761_096_445_700_u128),
        (137, 8_543_576_577_167_609_568_687_662_973_889_504_444_u128),
    ] {
        let source = format!(
            "stddev([0.{}1,{}])",
            "0".repeat(37),
            vec!["x"; samples - 1].join(",")
        );
        let program = environment.compile(&source).unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        let text = result.as_number().unwrap().to_decimal_text().unwrap();
        let actual = text.parse::<u128>().unwrap();
        assert!(
            (floor - 1..=floor + 2).contains(&actual),
            "samples={samples}, result={text}"
        );
    }
}

#[cfg(test)]
#[test]
fn stddev_rounds_finite_values_and_enforces_public_precision_across_eight_words() {
    use crate::{Declaration, Environment, Shape, Value, ValueEvaluationError};

    let environment = Environment::from_declarations_with_automatic_rounding_scale(
        [Declaration::new("x", Shape::number())],
        38,
    )
    .unwrap();
    const QUANTUM_RECIPROCAL: u128 = 10_u128.pow(38);
    for (r, positive, offset) in [
        (4_usize, false, 4),
        (4, true, 8),
        (12, false, 4),
        (12, true, 16),
    ] {
        let samples = r * r;
        let magnitude = QUANTUM_RECIPROCAL - offset;
        let integer = (magnitude / r as u128).to_string();
        let input = environment
            .prepare_input([("x", Value::new_number(&magnitude.to_string()).unwrap())])
            .unwrap();
        let sign = if positive { "" } else { "-" };
        for (small, publishable) in [(r / 4, true), (r / 2, true), (3 * r / 4, false)] {
            let source = format!(
                "stddev([{sign}0.{}{small},{}])",
                "0".repeat(37),
                vec!["x"; samples - 1].join(",")
            );
            let program = environment.compile(&source).unwrap();
            let result = program.evaluate_prepared_value(&input);
            if publishable {
                let value = result.unwrap();
                let text = value.as_number().unwrap().to_decimal_text().unwrap();
                assert_eq!(text, integer, "samples={samples}, t={sign}{small}e-38");
            } else {
                let Err(ValueEvaluationError::Diagnostic(diagnostic)) = result else {
                    panic!("expected a publication diagnostic for {source}, got {result:?}");
                };
                assert_eq!(diagnostic.code, "NUMBER_OVERFLOW", "{source}");
                assert_eq!(diagnostic.operation.as_ref(), "stddev", "{source}");

                let residual_source = format!("{source} - {integer}");
                let residual_program = environment.compile(&residual_source).unwrap();
                let residual = residual_program.evaluate_prepared_value(&input).unwrap();
                let text = residual.as_number().unwrap().to_decimal_text().unwrap();
                let residual_sign = if positive { "-" } else { "" };
                let expected = format!("{residual_sign}0.{}1", "0".repeat(37));
                assert_eq!(text, expected, "{residual_source}");
            }
        }
    }
}
