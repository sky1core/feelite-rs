#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent integer, rational, Decimal and FEEL subset expectations.

No evaluator output is used as an expected value. Arithmetic expectations
are recomputed with Python integers, Fraction and Decimal on each invocation.
Resources, stop precedence and ownership are checked by Rust integration tests.
"""
import argparse
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path
import json
import math
import random
import re
import subprocess
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
CASES = []
PUBLIC_MAGNITUDE_LIMIT = 10**38
SEMANTIC_ERROR = "NULL_WITH_ERROR"
PLAIN_JSON_NUMBER = re.compile(r"-?(?:0|[1-9][0-9]{0,37})(?:\.[0-9]{1,38})?")


def require(condition, message="oracle check failed"):
    if not condition:
        raise AssertionError(message)


# Arithmetic domain and range errors return a semantic null with a diagnostic.
# Hard evaluation failures use a separate outcome.
def add(source, expected, mode="exact", scale=19, kind="VALUE"):
    CASES.append((f"{mode}\t{scale}\t{source}", kind, expected))


def finite(value):
    value = Fraction(value)
    with localcontext() as ctx:
        ctx.prec = 180
        return Decimal(value.numerator) / Decimal(value.denominator)


def rounded(value, scale):
    # Integer quotient and remainder define half-even, independent of the
    # evaluator's decimal representation and long-division implementation.
    value = Fraction(value)
    sign = -1 if value < 0 else 1
    numerator = abs(value.numerator) * 10**scale
    quotient, remainder = divmod(numerator, value.denominator)
    if remainder * 2 > value.denominator or remainder * 2 == value.denominator and quotient % 2:
        quotient += 1
    return finite(Fraction(sign * quotient, 10**scale))


def literal(value):
    return format(finite(value), "f")


def transcendental_interval(operation, value):
    """Independent 200-digit Decimal enclosure, returned as exact rationals."""
    with localcontext() as ctx:
        ctx.prec = 200
        value = Decimal(value)
        if operation == "log":
            if value == 1:
                return Fraction(0), Fraction(0)
            result = value.ln()
        elif operation == "exp":
            if value == 0:
                return Fraction(1), Fraction(1)
            result = value.exp()
        else:
            raise ValueError(operation)
        return Fraction(ctx.next_minus(result)), Fraction(ctx.next_plus(result))


def valid_decimal_domain(candidate, digits):
    value = Fraction(candidate)
    # Magnitude and digit limits are independent of output spelling.
    if abs(value) >= 10**digits:
        return False
    ticks = value * 10**digits
    if ticks.denominator != 1:
        return False
    # Nonzero integer ticks imply magnitude >= 10^-digits. The normalized
    # coefficient, not the unstripped scaled integer, counts significant digits.
    magnitude = abs(ticks.numerator)
    while magnitude and magnitude % 10 == 0:
        magnitude //= 10
    return magnitude < 10**digits


def valid_public_number(candidate):
    return valid_decimal_domain(candidate, 38)


def valid_automatic_candidate(candidate, scale, on_grid):
    # The cutoff is about the mathematical result, not trailing zeroes in
    # the rounded output. Exact multiples of the automatic quantum are exempt.
    return (valid_decimal_domain(candidate, 76)
            and (on_grid or abs(candidate) < 10**(76-scale)))


def automatic_rounding(value, scale):
    value = Fraction(value)
    candidate = Fraction(rounded(value, scale))
    if not valid_automatic_candidate(candidate, scale, (value * 10**scale).denominator == 1):
        return SEMANTIC_ERROR, "NUMBER_OVERFLOW"
    return "VALUE", candidate


def add_automatic(source, value, scale, mode="exact", consumer=None):
    kind, expected = automatic_rounding(value, scale)
    if kind == "VALUE":
        kind, expected = exact_numeric_result(expected if consumer is None else consumer(expected))
    add(source, expected, mode=mode, scale=scale, kind=kind)


def valid_general_grid_value(candidate, unit):
    return (candidate / unit).denominator == 1 and valid_public_number(candidate)


def exact_numeric_result(value):
    # Publication rejects every nonzero exact value outside any public
    # magnitude or digit bound.
    if not valid_public_number(value):
        return SEMANTIC_ERROR, "NUMBER_OVERFLOW"
    return "VALUE", value


def exceeds_operation_magnitude(interval, scale):
    """Check the exp and integer power limit before and after half-even rounding."""
    lower, upper = interval
    unit = Fraction(1, 10**scale)
    # At the halfway point the upper-magnitude tick 10**(38+scale)
    # is even, so pre-rounding overflow is contained in this closed region.
    cutoff = PUBLIC_MAGNITUDE_LIMIT - unit / 2
    if lower >= cutoff or upper <= -cutoff:
        return True
    if -cutoff < lower <= upper < cutoff:
        return False
    raise AssertionError(f"uncertified overflow classification at scale {scale}: {interval}")


def general_expectation(kind, expected, public, nonpublic):
    if not public:
        require(nonpublic, "empty GENERAL candidate set")
        return SEMANTIC_ERROR, "NUMBER_OVERFLOW"
    if nonpublic:
        return "VALUE_OR_OVERFLOW", (kind, expected)
    return kind, expected


def transcendental_expectation(operation, interval, scale):
    lower, upper = interval
    unit = Fraction(1, 10**scale)
    if operation == "exp" and exceeds_operation_magnitude(interval, scale):
        return SEMANTIC_ERROR, "NUMBER_OVERFLOW"
    if lower == upper:
        return exact_numeric_result(rounded(lower, scale))

    # Each tick covers a closed interval of possible true values. Each
    # publication class must cover the whole enclosure or none of it.
    radius = 2 * unit
    covered = {}
    start = math.ceil((lower - radius) / unit)
    stop = math.floor((upper + radius) / unit)
    for ticks in range(start, stop + 1):
        candidate = ticks * unit
        left = max(lower, candidate - radius)
        right = min(upper, candidate + radius)
        if ticks > 0:
            left = max(left, 0)
        if ticks < 0:
            right = min(right, 0)
        if left > right:
            continue
        public = valid_public_number(candidate)
        if left > covered.get(public, lower):
            raise AssertionError(f"uncertified GENERAL publication classification: {interval} at quantum {unit}")
        covered[public] = right
    if any(end < upper for end in covered.values()):
        raise AssertionError(f"uncertified GENERAL publication classification: {interval} at quantum {unit}")
    return general_expectation("TRANSCENDENTAL", (lower, upper, unit), True in covered, False in covered)


def add_transcendental(operation, source, interval, scale):
    kind, expected = transcendental_expectation(operation, interval, scale)
    add(source, expected, scale=scale, kind=kind)


def power_operation_expectation(value, scale):
    value = Fraction(value)
    if exceeds_operation_magnitude((value, value), scale):
        return SEMANTIC_ERROR, "NUMBER_OVERFLOW"
    return "VALUE", rounded(value, scale)


def power_expectation(value, scale):
    kind, expected = power_operation_expectation(value, scale)
    return exact_numeric_result(expected) if kind == "VALUE" else (kind, expected)


def add_power(source, value, scale=19):
    kind, expected = power_expectation(value, scale)
    add(source, expected, scale=scale, kind=kind)


def sqrt_expectation(radicand, scale):
    """Apply exact rounding only when the square root is a terminating decimal."""
    value = Fraction(radicand)
    low = math.isqrt(value.numerator)
    high = math.isqrt(value.denominator)
    if low * low == value.numerator and high * high == value.denominator:
        rest = high
        for factor in (2, 5):
            while rest % factor == 0:
                rest //= factor
        if rest == 1:
            kind, expected = automatic_rounding(Fraction(low, high), scale)
            return exact_numeric_result(expected) if kind == "VALUE" else (kind, expected)
    unit = Fraction(1, 10**scale)
    expected = (value, unit)
    candidates, overflow = nonterminating_root_candidates(value, scale)
    publication = {valid_public_number(candidate) for candidate in candidates}
    return general_expectation("GENERAL", expected, True in publication, overflow or False in publication)


def add_sqrt_expectation(source, radicand, scale):
    kind, expected = sqrt_expectation(radicand, scale)
    add(source, expected, scale=scale, kind=kind)


def rational_atanh_interval(divisor, terms):
    partial = sum(Fraction(1, (2*i+1) * divisor**(2*i+1)) for i in range(terms))
    error = Fraction(divisor*divisor, (2*terms+1) * divisor**(2*terms+1) * (divisor*divisor-1))
    return partial, partial + error


def internal_exp_argument(index, places):
    require(74 <= places <= 76 and 0 < index < 10**76)
    integer, fraction = divmod(index, 10**places)
    digits = f"{fraction:0{places}d}"
    head = f"{integer}.{digits[:-38]}"
    tail = "0." + digits[-38:]
    unit = literal(Fraction(1, 10**(places-38)))
    require(all(valid_public_number(Fraction(s)) for s in (head, tail, unit)))
    require(Fraction(head) + Fraction(tail)*Fraction(unit) == Fraction(index, 10**places))
    return f"({head} + {tail}*{unit})"


def adjacent_inputs(lower, upper, places):
    tick = 10**places
    below = math.floor(lower*tick)
    require(Fraction(below, tick) < lower <= upper < Fraction(below+1, tick))
    return below, below+1


def generate_direct_exp_overflow_edges():
    log2 = rational_atanh_interval(3, 120)
    log_5_over_4 = rational_atanh_interval(9, 60)
    lo = 38 * (6*log2[0] + 2*log_5_over_4[0])
    hi = 38 * (6*log2[1] + 2*log_5_over_4[1])
    places = 74
    magnitude = adjacent_inputs(lo, hi, places)
    for scale in range(39):
        u = Fraction(1, 2 * 10**(38+scale))
        first_terms = u + u*u/2
        tail_bound = u**3 / (3*(1-u))
        rounding = adjacent_inputs(lo-first_terms-tail_bound, hi-first_terms, places)
        require((magnitude == rounding) == (scale >= 36))
        safe = math.floor((lo - 6*u/(1-6*u))*10**places)
        for index in sorted({safe, *rounding, *magnitude}):
            argument = internal_exp_argument(index, places)
            interval = transcendental_interval("exp", literal(Fraction(index, 10**places)))
            overflow = exceeds_operation_magnitude(interval, scale)
            require(overflow == (index >= rounding[1]))
            require((interval[0] >= PUBLIC_MAGNITUDE_LIMIT) == (index >= magnitude[1]))
            require(index >= magnitude[1] or interval[1] < PUBLIC_MAGNITUDE_LIMIT)
            add_transcendental("exp", f"exp({argument})", interval, scale)
            if overflow:
                add(f"exp({argument})*0", "NUMBER_OVERFLOW", scale=scale, kind=SEMANTIC_ERROR)
            else:
                add(f"exp({argument})*0", 0, scale=scale)


def generate_power_overflow_edges():
    # Multiplication may retain this exact intermediate even though power
    # must reject it. The outer *0 tests the operation rather than publication.
    factor = 10**19
    upper = f"({factor}*{factor})"
    for scale in (0, 1, 19, 37, 38):
        unit = Fraction(1, 10**scale)
        offsets = (0, 4, 5, 6) if scale < 38 else (0, 10, 20, 30)
        for tenths in offsets:
            magnitude = PUBLIC_MAGNITUDE_LIMIT - tenths * unit / 10
            # Literals are public; form sub-quantum offsets in exact arithmetic.
            offset = f"({literal(Fraction(tenths, 10))}*{literal(unit)})"
            for sign in (1, -1):
                base = f"{upper}-{offset}"
                if sign < 0:
                    base = f"-({base})"
                kind, expected = power_operation_expectation(sign * magnitude, scale)
                add(f"(({base})**1)*0", 0 if kind == "VALUE" else expected, scale=scale, kind=kind)

    tiny = literal(Fraction(1, 10**38))
    for sign in (1, -1):
        for offset in (-1, 0, 1):
            base = sign * (Fraction(1, 10**38) + Fraction(offset, 10**76))
            expression = f"({sign}*({tiny}+({offset})*{tiny}*{tiny}))**(-1)"
            for scale in (0, 19, 38):
                add_power(expression, 1/base, scale)
                kind, expected = power_operation_expectation(1/base, scale)
                add(f"({expression})*0", 0 if kind == "VALUE" else expected, scale=scale, kind=kind)
    a = literal(Fraction(1, 10**19))
    for c in ("0.2", "0.25", "0.3"):
        expression = f"({a}+{c}*{a}*{tiny})**(-2)"
        value = (Fraction(a) + Fraction(c) / 10**57)**-2
        require(value < PUBLIC_MAGNITUDE_LIMIT)
        add_power(expression, value, 0)
        kind, expected = power_operation_expectation(value, 0)
        add(f"({expression})*0", 0 if kind == "VALUE" else expected, scale=0, kind=kind)


def generate_direct_exp_zero_edges():
    # Half-even changes from one quantum to zero at
    # t = ln(2) + scale * ln(10) for exp(-t).
    half_log2 = rational_atanh_interval(3, 120)
    half_log_5_over_4 = rational_atanh_interval(9, 60)
    for scale in range(39):
        lo = (2+6*scale)*half_log2[0] + 2*scale*half_log_5_over_4[0]
        hi = (2+6*scale)*half_log2[1] + 2*scale*half_log_5_over_4[1]
        places = 76 - len(str(math.floor(hi))) if hi >= 1 else 76
        for index in adjacent_inputs(lo, hi, places):
            power = literal(Fraction(-index, 10**places))
            add_transcendental("exp", f"exp(-{internal_exp_argument(index, places)})",
                               transcendental_interval("exp", power), scale)


def generate_transcendentals():
    generate_direct_exp_overflow_edges()
    generate_direct_exp_zero_edges()
    exp_inputs = ["-117", "-114", "-100", "-90", "-40", "-10", "-3", "-1", "-0.1",
                  "-0.00000000000000000000000000000000000001", "0", "0.01", "0.1", "1", "2",
                  "3", "10", "40", "87.49", "87.5", "88", "100", "114"]
    log_inputs = ["0.00000000000000000000000000000000000001", "0.0000000000000000001", "0.01",
                  "0.125", "0.2", "0.5", "0.9", "0.99999999999999999999999999999999999999", "1",
                  "1.0000000000000000000000000000000000001", "1.25", "2", "10", "100", "1" + "0"*37]
    for scale in [0, 1, 5, 19, 38]:
        for text in exp_inputs:
            add_transcendental("exp", f"exp({text})", transcendental_interval("exp", text), scale)
        for text in log_inputs:
            add_transcendental("log", f"log({text})", transcendental_interval("log", text), scale)
    add_transcendental("log", "log(14)", transcendental_interval("log", "14"), 38)


def generate_public_range_edges():
    # Exact intermediate values may extend beyond the public range. A final
    # nonzero value outside that range causes semantic overflow in either
    # direction, even when it is contained in a list or context.
    lower = Fraction(1, 10**38)
    upper = Fraction(PUBLIC_MAGNITUDE_LIMIT)
    lower_text = literal(lower)
    large_text = literal(upper / 10)
    half_large = literal(upper / 2)
    small = f"({lower_text}*0.1)"
    large = f"({large_text}*10)"
    for sign in (1, -1):
        def signed(source):
            return f"-({source})" if sign < 0 else source

        for small_result, large_result, small_value, large_value in [
            (small, large, lower / 10, upper),
            (f"{lower_text}/10", f"{large_text}/0.1", lower / 10, upper),
            (f"div({lower_text},10)", f"div({large_text},0.1)", lower / 10, upper),
            (f"{small}+{small}", f"{half_large}+{half_large}", lower / 5, upper),
            (f"{small}-(-{small})", f"{half_large}-(-{half_large})", lower / 5, upper),
            (f"sum([{small},{small}])", f"sum([{half_large},{half_large}])", lower / 5, upper),
            (f"product([{lower_text},0.1])", f"product([{large_text},10])", lower / 10, upper),
            (f"modulo({small},1)", f"modulo({large},({large_text}*20))", lower / 10, upper),
        ]:
            require(0 < abs(sign * small_value) < lower)
            require(abs(sign * large_value) >= upper)
            for source in (small_result, large_result):
                add(signed(source), "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR)
        for source in (f"[{signed(small)}]", f"{{n:{signed(large)}}}"):
            add(source, "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR)
        add(f"{signed(small)}*10", sign * lower)
        add(f"{signed(large)}/10", sign * upper / 10)
        add(f"{signed(small)}*0", 0)
        add(f"{signed(large)}*0", 0)

    # 11*10^-39 exceeds the minimum magnitude and needs 39 fractional places.
    # 10^37+0.1 has 39 significant digits despite legal magnitude and widths.
    require(lower < lower * Fraction(11, 10) < upper)
    for source in (f"{lower_text}*1.1", f"{large_text}+0.1"):
        add(source, "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR)

    # The tiny and large literals each violate a written-width limit.
    for outside_written_width in (literal(lower / 10), literal(upper)):
        add(outside_written_width, "INVALID_VALUE", kind="COMPILE")
        add(f'number("{outside_written_width}")', "INVALID_VALUE", kind=SEMANTIC_ERROR)

    # A different input fits both text caps but has 39 significant digits.
    # Only this value-domain violation earns NUMBER_OVERFLOW.
    out_of_range = "1" + "0"*37 + ".1"
    require(len(out_of_range) <= 41 and not valid_public_number(Fraction(out_of_range)))
    add(out_of_range, "NUMBER_OVERFLOW", kind="COMPILE")
    add(f'number("{out_of_range}")', "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR)

    # An operation may produce zero by its own rounding rule. It is not
    # publication rounding and does not turn an exact tiny result into zero.
    for source in [
        f"{lower_text}/10", f"divround({lower_text},10)", f"decimal({small},38)",
        f"mean([{small},{small}])", f"median([{small},{small}])",
    ]:
        add(source, 0, mode="round" if source == f"{lower_text}/10" else "exact", scale=38)
    for source in (f"divround({large_text},0.1)", f"decimal({large},38)",
                   f"mean([{large},{large}])", f"median([{large},{large}])"):
        add(source, "NUMBER_OVERFLOW", scale=38, kind=SEMANTIC_ERROR)


def generate_exact_storage_edges():
    prefix = f"q:{literal(Fraction(1, 10**38))},t:q*q,h:10**37*10**37*10"
    for expression in (
        "t*0.1=0", "h*10=0", "(t/10)*0", "div(t,10)*0",
        "(h/0.1)*0", "div(-h,0.1)*0", "divround(h,0.1)*0",
        "product([t,0.1])*0", "product([h,10])*0", "1+t>0",
        "sum([1,t])*0", "modulo(-t,2)*0",
    ):
        add(f"{{{prefix},result:{expression}}}.result", "NUMBER_OVERFLOW",
            kind=SEMANTIC_ERROR)
    for expression, expected in (
        ("(h/0.2)*0", 0), ("div(-h,0.2)*0", 0), ("divround(h,0.2)*0", 0),
        ("t*0", 0), ("divround(t,10)", 0), ("t>0", True), ("h*9>0", True),
        ("1+t*10>1", True), ("sum([1,t,-t])", 1), ("product([t,t,h,h])", Fraction(1,100)),
        ("sum([9*h,9*h,-9*h,-9*h,1])", 1),
    ):
        add(f"{{{prefix},result:{expression}}}.result", expected)

    width = "p:10**37*10,w:(p-1)*(p+1)"
    for expression in ("(w/2)*0", "div(-w,2)*0"):
        add(f"{{{width},result:{expression}}}.result", "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR)
    for scale in (0, 38):
        add_automatic(f"{{{width},result:divround(w,2)*0}}.result", Fraction(10**76-1, 2),
                      scale, consumer=lambda x: x * 0)
    add_automatic(f"{{{prefix},result:divround(h,3)*0}}.result", Fraction(10**75, 3), 19,
                  consumer=lambda x: x * 0)
    for divisor in (230, 231, 232):
        add_automatic(f"{{{prefix},result:divround(10**30*10**31,{divisor})*0}}.result",
                      Fraction(10**61, divisor), 19,
                      consumer=lambda x: x * 0)


def nonterminating_root_candidates(radicand, scale):
    """Enumerate exact rational witnesses to the GENERAL two-quantum window.

    The overflow flag records candidates outside the automatic rounding
    limit before the public range check.
    """
    unit = Fraction(1, 10**scale)
    square = Fraction(radicand) / (unit * unit)
    below = math.isqrt(square.numerator // square.denominator)
    accepted = []
    overflow = False
    for ticks in range(max(0, below - 2), below + 3):
        if not max(0, ticks - 2)**2 <= square <= (ticks + 2)**2:
            continue
        value = ticks * unit
        if valid_automatic_candidate(value, scale, on_grid=False):
            accepted.append(value)
        elif abs(value) >= 10**(76-scale):
            overflow = True
    return accepted, overflow


def generate_automatic_bound_edges():
    # Every input and expected successful consumer remains in range.
    # Multiplying a producer by zero distinguishes producer refusal from
    # an out-of-range public value without creating a second range boundary.
    for scale in (19, 38):
        unit = Fraction(1, 10**scale)
        boundary = 10**(76-scale)
        power = 76-scale
        first = power // 2
        prefix = f"b:{10**first}*{10**(power-first)},q:{literal(unit)}"
        for name, item in (("mean", "[b,b,b-q]"), ("median", "[b,b-q]")):
            truth = boundary - unit / (3 if name == "mean" else 2)
            add_automatic(f"{{{prefix},r:{name}({item})*0}}.r", truth, scale, consumer=lambda x: x * 0)
        add_automatic(f"{{{prefix},r:mean([b,b])-b}}.r", boundary, scale, consumer=lambda x: x - boundary)
        add_automatic(f"{{{prefix},r:mean([b-q,b-2*q])-b}}.r",
                      boundary - 3 * unit / 2, scale, consumer=lambda x: x - boundary)

    # n/d is within half a quantum BELOW an integer but is not on-grid.
    # Both division entry points must refuse at the producer, before *0.
    t = 10**45
    numerator = t - 1300003
    denominator = 1 - Fraction(3, t)
    prefix = "t:1000000000000000000000000000000*1000000000000000,a:t-1300003,b:1-div(3,t)"
    for source, mode in (("divround(a,b)", "exact"), ("a/b", "round")):
        add_automatic(f"{{{prefix},r:({source})*0}}.r", numerator / denominator, 38, mode,
                      consumer=lambda x: x * 0)

    # Sum of symmetric outer samples and one small center. The sample
    # variance is T**2 + 1/3: no allowed candidate can survive the cap.
    t = 2 * 10**39
    allowed, overflow = nonterminating_root_candidates(Fraction(t*t) + Fraction(1, 3), 38)
    require(not allowed and overflow)
    prefix = "t:20000000000000000000*100000000000000000000"
    add(f"{{{prefix},r:stddev([t,1,-t])*0}}.r", "NUMBER_OVERFLOW", scale=38, kind=SEMANTIC_ERROR)
    add_automatic(f"{{{prefix},r:stddev([t,0,-t])-t}}.r", t, 38, consumer=lambda x: x - t)


def generate():
    rng = random.Random(335)
    for _ in range(1800):
        a, b = rng.randrange(-10**8, 10**8), rng.randrange(-10**8, 10**8)
        for op, expected in [("+", a+b), ("-", a-b), ("*", a*b), ("<", a<b), ("=", a==b)]:
            add(f"({a}){op}({b})", expected)
    for _ in range(800):
        a = Fraction(rng.randrange(-10**10, 10**10), 10**rng.randrange(0, 10))
        b = Fraction(rng.randrange(-10**10, 10**10), 10**rng.randrange(0, 10))
        for op, expected in [("+", a+b), ("-", a-b), ("*", a*b)]:
            add(f"({literal(a)}){op}({literal(b)})", finite(expected))
        denominator = 2**rng.randrange(0, 13) * 5**rng.randrange(0, 13)
        add(f"({literal(a)})/{denominator}", finite(a/denominator))
        if b:
            quotient = a/b
            add(f"({literal(a)})/({literal(b)})", math.floor(quotient), "floor")
            add(f"({literal(a)})/({literal(b)})", math.ceil(quotient), "ceil")
            add(f"modulo({literal(a)},{literal(b)})", finite(a-b*math.floor(quotient)))
    for scale in [0, 1, 2, 5, 19, 38]:
        for numerator in range(-37, 38):
            for denominator in [2, 3, 4, 7, 8, 11]:
                # Rounding happens before, not during, public publication.
                value = Fraction(numerator, denominator)
                add_automatic(f"({numerator})/{denominator}", value, scale, mode="round")
                add_automatic(f"divround({numerator},{denominator})", value, scale)
    for base in range(-11, 12):
        for exponent in range(0, 28):
            if base == 0 and exponent == 0:
                continue
            add_power(f"({base})**{exponent}", base**exponent)
    # `**` accepts only exponents whose logical value is an integer. The
    # exponent's written form (2.0, 2.00) does not change the result.
    for base in ["2", "-2", "10", "0.5", "-0.04", "3"]:
        for exponent in [1, 2, 3, 10]:
            for written in [f"{exponent}.0", f"{exponent}.000"]:
                add_power(f"({base})**({written})", Fraction(base) ** exponent)
    for base, exponent in [("2", -2), ("10", -3), ("4", -1)]:
        add_power(f"({base})**({exponent}.0)", Fraction(base) ** exponent, scale=38)
    # Reject a non-integer exponent before evaluating the power, for every base
    # (including zero, one and negative bases) and every scale.
    for scale in [0, 19, 38]:
        for base in ["0", "1", "2", "-2", "0.25", "4", "10"]:
            for exponent in ["0.5", "-0.5", "1.5", "0.1", "0.000000000000000000000000000000000001",
                             "2.5", "1000000000.5"]:
                add(f"({base})**({exponent})", "INVALID_ARGUMENT", scale=scale, kind=SEMANTIC_ERROR)
    for n in range(1, 90):
        add(f"sqrt({n*n})", n)
        for scale in [0, 5, 19]:
            add_sqrt_expectation(f"sqrt({n})", n, scale)
    add_sqrt_expectation("sqrt(7)", 7, 38)
    add_sqrt_expectation("sqrt(18)", 18, 38)
    add_sqrt_expectation("stddev([0,0,0,0,0,0,0,0,1])", Fraction(1, 9), 1)
    for scale in [0, 1, 2, 19, 38]:
        # Exact roots on and between grid points, including half-even ties.
        add_sqrt_expectation("sqrt(0.0625)", Fraction(1, 16), scale)
        add_sqrt_expectation("sqrt(0.0225)", Fraction(9, 400), scale)
        add_sqrt_expectation("sqrt(0.25)", Fraction(1, 4), scale)
        add_sqrt_expectation("sqrt(2.25)", Fraction(9, 4), scale)
        add_sqrt_expectation("stddev([4,7,1])", 9, scale)
        add_sqrt_expectation("stddev([0.1,0.6,1.1])", Fraction(1, 4), scale)
        add_sqrt_expectation("stddev([3,3,3])", 0, scale)
    for length in range(1, 33):
        for _ in range(12):
            values = [rng.randrange(-12, 13) for _ in range(length)]
            text = "[" + ",".join(map(str, values)) + "]"
            counts = Counter(values)
            maximum = max(counts.values())
            ordered = sorted(values)
            median = Fraction(ordered[length//2]) if length%2 else Fraction(ordered[length//2-1]+ordered[length//2], 2)
            for name, expected in [("sum", sum(values)), ("count", len(values)), ("min", min(values)), ("max", max(values)), ("mean", Fraction(sum(values), length)), ("median", median), ("mode", sorted(x for x, count in counts.items() if count == maximum))]:
                if name == "mean" or (name == "median" and length % 2 == 0):
                    add_automatic(f"{name}({text})", expected, 19)
                else:
                    add(f"{name}({text})", finite(expected) if name == "median" else expected)
            if length <= 10:
                add(f"product({text})", math.prod(values))
            if length > 1:
                variance = Fraction(length * sum(x*x for x in values) - sum(values)**2, length*(length-1))
                add_sqrt_expectation(f"stddev({text})", variance, 19)
    for lower in range(-8, 9):
        for count in range(1, 9):
            upper = lower+count-1
            values = list(range(lower, upper+1))
            add(f"for x in {lower}..{upper} return x*x", [x*x for x in values])
            add(f"(for x in {lower}..{upper} return x)[item > 0]", [x for x in values if x>0])
            add(f"some x in {values} satisfies x=0", 0 in values)
            add(f"every x in {values} satisfies x>=0", all(x>=0 for x in values))
    for value in range(-25,26):
        add(f"{{a:{value},f:function(x) x+a,r:f(2)}}.r", value+2)
        add(f"if {value}>0 then {value}+1 else 0", value+1 if value>0 else 0)
        add(f"if true then {value} else 1/0", value)
        add(f"{{a:{value},b:a*2}}.b", value*2)
    # Dividing by zero yields semantic null with a diagnostic in both exact
    # and rounded division.
    for source, mode in [("1/0", "exact"), ("1/0", "round"),
                         ("div(1,0)", "exact"), ("divround(1,0)", "exact")]:
        add(source, "DIVISION_BY_ZERO", mode=mode, kind=SEMANTIC_ERROR)
    # Exact division requires a terminating decimal. The reduced denominator
    # of 1/3 has prime factor 3. The reduced denominator of 3/6 is 2.
    add("div(1,3)", "INVALID_NUMBER", kind=SEMANTIC_ERROR)
    add("1/3", "INVALID_NUMBER", kind=SEMANTIC_ERROR)
    add("div(3,6)", Fraction(1, 2))
    add_automatic("1/3", Fraction(1, 3), 19, mode="round")

    # Numeric literals and conversion text have written-width and byte limits.
    for text, byte_count, value, valid in [
        ("-1." + "0"*38, 41, -1, True),
        ("1." + "0"*39, 41, 1, False),  # written fraction alone is too long
        ("-1." + "0"*39, 42, -1, False),
        ("0"*37 + "1", 38, 1, True),
        ("0"*38 + "1", 39, 1, False),  # written integer alone is too long
    ]:
        require(len(text.encode()) == byte_count and Fraction(text) == value)
        if valid:
            add(text, value)
            add(f'number("{text}")', value)
        else:
            add(text, "INVALID_VALUE", kind="COMPILE")
            add(f'number("{text}")', "INVALID_VALUE", kind=SEMANTIC_ERROR)
    # Evaluation returns RESOURCE_LIMIT with no result when the value is
    # too large.
    add("for x in 1..100001 return x", "RESOURCE_LIMIT", kind="ERR")
    add("null", None)
    add("-null", None)
    add("[-null,1/0]", "DIVISION_BY_ZERO", kind=SEMANTIC_ERROR)
    add("not([true])", ("SUBSET_UNSUPPORTED", ()), kind="INVALID")
    add("[-null,not([true])]", ("SUBSET_UNSUPPORTED", ()), kind="INVALID")
    for source in ["floor(null)", "ceiling(null)", "round up(null)", "round down(null)",
                   'substring("abc",1,null)', "sublist([1,2],1,null)"]:
        add(source, "INVALID_ARGUMENT", kind=SEMANTIC_ERROR)
    digits = "10." + "0"*38
    for source in [f"-{digits}", f"- {digits}", f"-({digits})", f"0 -{digits}"]:
        add(source, -10)
    add(f'number("-{digits}")', "INVALID_VALUE", kind=SEMANTIC_ERROR)
    for endpoint in [-10**18, 10**18]:
        add(f"for i in {endpoint}..{endpoint} return i", ("SUBSET_UNSUPPORTED", ()), kind="INVALID")
        first = endpoint + (1 if endpoint < 0 else -2)
        add(f"for i in {first}..{first+1} return i", [first, first+1])
    add("{가:1,각:2}.각", 2)
    add("{é:1,e\u0301:2}.e\u0301", "SUBSET_UNSUPPORTED", kind="COMPILE")
    add("{가:1,가나:2}.가", 1)
    for name in ["𐀀", "prénom", "имя", "数量", "จำนวน", "ᏣᎳᎩ", "a·b", "x\u0301\u0301", "aノb", "x١"]:
        add(f"for {name} in 1..2 return {name}", [1, 2])
    for name in ["\u1100\u1161", "e\u0301", "K", "xª", "xµ", "xº", "x⁔", "x\U00013441", "x\U00013442", "x\U00016fe4"]:
        add(f"{{{name}:1}}", "SUBSET_UNSUPPORTED", kind="COMPILE")
    add("{a:1,а:2,Ａ:3}.а", 2)
    add("for 힣 in 1..2 return 힣", [1, 2])
    add("\ufeff{한글:2}.한글", 2)
    add(r'"가격\u200b\u202e"', "가격\u200b\u202e")
    for source in ["·a", "’a", "\ufeff\ufeff1", "1\u200b+2", "1/*\u200b*/", "1//\u202e",
                   '"a\u2028b"', '"\u0000"', '"x\u061cy"']:
        add(source, "SUBSET_UNSUPPORTED", kind="COMPILE")
    for name in ["1가", "·a", "’a", "9"*39, "0."+"0"*39]:
        add(f"{{{name}:1}}", "SUBSET_UNSUPPORTED", kind="COMPILE")
    for source in ["1가", "1·a", "1١", "1\u0301", "{"+"9"*39+"e2:1}"]:
        add(source, "SYNTAX_ERROR", kind="COMPILE")
    add_power("10**38", PUBLIC_MAGNITUDE_LIMIT)
    # (3/2)^38 has exactly 38 fractional places and 45 significant digits.
    # The rounded result exceeds the public significant-digit limit.
    add_power("1.5**38", Fraction(3, 2)**38, scale=38)
    for exponent in (-1, 1):
        add_power(f"1.5**({exponent})", Fraction(3, 2)**exponent, scale=38)
    generate_transcendentals()
    generate_power_overflow_edges()
    generate_public_range_edges()
    generate_exact_storage_edges()
    generate_automatic_bound_edges()
    # Exact operands formed from valid finite literals may exceed the public
    # range. The final result must fit the public range.
    e19 = 10**19
    square = f"({e19}*{e19})"
    add(f"sqrt({square}*{square})", "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR, scale=0)
    maximum = PUBLIC_MAGNITUDE_LIMIT - 1
    add_sqrt_expectation(f"sqrt({maximum}*{maximum})", maximum**2, 0)
    add_sqrt_expectation(f"sqrt({maximum}*({maximum}+2))", PUBLIC_MAGNITUDE_LIMIT**2-1, 0)
    add(f"sqrt({square}*{square})*0", "NUMBER_OVERFLOW", kind=SEMANTIC_ERROR, scale=0)
    add("(1.5**38)*0", 0, scale=38)
    overprecise_power = Fraction(10**38+1, 10)
    add_power(f"({10**37}+0.1)**1", overprecise_power, scale=1)
    # Precisely the same intermediate survives when an exact consumer removes it.
    require(power_operation_expectation(overprecise_power, 1)[0] == "VALUE")
    add(f"(({10**37}+0.1)**1)*0", 0, scale=1)
    # Padded input is valid and emits canonical numeric tokens.
    add("[100.000,0.000,1.000]", [100, 0, 1])
    # Equivalent spellings and operations with a retained scale use the same
    # canonical decimal text at all four boundaries.
    for source, value in (
        ("100.000", 100), ("-0", 0), ("-0.000", 0), ("1.000", 1),
        ("-.5000", Fraction(-1, 2)), ("01.2500", Fraction(5, 4)),
        ("decimal(-0.001,2)", 0), ("decimal(25,4)", 25),
        ("-0."+"0"*37+"1", Fraction(-1, 10**38)),
        ("0.00000000000000000000000000000000000001", Fraction(1, 10**38)),
        ("1.0000000000000000000000000000000000001",
         Fraction(10**37+1, 10**37)),
        ("-"+"9"*38, -(10**38-1)),
    ):
        add(source, value)
    add(r'["a","a\u0000"][item > "a"]', ["a\0"])
    add("string(100.000)", "100")
    add("string(-0)", "0")
    add("string(decimal(25,4))", "25")
    # Encode the same strings in scalars and nested value positions. These
    # expectations are written as characters, not taken from evaluator output.
    text = 'a/<>&가😀"\\\x00\x08\x0c\n\r\t\x1f\u2028\u2029'
    escaped = r'"a/<>&가😀\"\\\u0000\u0008\u000c\n\r\t\u001f\u2028\u2029"'
    add(escaped, text)
    add(f'{{b:[{escaped},null,true],a:"value"}}',
        {"b": [text, None, True], "a": "value"})
    # The host interchange contract preserves (not sorts) context field order.
    add("[{b:2,a:1},{outer:{z:0,a:null}}]",
        [{"b": 2, "a": 1}, {"outer": {"z": 0, "a": None}}])



# Host interchange encodes these five characters as lowercase escapes
# as well as the mandatory JSON escapes. The rest of Unicode is UTF-8.
WIRE_ESCAPES = str.maketrans({
    "<": r"\u003c", ">": r"\u003e", "&": r"\u0026",
    "\u2028": r"\u2028", "\u2029": r"\u2029",
})


def canonical_decimal(value):
    if not valid_public_number(value):
        raise ValueError("expected number is outside the public domain")
    ticks = int(Fraction(value) * PUBLIC_MAGNITUDE_LIMIT)
    whole, fraction = divmod(abs(ticks), PUBLIC_MAGNITUDE_LIMIT)
    places = f"{fraction:038d}".rstrip("0")
    return ("-" if ticks < 0 else "") + str(whole) + ("." + places if places else "")


def wire_value(value):
    """Independent canonical JSON, before UTF-8 encoding."""
    if type(value) in (bool, str) or value is None:
        return json.dumps(value, ensure_ascii=False).translate(WIRE_ESCAPES)
    if isinstance(value, (int, Decimal, Fraction)):
        return canonical_decimal(value)
    if isinstance(value, list):
        return "[" + ",".join(map(wire_value, value)) + "]"
    if isinstance(value, dict):
        # Insertion order is part of the host interchange contract.
        return "{" + ",".join(wire_value(k) + ":" + wire_value(v)
                              for k, v in value.items()) + "}"
    raise TypeError(f"unsupported expected type: {type(value).__name__}")


def tagged_node(value):
    if value is None:
        return ["null"]
    if type(value) is bool:
        return ["boolean", value]
    if isinstance(value, (int, Decimal, Fraction)):
        return ["number", canonical_decimal(value)]
    if isinstance(value, str):
        return ["string", value]
    if isinstance(value, list):
        return ["list", [tagged_node(item) for item in value]]
    if isinstance(value, dict):
        return ["context", [[k, tagged_node(v)] for k, v in value.items()]]
    raise TypeError(f"unsupported tagged type: {type(value).__name__}")


def wire_bytes(value, tagged):
    node = ["feelite/v1", tagged_node(value)] if tagged else value
    return wire_value(node).encode("utf-8")


def tagged_number_payload(actual):
    prefix, suffix = b'["feelite/v1",["number","', b'"]]'
    if actual.startswith(prefix) and actual.endswith(suffix):
        return actual[len(prefix):-len(suffix)]
    return None


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON object name: {key!r}")
        result[key] = value
    return result


def reject_json_constant(token):
    raise ValueError(f"invalid JSON constant: {token!r}")


def parse_json_reply(actual):
    json.loads(actual.decode("utf-8"), parse_constant=reject_json_constant,
               object_pairs_hook=unique_json_object)


def within_sqrt_bound(actual, expected):
    """Test GENERAL error and publication bounds with exact rational arithmetic."""
    if type(actual) not in (int, Decimal, Fraction):
        return False
    radicand, unit = expected
    candidate = Fraction(actual)
    if candidate < 0 or not valid_general_grid_value(candidate, unit):
        return False
    lower = max(Fraction(0), candidate - 2 * unit)
    upper = candidate + 2 * unit
    return lower * lower <= radicand <= upper * upper


def within_transcendental_bound(actual, expected):
    if type(actual) not in (int, Decimal):
        return False
    lower, upper, unit = expected
    candidate = Fraction(actual)
    # The independently enclosed value must lie wholly within GENERAL error.
    # No single rounded result is preferred over another permitted candidate.
    if (upper > 0 and candidate < 0) or (lower < 0 and candidate > 0):
        return False
    return (valid_general_grid_value(candidate, unit)
            and candidate - 2 * unit <= lower <= upper <= candidate + 2 * unit)


def matches_reply(kind, expected, actual_kind, actual, *, tagged=False, decimal_text=False):
    if isinstance(actual, str):  # literals in oracle self-checks
        actual = actual.encode("utf-8")
    if kind == "WITH_WARNINGS":
        value, warnings, error = expected
        diagnostics = f"{error or ''}\t{','.join(warnings)}\t".encode("ascii")
        return (actual_kind == kind and actual.startswith(diagnostics)
                and matches_reply("VALUE", value, "VALUE", actual[len(diagnostics):],
                                  tagged=tagged, decimal_text=decimal_text))
    if kind == "INVALID":
        if isinstance(expected, str):
            expected = (expected, ())
        error, warnings = expected
        payload = error + ("\t" + ",".join(warnings) if warnings else "")
        return actual_kind == kind and actual == payload.encode("ascii")
    if kind == "VALUE_OR_OVERFLOW":
        if actual_kind == SEMANTIC_ERROR:
            return actual == b"NUMBER_OVERFLOW"
        kind, expected = expected
    if kind in {"VALUE", "GENERAL", "TRANSCENDENTAL"}:
        if actual_kind != "VALUE":
            return False
        try:
            if not decimal_text:
                parse_json_reply(actual)
            if kind == "VALUE":
                return actual == wire_bytes(expected, tagged)
            # GENERAL is deliberately set-valued: verify the candidate's
            # exact wire spelling as well as its independent error bound.
            token = tagged_number_payload(actual) if tagged else actual
            if token is None:
                return False
            token = token.decode("ascii")
            if PLAIN_JSON_NUMBER.fullmatch(token) is None:
                return False
            candidate = Decimal(token) if "." in token else int(token)
            if actual != wire_bytes(candidate, tagged):
                return False
        except ValueError:
            return False
        compare = within_sqrt_bound if kind == "GENERAL" else within_transcendental_bound
        return compare(candidate, expected)
    if kind not in {"COMPILE", "ERR", SEMANTIC_ERROR}:
        raise ValueError(f"unknown expected outcome: {kind!r}")
    return kind == actual_kind and actual == expected.encode("ascii")


def number_output_mismatch(row_number, source, standard, tagged, host, feel):
    prefix = b"VALUE\t"
    if tagged.startswith(prefix):
        payload = tagged_number_payload(tagged[len(prefix):])
        if payload is not None and standard == prefix + payload == host == feel:
            return None
    elif standard == tagged == host == feel == b"NULL_WITH_ERROR\tNUMBER_OVERFLOW":
        return None
    return (f"row {row_number} ({source!r}): standard JSON={standard.removeprefix(prefix)!r}, "
            f"tagged JSON={tagged.removeprefix(prefix)!r}, "
            f"Number::to_decimal_text={host.removeprefix(prefix)!r}, "
            f"FEEL string(n)={feel.removeprefix(prefix)!r}")


def check_expectation_helpers():
    for scale in (0, 4, 19, 38):
        q = Fraction(1, 10**scale)
        b = 10**(76-scale)
        for sign in (-1, 1):
            require(automatic_rounding(sign * (b-q/2), scale) == (SEMANTIC_ERROR, "NUMBER_OVERFLOW"))
            require(automatic_rounding(sign * (b-3*q/2), scale) == ("VALUE", sign * (b-2*q)))
            if scale:  # At s=0, 10**76 already violates the storage range.
                require(automatic_rounding(sign * b, scale) == ("VALUE", sign * b))
        require(automatic_rounding(q/3, scale) == ("VALUE", 0))
    b, q = 10**38, Fraction(1, 10**38)
    accepted, overflow = nonterminating_root_candidates(Fraction(b*b) + Fraction(1, 3), 38)
    require(accepted == [b-q] and overflow)
    require(b not in accepted)
    require(not valid_automatic_candidate(b, 38, on_grid=False))
    require(valid_automatic_candidate(b, 38, on_grid=True))
    require(not valid_decimal_domain(Fraction(1)+q*q, 76))

    # These deliberately wrong answers must fail the checker itself.
    require(not matches_reply("VALUE", True, "VALUE", "1"))
    require(not matches_reply("VALUE", 1, "VALUE", "true"))
    require(not matches_reply("VALUE", [1], "VALUE", "[true]"))
    require(not matches_reply("VALUE", {"x": True}, "VALUE", '{"x":1}'))
    require(matches_reply("VALUE", [Decimal("1.00"), False], "VALUE", "[1,false]"))
    require(not within_sqrt_bound(True, (Fraction(1), Fraction(1, 10**19))))
    require(within_sqrt_bound(Decimal("1.4142135623730950488"), (Fraction(2), Fraction(1, 10**19))))
    require(not within_sqrt_bound(Decimal("1.4142135623730950486"), (Fraction(2), Fraction(1, 10**19))))
    require(within_sqrt_bound(0, (Fraction(0), Fraction(1, 10**19))))
    require(not within_sqrt_bound(0, (Fraction(2), Fraction(1, 10))))
    require(not within_transcendental_bound(True, (Fraction(1), Fraction(1), Fraction(1, 10))))
    require(within_transcendental_bound(1, (Fraction(99, 100), Fraction(101, 100), Fraction(1, 10))))
    require(not within_transcendental_bound(1, (Fraction(79, 100), Fraction(81, 100), Fraction(1, 10))))

    # Equal-valued output mutants must fail through each comparison kind.
    # Test malformed tokens separately and use legal controls for every
    # shape so that a universally rejecting checker would also fail here.
    for bad, good, value in [
        ("1E+2", "100", 100),
        ("100.000", "100", 100),
        ("-0", "0", 0),
        ("-0.0", "0", 0),
        ("0.50", "0.5", Fraction(1, 2)),
        ("27E-1", "2.7", Fraction(27, 10)),
        ("1.", "1", 1),
        (" 1", "1", 1),
        ("1\t", "1", 1),
        ("1\r", "1", 1),
        ("1 ", "1", 1),
    ]:
        for kind, expected in [
            ("VALUE", value),
            ("GENERAL", (Fraction(value)**2, Fraction(1, 10))),
            ("TRANSCENDENTAL", (Fraction(value), Fraction(value), Fraction(1, 10))),
        ]:
            require(matches_reply(kind, expected, "VALUE", good))
            require(not matches_reply(kind, expected, "VALUE", bad))
        if bad == bad.strip():
            require(not matches_reply("VALUE", [value], "VALUE", f"[{bad}]"))
            require(not matches_reply("VALUE", {"v": [value]}, "VALUE", f'{{"v":[{bad}]}}'))
        string = json.dumps(bad, ensure_ascii=False)
        require(matches_reply("VALUE", {"v": [value, bad]}, "VALUE", f'{{"v":[{good},{string}]}}'),
                f"canonical number-like string {bad!r} was rejected")
    for bad in ("1." + "0"*39, "0." + "0"*38 + "1", "NaN", "Infinity"):
        require(not matches_reply("VALUE", 1, "VALUE", bad))
    for digits in range(39, 46):
        # Both written parts fit; the normalized significant count alone
        # is too large. The answer is exactly equal to the expected value.
        overprecise = "1" + "0"*37 + "." + "1"*(digits-38)
        value = Fraction(overprecise)
        require(PLAIN_JSON_NUMBER.fullmatch(overprecise))
        require(not matches_reply("VALUE", value, "VALUE", overprecise))
        require(not matches_reply("VALUE", {"v": [value]}, "VALUE", '{"v":[' + overprecise + ']}'))
    require(not matches_reply("VALUE", 0, "VALUE", "-0e123"))
    require(matches_reply("VALUE", [1], "VALUE", "[1]"))
    require(not matches_reply("VALUE", [1], "VALUE", " [1]"))
    require(not matches_reply("VALUE", {"v": 1}, "VALUE", '{"v":1} '))
    # The JSON context contract requires unique decoded keys. Check
    # repeats even if collapsing them would leave exactly the expected value.
    require(not matches_reply("VALUE", {"v": 1}, "VALUE", '{"v":0,"v":1}'))
    require(not matches_reply("VALUE", {"outer": [{"v": 1}]}, "VALUE",
                              '{"outer":[{"v":0,"v":1}]}'))
    require(not matches_reply("VALUE", {"v": 1}, "VALUE", r'{"v":0,"\u0076":1}'))
    require(matches_reply("VALUE", [{"v": 0}, {"v": 1}], "VALUE",
                          '[{"v":0},{"v":1}]'))
    # Both object spellings decode to the same key/value set, but only one
    # preserves the contracted encounter order of this context.
    require(not matches_reply("VALUE", {"b": 2, "a": 1}, "VALUE", '{"a":1,"b":2}'))
    require(matches_reply("VALUE", {"b": 2, "a": 1}, "VALUE", '{"b":2,"a":1}'))
    require(not matches_reply("VALUE", [{"outer": {"z": 0, "a": None}}], "VALUE",
                              '[{"outer":{"a":null,"z":0}}]'))
    overprecise_text = "1" + "0"*37 + ".1"
    overprecise_value = Fraction(overprecise_text)
    for kind, expected in (sqrt_expectation(Fraction(10**76), 0),
                           power_expectation(overprecise_value, 1)):
        require(matches_reply(kind, expected, SEMANTIC_ERROR, "NUMBER_OVERFLOW"))
        require(not matches_reply(kind, expected, "VALUE", overprecise_text))
    exact = Fraction(3, 2)**38
    # Both written parts fit. The candidate exceeds the significant-digit
    # limit even though it equals the expected mathematical value.
    overprecise_power = "4914369.92041778317434363998472690582275390625"
    require(Fraction(overprecise_power) == exact)
    require(PLAIN_JSON_NUMBER.fullmatch(overprecise_power))
    require(not matches_reply("VALUE", exact, "VALUE", overprecise_power))
    kind, expected = power_expectation(exact, 38)
    require(matches_reply(kind, expected, SEMANTIC_ERROR, "NUMBER_OVERFLOW"))
    require(not matches_reply(kind, expected, "VALUE", overprecise_power))
    for exponent in (-1, 1):
        kind, expected = power_expectation(Fraction(3, 2)**exponent, 38)
        require(kind == "VALUE")
        require(matches_reply(kind, expected, "VALUE", literal(expected)))
        quantum = Fraction(1, 10**38)
        for offset in (-quantum, quantum):
            require(not matches_reply(kind, expected, "VALUE", literal(Fraction(expected) + offset)))
    require(matches_reply("VALUE", Fraction(1, 10**38), "VALUE", "0." + "0"*37 + "1"))
    require(matches_reply("VALUE", 10**38 - 1, "VALUE", "9"*38))
    require(not matches_reply("GENERAL", (Fraction(2), Fraction(1, 10**19)),
                              "VALUE", "14142135623730950488E-19"))
    require(not matches_reply(SEMANTIC_ERROR, "NUMBER_OVERFLOW", "VALUE", "null"))
    require(matches_reply("ERR", "RESOURCE_LIMIT", "ERR", "RESOURCE_LIMIT"))
    for kind in ("COMPILE", "ERR", SEMANTIC_ERROR, "INVALID"):
        for actual_kind in ("COMPILE", "ERR", SEMANTIC_ERROR, "INVALID", "VALUE"):
            require(matches_reply(kind, "NUMBER_OVERFLOW", actual_kind,
                                  "NUMBER_OVERFLOW") == (actual_kind == kind))
    require(not matches_reply("VALUE", None, SEMANTIC_ERROR, "NUMBER_OVERFLOW"))
    require(matches_reply("VALUE", None, "VALUE", "null"))
    # Expected comparison kinds are not reply channels. A raw match must
    # never let a malformed probe masquerade as a successful check.
    require(not matches_reply("VALUE", "100", "CANONICAL_VALUE", "100"))
    require(not matches_reply("GENERAL", (Fraction(2), Fraction(1)), "GENERAL", "1"))
    require(not matches_reply("TRANSCENDENTAL", (Fraction(1), Fraction(1), Fraction(1)),
                              "TRANSCENDENTAL", "1"))

    # Use the same wire reply parser and dispatcher as the campaign.
    roots = [
        (Fraction(2), 0, "1.4", "1"),
        (Fraction(4), 0, "3", "2"),
        (Fraction(9), 19, "2.9999999999999999999", "3"),
        (Fraction(9, 400), 1, "0.1", "0.2"),
    ]
    for value, scale, wrong, correct in roots:
        kind, expected = sqrt_expectation(value, scale)
        require(not matches_reply(kind, expected, "VALUE", wrong))
        require(matches_reply(kind, expected, "VALUE", correct))
    lo, hi = transcendental_interval("exp", "1")
    require(not matches_reply("TRANSCENDENTAL", (lo, hi, Fraction(1)), "VALUE", "2.7"))
    require(not matches_reply("TRANSCENDENTAL", (lo, hi, Fraction(1, 10)), "VALUE", "27E-1"))
    require(matches_reply("TRANSCENDENTAL", (lo, hi, Fraction(1)), "VALUE", "3"))
    near_one = transcendental_interval("exp", "0.01")
    require(matches_reply("TRANSCENDENTAL", (*near_one, Fraction(1, 10**38)),
                          "VALUE", "1.0100501670841680575421654569028600338"))
    # GENERAL still admits another on-grid approximation within its error bound.
    require(matches_reply("TRANSCENDENTAL", (lo, hi, Fraction(1)), "VALUE", "2"))
    # This independently enclosed exp is between 10**38-0.5
    # and 10**38. The 38-digit all-9s result meets GENERAL tolerance, but
    # cannot replace the required operation-level half-even overflow.
    x = "87.498233533773735992683675278005839888839356567893373089266460236767759167739"
    interval = transcendental_interval("exp", x)
    require(Fraction(PUBLIC_MAGNITUDE_LIMIT) - Fraction(1, 2) < interval[0] <= interval[1] < PUBLIC_MAGNITUDE_LIMIT)
    all_nines = "9" * 38
    require(matches_reply("TRANSCENDENTAL", (*interval, Fraction(1)), "VALUE", all_nines))
    kind, expected = transcendental_expectation("exp", interval, 0)
    require(not matches_reply(kind, expected, "VALUE", all_nines))
    require(matches_reply(kind, expected, SEMANTIC_ERROR, "NUMBER_OVERFLOW"))
    u = Fraction(1, 10**38)
    for sign in (1, -1):
        for a, b in ((1, 3), (Fraction(3, 2), Fraction(5, 2)), (2, 3), (-2, -1)):
            interval = tuple(sorted((sign * (1 + a * u), sign * (1 + b * u))))
            try:
                transcendental_expectation("log", interval, 38)
            except AssertionError:
                pass
            else:
                require(False, f"accepted a mixed GENERAL publication interval: {interval}")
    require(transcendental_expectation("log", (Fraction(0), Fraction(4)), 0)[0] == "TRANSCENDENTAL")

    for (kind, expected), required_kind, candidate in [
        (sqrt_expectation(2, 0), "GENERAL", "1"),
        (sqrt_expectation(18, 38), "VALUE_OR_OVERFLOW", "4.2426406871192851464050661726290942357"),
        (sqrt_expectation(PUBLIC_MAGNITUDE_LIMIT**2-1, 0), "VALUE_OR_OVERFLOW", all_nines),
        (transcendental_expectation("log", (1 + u / 2, 1 + 3 * u / 2), 38),
         "VALUE_OR_OVERFLOW", "1"),
        (transcendental_expectation("log", (-1 - u, -1 - u / 2), 38),
         "VALUE_OR_OVERFLOW", "-1"),
        (sqrt_expectation(2, 38), SEMANTIC_ERROR, "1"),
        (sqrt_expectation(7, 38), "VALUE_OR_OVERFLOW", "2.6457513110645905905016157536392604257"),
        (transcendental_expectation("exp", transcendental_interval("exp", "1"), 0),
         "TRANSCENDENTAL", "3"),
        (transcendental_expectation("exp", transcendental_interval("exp", "1"), 38),
         SEMANTIC_ERROR, "3"),
        (transcendental_expectation("log", transcendental_interval("log", "14"), 38),
         "VALUE_OR_OVERFLOW", "2.6390573296152586145225848649013562977"),
    ]:
        require(kind == required_kind, (kind, required_kind, candidate))
        require(matches_reply(kind, expected, "VALUE", candidate) == (kind != SEMANTIC_ERROR))
        require(matches_reply(kind, expected, SEMANTIC_ERROR, "NUMBER_OVERFLOW")
                == (kind in {SEMANTIC_ERROR, "VALUE_OR_OVERFLOW"}))
        if kind == "VALUE_OR_OVERFLOW":
            require(not matches_reply(kind, expected, "VALUE", "0"))
            require(not matches_reply(kind, expected, "VALUE", candidate + "01"))
            require(not matches_reply(kind, expected, "VALUE", candidate + "0"))
            require(not matches_reply(kind, expected, SEMANTIC_ERROR, "INVALID_ARGUMENT"))
            require(not matches_reply(kind, expected, "ERR", "NUMBER_OVERFLOW"))
    # A candidate of the opposite sign is never a GENERAL result, even
    # within two quanta of the true value.
    kind, expected = sqrt_expectation(Fraction(1, 2), 0)
    require(matches_reply(kind, expected, "VALUE", "0"))
    require(matches_reply(kind, expected, "VALUE", "1"))
    require(not matches_reply(kind, expected, "VALUE", "-1"))
    kind, expected = sqrt_expectation(Fraction(1, 9), 1)
    require(kind == "GENERAL")
    for digit in range(1, 7):
        require(matches_reply(kind, expected, "VALUE", f"0.{digit}") == (2 <= digit <= 5))
    tenth = Fraction(1, 10)
    require(not within_transcendental_bound(-1, (Fraction(0), tenth, Fraction(1))))
    require(not within_transcendental_bound(1, (-tenth, Fraction(0), Fraction(1))))
    require(matches_reply("TRANSCENDENTAL", (tenth, 2 * tenth, Fraction(1)), "VALUE", "0"))
    require(matches_reply("TRANSCENDENTAL", (tenth, 2 * tenth, Fraction(1)), "VALUE", "2"))
    require(not matches_reply("TRANSCENDENTAL", (tenth, 2 * tenth, Fraction(1)), "VALUE", "-1"))
    require(matches_reply("TRANSCENDENTAL", (-2 * tenth, -tenth, Fraction(1)), "VALUE", "-1"))
    require(not matches_reply("TRANSCENDENTAL", (-2 * tenth, -tenth, Fraction(1)), "VALUE", "1"))

    for scale in (0, 1, 19, 38):
        unit = Fraction(1, 10**scale)
        for sign in (1, -1):
            tie = sign * (PUBLIC_MAGNITUDE_LIMIT - unit / 2)
            in_range = sign * (PUBLIC_MAGNITUDE_LIMIT - unit * Fraction(3, 5))
            require(power_operation_expectation(in_range, scale)[0] == "VALUE")
            kind, expected = power_expectation(tie, scale)
            require(matches_reply(kind, expected, SEMANTIC_ERROR, "NUMBER_OVERFLOW"))
            require(not matches_reply(kind, expected, "VALUE",
                                      str(sign * (PUBLIC_MAGNITUDE_LIMIT - 1))))



def check_wire_mutations():
    # Fixed positive controls exercise the independent encoder too.
    text = 'a/<>&가😀"\\\x00\x08\x0c\n\r\t\x1f\u2028\u2029'
    canonical = r'"a/\u003c\u003e\u0026가😀\"\\\u0000\b\f\n\r\t\u001f\u2028\u2029"'
    controls = [
        ("plain nested", False, [{"b": ["a", 1, None, True], "a": 2}],
         '[{"b":["a",1,null,true],"a":2}]',
         [('[{"b":["a",1,null,true], "a":2}]', "whitespace after comma"),
          ('[{ "b":["a",1,null,true],"a":2}]', "whitespace after brace"),
          ('[{"b":["a",1,\nnull,true],"a":2}]', "embedded LF"),
          ('[{"a":2,"b":["a",1,null,true]}]', "reordered keys"),
          (r'[{"\u0062":["a",1,null,true],"a":2}]', "escaped key"),
          ('[{"b":["a",1.00,null,true],"a":2}]', "padded nested number")]),
        ("plain string", False, text, canonical,
         [(canonical.replace('"a/', r'"\u0061/'), "optional ASCII escape"),
          (canonical.replace("a/", r"a\/"), "optional slash escape"),
          (canonical.replace(r"\u003c", r"\u003C"), "uppercase hex"),
          (canonical.replace(r"\u003c", "<"), "raw HTML-sensitive character"),
          (canonical.replace(r"\n", r"\u000a"), "alternate control escape"),
          (canonical.replace(r"\u2028", "\u2028"), "raw line separator"),
          (canonical.replace("😀", r"\ud83d\ude00"), "escaped Unicode scalar")]),
        ("number-like string", False, {"v": [100, "100.000"]}, '{"v":[100,"100.000"]}',
         [('{"v":[100,100]}', 'string "100.000" emitted as number 100')]),
        ("tagged context", True, {"b": [1, "a"], "a": None},
         '["feelite/v1",["context",[["b",["list",[["number","1"],["string","a"]]]],'
         '["a",["null"]]]]]',
         [('["feelite/v1", ["context",[["b",["list",[["number","1"],["string","a"]]]],'
           '["a",["null"]]]]]', "whitespace in envelope"),
          ('["feelite/v1",["context",[["a",["null"]],'
           '["b",["list",[["number","1"],["string","a"]]]]]]]', "reordered tagged pairs"),
          ('["feelite/v1",["context",[["b",["list",[["number","1.0"],["string","a"]]]],'
           '["a",["null"]]]]]', "padded tagged decimal"),
          (r'["feelite/v1",["context",[["b",["list",[["number","1"],["string","\u0061"]]]],'
           '["a",["null"]]]]]', "alternate tagged string escape")]),
    ]
    for group, tagged, expected, good, mutants in controls:
        require(matches_reply("VALUE", expected, "VALUE", good.encode("utf-8"), tagged=tagged), group)
        for bad, name in mutants:
            require(bad != good)
            require(not matches_reply("VALUE", expected, "VALUE", bad.encode("utf-8"), tagged=tagged), name)
        print(f"Canonical output self-check ({group}): rejected "
              + ", ".join(name for _, name in mutants))
    for plain in ('1E+2', '100.000', '-0', '27E-1', '1.', '6.', '.5', '+1', '007',
                  ' 1', '1 ', *('9'*n for n in range(39, 46))):
        for tagged in (False, True):
            bad = f'["feelite/v1",["number","{plain}"]]' if tagged else plain
            require(not matches_reply("VALUE", Fraction(plain), "VALUE", bad, tagged=tagged), bad)
            # A tolerance check must not accept a different spelling either.
            value = Fraction(plain)
            want = (value, value, Fraction(1, 10))
            require(not matches_reply("TRANSCENDENTAL", want, "VALUE", bad, tagged=tagged), bad)
    require(matches_reply("TRANSCENDENTAL", (Fraction(1),)*3, "VALUE",
                          b'["feelite/v1",["number","1"]]', tagged=True))
    for tagged in (False, True):
        require(not matches_reply(SEMANTIC_ERROR, "NUMBER_OVERFLOW", "ERR",
                                  b"NUMBER_OVERFLOW", tagged=tagged))
        require(not matches_reply("ERR", "NUMBER_OVERFLOW", "ERR",
                                  b"NUMBER_OVERFLOW ", tagged=tagged))
    for tagged, good in [(False, b'["a",1]'),
                         (True, b'["feelite/v1",["list",[["string","a"],["number","1"]]]]')]:
        expected = (["a", 1], ("W1", "W2"), "E")
        prefix = b"E\tW1,W2\t"
        require(matches_reply("WITH_WARNINGS", expected, "WITH_WARNINGS", prefix+good,
                              tagged=tagged))
        for bad in (b"E\tW2,W1\t"+good, b"\tW1,W2\t"+good, b"E\tW1,W2\t "+good):
            require(not matches_reply("WITH_WARNINGS", expected, "WITH_WARNINGS", bad,
                                      tagged=tagged))
        require(not matches_reply("WITH_WARNINGS", expected, "VALUE", good, tagged=tagged))
        expected = ("E", ("W1", "W2"))
        require(matches_reply("INVALID", expected, "INVALID", b"E\tW1,W2", tagged=tagged))
        require(not matches_reply("INVALID", expected, "INVALID", b"E\tW1", tagged=tagged))
    for expected, bad in [([1, 2], b"[1, 2]"), ({"a": 1}, b'{ "a": 1}'),
                          ([1, 2], b"[1,\n2]"), ("a", br'"\u0061"')]:
        require(not matches_reply("VALUE", expected, "VALUE", bad))
    print("Canonical output self-check: rejected insignificant JSON whitespace, alternate escapes, "
          "reordered/dropped warnings, dropped error, and noncanonical warned value")
    print("Canonical output self-check (both codecs): rejected exponent, padding, signed zero, "
          "invalid numeric spelling, 39–45 digits, and wrong diagnostic channel/text")


def check_json_parsing():
    for tagged, malformed in [(False, b"[1,]"), (True, b'["feelite/v1",["number","1"],]')]:
        with patch(f"{__name__}.wire_bytes", return_value=malformed):
            require(not matches_reply("VALUE", 1, "VALUE", malformed, tagged=tagged), malformed)
            expected = (1, ("W1",), None)
            require(not matches_reply("WITH_WARNINGS", expected, "WITH_WARNINGS",
                                      b"\tW1\t" + malformed, tagged=tagged), malformed)
    print("JSON parsing self-check: rejected malformed standard and tagged replies even with matching bytes")


def check_number_output_agreement():
    source = "exact\t0\tsqrt(2)"
    kind, expected = sqrt_expectation(2, 0)
    standard = b"1"
    tagged = b'["feelite/v1",["number","2"]]'
    host, feel = b"3", b"0"
    require(matches_reply(kind, expected, "VALUE", standard))
    require(matches_reply(kind, expected, "VALUE", tagged, tagged=True))
    require(matches_reply(kind, expected, "VALUE", host, decimal_text=True))
    require(matches_reply(kind, expected, "VALUE", feel, decimal_text=True))
    mismatch = number_output_mismatch(1, source, b"VALUE\t" + standard, b"VALUE\t" + tagged,
                                      b"VALUE\t" + host, b"VALUE\t" + feel)
    require(mismatch is not None, "accepted four differing GENERAL replies")
    require(all(part in mismatch for part in (f"row 1 ({source!r})", repr(standard),
                                               repr(tagged), repr(host), repr(feel))), mismatch)
    require(number_output_mismatch(1, source, b"VALUE\t2", b"VALUE\t" + tagged,
                                   b"VALUE\t2", b"VALUE\t2") is None)
    overflow = b"NULL_WITH_ERROR\tNUMBER_OVERFLOW"
    require(number_output_mismatch(1, source, overflow, overflow, overflow, overflow) is None)
    require(number_output_mismatch(1, source, overflow, overflow, overflow, b"VALUE\t2") is not None)
    print(f"Numeric output agreement self-check: rejected {mismatch}")


def check_log_constants():
    # ln(10) = 6*atanh(1/3) + 2*atanh(1/9). For x=1/d the positive
    # remainder after m terms is bounded by
    # x**(2*m+1) / ((2*m+1) * (1 - x**2)).
    a, b = rational_atanh_interval(3, 120), rational_atanh_interval(9, 60)
    source = (ROOT / "decnum/src/fixed_exp_log.rs").read_text()
    precision = int(re.search(r"const GRID_DIGITS: i128 = (\d+);", source)[1])
    scale = 10**precision

    def read_constant(name):
        match = re.search(rf"const {name}: Words = \[(.*?)\];", source, re.S)
        require(match is not None, f"production {name} missing")
        words = [int(word.strip().replace("_", ""), 0)
                 for word in match[1].split(",") if word.strip()]
        return sum(word << (64*i) for i, word in enumerate(words))

    require(read_constant("GRID") == scale, ("GRID", precision))
    for name, low, high in [
        ("LN2", 2*a[0], 2*a[1]),
        ("LN10", 6*a[0] + 2*b[0], 6*a[1] + 2*b[1]),
    ]:
        lower = read_constant(name)
        require(lower < low*scale < high*scale < lower + 1, (name, precision))



def build_spec_probe():
    # Cargo's artifact record is authoritative even with a separate target
    # directory. Never run a leftover probe from a different build.
    build = subprocess.run(
        ["cargo", "build", "--locked", "--offline", "-p", "feelite",
         "--example", "spec_probe", "--message-format=json-render-diagnostics"],
        cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE,
    )
    executables = set()
    for line in build.stdout.splitlines():
        artifact = json.loads(line)
        if artifact.get("reason") != "compiler-artifact":
            continue
        target = artifact["target"]
        if target["name"] == "spec_probe" and "example" in target["kind"]:
            if executable := artifact.get("executable"):
                executables.add(executable)
    if len(executables) != 1:
        raise SystemExit(f"expected one Cargo spec_probe executable, got {len(executables)}")
    return executables.pop()

def check_campaign(probe, cases, campaign_failures, format_name, option=None):
    request = ("\n".join(row[0] for row in cases) + "\n").encode("utf-8")
    command = [probe, option] if option else [probe]
    tagged = option == "--tagged-json"
    decimal_text = option in ("--host-decimal", "--feel-decimal")
    response = subprocess.run(command, input=request, capture_output=True, cwd=ROOT,
                              check=True).stdout
    # Keep the product bytes intact: LF alone delimits reply frames.
    if not response.endswith(b"\n"):
        raise SystemExit(f"{format_name} probe reply is not LF-terminated")
    rows = response[:-1].split(b"\n")
    if len(rows) != len(cases):
        raise SystemExit(f"{format_name}: expected {len(cases)} replies, got {len(rows)}")
    failures = []
    for (source, kind, expected), row in zip(cases, rows):
        channel, sep, actual = row.partition(b"\t")
        if not sep or not channel.isascii() or not matches_reply(
            kind, expected, channel.decode("ascii"), actual, tagged=tagged, decimal_text=decimal_text,
        ):
            failures.append(f"{source}: expected {kind} {expected!r}, got {row!r}")
    if failures:
        campaign_failures.append(f"{format_name}: {len(failures)} of {len(cases)} cases failed:\n"
                                 + "\n".join(failures[:50]))
    else:
        print(f"Independent specification campaign ({format_name}): {len(cases)} cases, 0 failures")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--self-check", action="store_true",
                      help="exercise the oracle with hand-written replies without running the probe")
    mode.add_argument("--log-constants", action="store_true",
                      help="check the production decimal grid, LN2 and LN10 independently")
    args = parser.parse_args()
    if args.log_constants:
        check_log_constants()
        print("Decimal grid constants: GRID matches 10**GRID_DIGITS; LN2 and LN10 match independent rational bounds")
        return
    check_expectation_helpers()
    check_wire_mutations()
    check_json_parsing()
    check_number_output_agreement()
    if args.self_check:
        return
    generate()
    probe = build_spec_probe()
    failures = []
    standard = check_campaign(probe, CASES, failures, "standard JSON")
    tagged = check_campaign(probe, CASES, failures, "tagged JSON", "--tagged-json")
    # Test the raw public text, not a JSON surrogate for either boundary.
    # The probe requires the host value to be Number and the FEEL one String.
    numeric_indices = [
        i for i, (_, kind, expected) in enumerate(CASES)
        if kind in {"GENERAL", "TRANSCENDENTAL", "VALUE_OR_OVERFLOW"}
        or (kind == "VALUE" and type(expected) in (int, Decimal, Fraction))
    ]
    numeric = [CASES[i] for i in numeric_indices]
    host = check_campaign(probe, numeric, failures, "Number::to_decimal_text", "--host-decimal")
    feel = check_campaign(probe, numeric, failures, "FEEL string(number)", "--feel-decimal")
    mismatches = []
    for j, i in enumerate(numeric_indices):
        mismatch = number_output_mismatch(i + 1, CASES[i][0], standard[i], tagged[i], host[j], feel[j])
        if mismatch is not None:
            mismatches.append(mismatch)
    if mismatches:
        failures.append(f"Numeric output agreement: {len(mismatches)} of {len(numeric)} cases failed:\n"
                        + "\n".join(mismatches))
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"Numeric output agreement (all four paths): {len(numeric)} cases, 0 failures")


if __name__ == "__main__":
    main()
