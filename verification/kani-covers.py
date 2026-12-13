# SPDX-License-Identifier: Apache-2.0
import re
import sys
from pathlib import Path

DECNUM = {
    "discard_tracks_leading_digits_and_sticky_bit": 6,
    "mul10": 4,
    "compare_equal_width": 4,
    "discard_midpoint": 5,
    "abs_diff_i64": 3,
    "filter_callback": 3,
    "filter_endpoint_limit": 4,
    "from_u32_i64": 2,
    "rposition_short_prefix": 3,
    "rposition_remaining_prefix": 6,
    "first_mut": 3,
    "pow_ten_u128": 2,
    "from_u32": 2,
    "from_u8": 2,
    "bit_width": 3,
    "pow_zero_or_one": 3,
    "ref_cmp": 3,
    "is_ge": 3,
    "then_some": 2,
    "pow_ge_two_exp_zero_or_one": 2,
    "pow_exp_02": 2,
    "pow_exp_03": 2,
    "pow_exp_04": 2,
    "pow_exp_05": 2,
    "pow_exp_06": 2,
    "pow_exp_07": 2,
    "pow_exp_08_to_15": 2,
    "pow_exp_16_to_31": 2,
    "pow_exp_32_to_63": 2,
    "carrying_mul_add_zero": 2,
    "carrying_mul_add_any": 2,
    "into_iter_mut": 1,
    "option_and_then": 3,
    "option_question_mark": 2,
    "iter_cmp_lexicographic": 4,
    "map_or": 3,
    "rposition_four": 4,
    "rposition_eight": 4,
    "scale_n00": 2,
    "scale_n01": 3,
    "scale_n02": 3,
    "scale_n03": 3,
    "scale_n04": 3,
    "scale_n05": 3,
    "scale_n06": 3,
    "scale_n07": 3,
    "scale_n08": 3,
    "scale_above_max": 3,
    "compose_out_of_place_word_division": 2,
    "integer_words_all_prefixes": 4,
    "integer_words_four_unstubbed": 2,
    "integer_words_eight_unstubbed": 2,
    "normalize_upper_exponent_max_plus_one": 6,
    "normalize_upper_exponent_max_plus_two": 6,
    "normalize_upper_exponent_upper_cohort": 6,
    "root_limb_matches_widened_reference": 1,
    "limb_add_sub_preserve_carry_and_borrow": 1,
    "multiply_add_matches_reference_on_four_words": 1,
    "multiply_words_empty_left": 1,
    "multiply_words_empty_right": 1,
    **{f"multiply_words_{a}_{b}": 1 for a, b in [(1, 1), (1, 2), (2, 1), (3, 1)]},
    **{f"multiply_trace_{a}_{b}": 1 for a in range(1, 5) for b in range(1, 5)},
    **{f"word_division_exact_w{n}_k01": 1 for n in range(1, 5)},
    **{f"word_division_exact_w1_k{k}": 1 for k in range(15, 20)},
    **{f"writer_{kind}{n}": 1 for kind in ("frame", "start") for n in range(5)},
    **{f"writer_exact_{w}": 1 for w in ("1_7", "8_8", "9_9")},
    "compact_decimal_order_matches_common_quantum": 2,
    "normalize_empty": 3,
    "normalize_odd_inside": 2,
    "normalize_odd_below": 2,
    "normalize_odd_upper_pad": 2,
    "normalize_odd_two_words": 2,
    "normalize_pair_at_lower_limit": 2,
    "normalize_any_word_at_upper_limits": 2,
    "quantum_half_all_shifts": 3,
    "quantum_above_midpoint": 1,
    "divide_four_words_by_two": 2,
    "divide_four_words_by_five": 2,
    "compose_word_division": 2,
    "direct_remainder_bound": 2,
    "block_traversal": 2,
    "fixed_quantum_agrees_with_integer_neighbors": 3,
    "actual_fixed_i64_u8_boundary_unwind6": 3,
    "actual_reduce_denominator_u4_unwind8": 3,
    "scale_matches_reference_for_any_multiply": 3,
    "fixed_parts_order_matches_reference_for_any_scale": 3,
}

CORE = {
    "cached_overflow_precedes_cap": 1,
    "cached_fractional_precision_precedes_cap": 1,
    "cached_precision_precedes_cap": 1,
    "zero_text_and_cap": 2,
    "render_string_rejects_before_advance": 3,
    "actual_fixed_decimal_zero_is_ascii": 1,
    "actual_rendered_decimal_matches_independent_positional_bytes": 1,
    "actual_decimal_placement_at_public_extremes": 1,
    "configured_limits_match_checked_integer_conversions": 2,
    "numeric_ordering_follows_the_order": 3,
    "numeric_operator_lt_follows_the_order": 3,
    "numeric_operator_le_follows_the_order": 3,
    "numeric_operator_gt_follows_the_order": 3,
    "numeric_operator_ge_follows_the_order": 3,
    "numeric_operator_eq_follows_the_order": 3,
    "numeric_operator_ne_follows_the_order": 3,
    "numeric_equality_follows_the_order": 3,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(log, expected):
    count = len(expected)
    summary = f"Complete - {count} successfully verified harnesses, 0 failures, {count} total."
    active = {}
    seen = set()
    passed = set()
    block = None
    next_worker = None
    covers = None
    summaries = 0
    for raw in log.splitlines():
        tagged = re.fullmatch(r"Thread (\d+):\s*(.*)", raw)
        worker, line = tagged.groups() if tagged else (None, raw)
        if not line and tagged:
            next_worker = worker
        if m := re.fullmatch(r"Checking harness (?:\w+::)*(\w+)\.\.\.", line):
            name = m[1]
            require(name in expected and name not in seen, f"unexpected or repeated harness: {name}")
            require(worker not in active, f"missing result for {active.get(worker)}")
            seen.add(name)
            active[worker] = name
        if line.strip() == "VERIFICATION RESULT:":
            require(block is None, f"incomplete result for {block}")
            key = worker if tagged else next_worker
            require(key in active, f"result without a matching harness for worker {key}")
            block = active.pop(key)
            next_worker = None
            covers = None
        if m := re.fullmatch(r"\s*\*\* (\d+) of (\d+) cover properties satisfied\s*", line):
            require(block is not None and covers is None, f"unexpected cover report: {line}")
            covers = (int(m[1]), int(m[2]))
        if line.startswith("VERIFICATION:-"):
            require(block is not None, f"verification status without a harness: {line}")
            want = expected[block]
            require(line.strip() == "VERIFICATION:- SUCCESSFUL", f"{block}: {line}")
            require(covers == (want, want), f"{block}: expected {want}/{want} covers, got {covers}")
            passed.add(block)
            block = None
        if raw == summary:
            summaries += 1
    require(summaries == 1, f"missing or repeated suite summary: {summary}")
    require(passed == expected.keys(), f"missing results: {sorted(expected.keys() - passed)}")


if __name__ == "__main__":
    suite, path = sys.argv[1:]
    try:
        check(Path(path).read_text(), {"decnum": DECNUM, "core": CORE}[suite])
    except ValueError as error:
        sys.exit(f"Kani {suite}: {error}")
