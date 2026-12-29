# SPDX-License-Identifier: Apache-2.0
import re
import sys
from pathlib import Path

DECNUM = {
    "exact_i128_unsigned_abs": 3,
    "exact_i128_try_from_exponent": 8,
    "exact_u64_carrying_add_borrowing_sub": 8,
    "exact_u64_trailing_zeros_divisibility": 4,
    "rposition_fresh_middle_widths": 3,
    "slice_next_and_next_back_up_to_eight": 3,
    "combine_u64_width4": 4,
    "combine_u64_width5": 4,
    "combine_u64_width7": 4,
    "compare_u64_width5": 4,
    "compare_u64_width7": 4,
    "compare_u64_width8": 4,
    "integer_words_width14": 3,
    "combine_eight_words_all_inputs": 4,
    "positive_decimal_new_keeps_exactly_nonnegative_nonzero": 5,
    "discard_tracks_leading_digits_and_sticky_bit": 6,
    "compare_equal_width": 4,
    "discard_midpoint": 5,
    "abs_diff_i64": 3,
    "iteration_endpoint_integer": 6,
    "iteration_endpoint_tenths": 3,
    "from_u32_i64": 2,
    "rposition_short_prefix": 3,
    "rposition_remaining_prefix": 6,
    "first_mut": 3,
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
    "zip_mut_shared_u64_widths_through_eight": 4,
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
    **{f"writer_frame{n}": 1 for n in range(5)},
    **{f"writer_start{n}": 3 for n in range(5)},
    **{f"writer_exact_{w}": 1 for w in ("1_7", "8_8", "9_9")},
    "compact_decimal_order_matches_common_quantum": 2,
    "normalize_empty": 3,
    "normalize_odd_inside": 2,
    "normalize_odd_below": 2,
    "normalize_odd_upper_pad": 2,
    "normalize_odd_two_words": 2,
    "normalize_scalar_u64_bounds_zero_and_odd": 5,
    "normalize_scalar_u64_bounds_upper": 4,
    "normalize_scalar_u64_bounds_lower_pair": 2,
    **{f"normalize_scalar_u64_odd_upper_{places:02}": 2 for places in (1, 19, 20, 38, 39, 58, 59)},
    "normalize_scalar_u128_odd_two_words": 2,
    "normalize_pair_at_lower_limit": 2,
    "normalize_any_word_at_upper_limits": 2,
    "irreducible_wide_coefficient_is_rejected": 4,
    "normalize_padded_product_in_range": 2,
    "normalize_padded_maximum_at_min_exponent": 2,
    "divide_four_words_by_two": 2,
    "divide_four_words_by_five": 2,
    "compose_word_division": 2,
    **{f"word_division_identity_w{n}": 2 for n in range(1, 5)},
    "direct_remainder_bound": 2,
    **{f"add_to_lengths_{a}_{b}": 1 + (a + b != 0) + (a != 0 and b != 0) for a in range(5) for b in range(5)},
    "block_traversal": 2,
    "fixed_quantum_agrees_with_integer_neighbors": 3,
    "actual_fixed_i64_u8_boundary_unwind6": 3,
    "scale_matches_reference_for_any_multiply": 3,
    "fixed_parts_order_matches_reference_for_any_scale": 3,
    "fixed_order_sign_or_wide_shift_matches_reference": 4,
    "fixed_order_same_exponent_matches_reference": 1,
    "fixed_order_narrow_shift_above_reference_limit_matches_reference": 1,
    "narrow_entry_matches_reference": 3,
    "exact_order_dispatches_by_coefficient_width": 3,
    "narrow_scaled_order_matches_reference_projection": 6,
    **{
        f"median_positions_{width}_len_{n}": 2 + (n > 1)
        for width in ("word", "double_word", "wide")
        for n in range(1, 9)
    },
}

SCALAR_QUOTIENTS = {
    "quantum_scalar_u64_small_nonpositive_shifts": 4,
    "quantum_scalar_u128_small_nonpositive_shifts": 4,
    "quantum_scalar_u64_small_positive_shifts": 5,
}

CORE = {
    "wide_slots_store_from_arbitrary_state": 5,
    "wide_slots_store_three_from_empty": 1,
    "median_central_references": 4,
    "sum_scalar_arguments": 11,
    **{f"separated_bands_width_{n}": 6 for n in range(1, 9)},
    "cached_overflow_skips_rendering": 1,
    "cached_fractional_precision_skips_rendering": 1,
    "cached_precision_skips_rendering": 1,
    "zero_text_is_canonical": 2,
    "render_string_rejects_before_advance": 3,
    "actual_fixed_decimal_zero_is_ascii": 1,
    "render_public_zero_any_exponent_and_sign": 2,
    "actual_rendered_decimal_matches_independent_positional_bytes": 1,
    "actual_decimal_placement_at_public_extremes": 1,
    "comparison_word_count_matches_product": 2,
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
        check(Path(path).read_text(), {"decnum": DECNUM, "core": CORE, "scalar-quotients": SCALAR_QUOTIENTS}[suite])
    except ValueError as error:
        sys.exit(f"Kani {suite}: {error}")
