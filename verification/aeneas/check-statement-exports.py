# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import sys

FINAL = {
    ("Feelite", "ExactDecimalArithmeticProof", f"{name}_holds"): ("Feelite", "ExactDecimalArithmeticFinalStatementTypes", name)
    for name in ("arithmetic", "independent", "canonical", "success", "representation")
}
FINAL["Feelite", "ExactDecimalArithmeticPremises", "premisesJointlySatisfiable"] = (
    "Feelite", "ExactDecimalArithmeticPremises", "JointSatisfiability"
)
FINAL.update({
    ("Feelite", "ExactArithmeticWithNormalization", name):
        ("Feelite", "ExactArithmeticWithNormalization", name.capitalize())
    for name in ("arithmetic", "independent", "canonical", "success", "representation")
})
FINAL["Feelite", "ExactArithmeticPremiseWitness", "premisesJointlySatisfiable"] = (
    "Feelite", "ExactArithmeticPremiseWitness", "Satisfiable"
)
AXIOMS = {
    ("propext",),
    ("Classical", "choice"),
    ("Quot", "sound"),
    ("feelite_decnum", "core", "num", "U64", "carrying_add"),
    ("feelite_decnum", "core", "num", "U64", "borrowing_sub"),
    ("feelite_decnum", "core", "num", "U64", "trailing_zeros"),
    ("feelite_decnum", "Shared0A", "Insts", "CoreCmpOrd", "cmp"),
    ("feelite_decnum", "core", "num", "U64", "carrying_mul_add"),
    ("feelite_decnum", "core", "slice", "Slice", "first_mut"),
    ("feelite_decnum", "core", "iter", "traits", "iterator", "Iterator", "cmp", "default"),
    ("feelite_decnum", "core", "iter", "traits", "iterator", "Iterator", "rposition", "default"),
    ("feelite_decnum", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "rposition"),
}


PREFIX_FINAL = {
    ("Feelite", "PowerPrefixMultiply", "multiply_prefix_correct"): ("Feelite", "PowerPrefixMultiplySpec", "Statement")
}
BOUND_INCREMENT_FINAL = {
    ("Feelite", "BoundIncrementProof", "increment_correct"):
        ("Feelite", "BoundIncrementSpec", "Statement")
}
LEAN_AXIOMS = {("propext",), ("Classical", "choice"), ("Quot", "sound")}

FACTOR_FINAL = {
    ("Feelite", "ProductDecimalFactors", name): ("Feelite", "ProductDecimalFactorsSpec", statement)
    for name, statement in (
        ("satisfiable", "Satisfiable"),
        ("split_correct", "SplitStatement"),
        ("product_correct", "ProductStatement"),
    )
}
FACTOR_AXIOMS = LEAN_AXIOMS

RESTORE_FINAL = {
    ("Feelite", "RestoringSquareRoot", "satisfiable"): ("Feelite", "RestoringSquareRootSpec", "Satisfiable"),
    ("Feelite", "RestoringSquareRoot", "restoring_correct"): ("Feelite", "RestoringSquareRootSpec", "Statement"),
}
RESTORE_AXIOMS = LEAN_AXIOMS | {
    ('feelite_decnum', 'MutASlice', 'Insts', 'CoreIterTraitsCollectIntoIteratorMutATIterMut', 'into_iter'),
    ('feelite_decnum', 'core', 'cmp', 'Ordering', 'Insts', 'CoreCmpPartialEqOrdering', 'eq'),
    ('feelite_decnum', 'core', 'iter', 'traits', 'iterator', 'Iterator', 'cmp', 'default'),
    ('feelite_decnum', 'core', 'num', 'U64', 'borrowing_sub'),
    ('feelite_decnum', 'core', 'num', 'U64', 'carrying_add'),
    ('feelite_decnum', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
}


STORE_FINAL = {
    ("Feelite", "SquareRootResultStorage", "satisfiable"): ("Feelite", "SquareRootResultStorageSpec", "Satisfiable"),
    ("Feelite", "SquareRootResultStorage", "statement"): ("Feelite", "SquareRootResultStorageSpec", "Statement"),
}
STORE_AXIOMS = LEAN_AXIOMS | {
    ('feelite_decnum', 'alloc', 'vec', 'Vec', 'as_mut_slice'),
    ('feelite_decnum', 'core', 'num', 'U64', 'carrying_mul_add'),
    ('feelite_decnum', 'core', 'num', 'U64', 'trailing_zeros'),
    ('feelite_decnum', 'core', 'slice', 'Slice', 'first_mut'),
    ('feelite_decnum', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
}


GRID_FINAL = {
    ("Feelite", "SquareRootScaleGrid", "satisfiable"): ("Feelite", "SquareRootScaleGridSpec", "Satisfiable"),
    ("Feelite", "SquareRootScaleGrid", "zero"): ("Feelite", "SquareRootScaleGridSpec", "ZeroValue"),
    ("Feelite", "SquareRootScaleGrid", "count"): ("Feelite", "SquareRootScaleGridSpec", "CountStatement"),
    ("Feelite", "SquareRootScaleGrid", "tiny"): ("Feelite", "SquareRootScaleGridSpec", "TinyStatement"),
}
GRID_AXIOMS = LEAN_AXIOMS | {
    ('feelite_decnum', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
}


ALIGN_FINAL = {
    ("Feelite", "SumDecimalAlignment", "steps"): ("Feelite", "SumDecimalAlignmentSpec", "Steps"),
    ("Feelite", "SumDecimalAlignment", "shift"): ("Feelite", "SumDecimalAlignmentSpec", "Shift"),
    ("Feelite", "SumDecimalAlignment", "exact_value"): ("Feelite", "SumDecimalAlignmentSpec", "Exact"),
    ("Feelite", "SumDecimalAlignment", "satisfiable"): ("Feelite", "SumDecimalAlignmentSpec", "Satisfiable"),
    ("Feelite", "SumDecimalAlignment", "scaling"): ("Feelite", "SumDecimalAlignmentSpec", "ScaleStatement"),
    ("Feelite", "SumDecimalAlignment", "statement"): ("Feelite", "SumDecimalAlignmentSpec", "Statement"),
}
ALIGN_AXIOMS = LEAN_AXIOMS | {
    ('feelite_decnum', 'core', 'num', 'U64', 'carrying_mul_add'),
    ('feelite_decnum', 'core', 'slice', 'Slice', 'first_mut'),
    ('feelite_decnum', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
}


ACC_FINAL = {
    ("Feelite", "SignedSumAccumulator", "lexical"): ("Feelite", "SignedSumAccumulatorSpec", "LexStatement"),
    ("Feelite", "SignedSumAccumulator", "satisfiable"): ("Feelite", "SignedSumAccumulatorSpec", "Satisfiable"),
    ("Feelite", "SignedSumAccumulator", "ordering"): ("Feelite", "SignedSumAccumulatorSpec", "OrderStatement"),
    ("Feelite", "SignedSumAccumulator", "aligned"): ("Feelite", "SignedSumAccumulatorSpec", "AddStatement"),
    ("Feelite", "SignedSumAccumulator", "statement"): ("Feelite", "SignedSumAccumulatorSpec", "Statement"),
}
ACC_AXIOMS = ALIGN_AXIOMS | {
    ('feelite_decnum', 'alloc', 'vec', 'Vec', 'Insts', 'CoreDefaultDefault', 'default'),
    ('feelite_decnum', 'core', 'cmp', 'Ordering', 'Insts', 'CoreCmpPartialEqOrdering', 'eq'),
    ('feelite_decnum', 'core', 'iter', 'traits', 'iterator', 'Iterator', 'cmp', 'default'),
    ('feelite_decnum', 'alloc', 'vec', 'Vec', 'truncate'),
    ('feelite_decnum', 'core', 'num', 'U64', 'borrowing_sub'),
    ('feelite_decnum', 'core', 'num', 'U64', 'carrying_add'),
}


STREAM_FINAL = {
    ("Feelite", "AggregateDigitStream", name): ("Feelite", "AggregateDigitStreamSpec", statement)
    for name, statement in (
        ("satisfiable", "Satisfiable"),
        ("digit_correct", "DigitStatement"),
        ("append_correct", "AppendStatement"),
        ("stream_correct", "StreamStatement"),
        ("overflow_correct", "Overflow"),
    )
}
STREAM_AXIOMS = LEAN_AXIOMS | {
    ("feelite_decnum", "core", "num", "U64", "carrying_mul_add"),
}


GROW_FINAL = {
    ("Feelite", "AggregateDecimalExpansion", "expand"): ("Feelite", "AggregateDecimalExpansionSpec", "ExpansionStatement"),
    ("Feelite", "AggregateDecimalExpansion", "termination"): ("Feelite", "AggregateDecimalExpansionSpec", "TerminationStatement"),
    ("Feelite", "AggregateDecimalExpansion", "first"): ("Feelite", "AggregateDecimalExpansionSpec", "FirstStatement"),
    ("Feelite", "AggregateDecimalExpansion", "choice"): ("Feelite", "AggregateDecimalExpansionSpec", "ChoiceStatement"),
    ("Feelite", "AggregateDecimalExpansion", "carry"): ("Feelite", "AggregateDecimalExpansionSpec", "CarryStatement"),
    ("Feelite", "AggregateDecimalExpansion", "reject"): ("Feelite", "AggregateDecimalExpansionSpec", "RejectionStatement"),
    ("Feelite", "AggregateDecimalExpansion", "statement"): ("Feelite", "AggregateDecimalExpansionSpec", "Statement"),
    ("Feelite", "AggregateDigitStream", "satisfiable"): ("Feelite", "AggregateDigitStreamSpec", "Satisfiable"),
}


DROP_FINAL = {
    ("Feelite", "AggregateDecimalDownshift", "satisfiable"): ("Feelite", "AggregateDecimalDownshiftSpec", "Satisfiable"),
    ("Feelite", "AggregateDecimalDownshift", "midpoint"): ("Feelite", "AggregateDecimalDownshiftSpec", "MidpointStatement"),
    ("Feelite", "AggregateDecimalDownshift", "nearest"): ("Feelite", "AggregateDecimalDownshiftSpec", "RoundStatement"),
    ("Feelite", "AggregateDecimalDownshift", "discard"): ("Feelite", "AggregateDecimalDownshiftSpec", "DiscardStatement"),
    ("Feelite", "AggregateDecimalDownshift", "statement"): ("Feelite", "AggregateDecimalDownshiftSpec", "Statement"),
}
DROP_AXIOMS = LEAN_AXIOMS | {
    ('feelite_decnum', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
}


MID_FINAL = {
    ("Feelite", "SquareRootMidpoint", "satisfiable"): ("Feelite", "SquareRootMidpointSpec", "Satisfiable"),
    ("Feelite", "SquareRootMidpoint", "ready"): ("Feelite", "SquareRootMidpointSpec", "ReadyStatement"),
    ("Feelite", "SquareRootMidpoint", "direct"): ("Feelite", "SquareRootMidpointSpec", "DirectStatement"),
    ("Feelite", "SquareRootMidpoint", "choice"): ("Feelite", "SquareRootMidpointSpec", "ChoiceStatement"),
    ("Feelite", "SquareRootMidpoint", "restore"): ("Feelite", "SquareRootMidpointSpec", "RestoreStatement"),
    ("Feelite", "SquareRootMidpoint", "statement"): ("Feelite", "SquareRootMidpointSpec", "Statement"),
}
MID_AXIOMS = RESTORE_AXIOMS


LIFT_FINAL = {
    ("Feelite", "SquareRootStorageDecision", "satisfiable"): ("Feelite", "SquareRootStorageDecisionSpec", "Satisfiable"),
    ("Feelite", "SquareRootStorageDecision", "geometry"): ("Feelite", "SquareRootStorageDecisionSpec", "GeometryStatement"),
    ("Feelite", "SquareRootStorageDecision", "rounding"): ("Feelite", "SquareRootStorageDecisionSpec", "RoundingStatement"),
    ("Feelite", "SquareRootStorageDecision", "space"): ("Feelite", "SquareRootStorageDecisionSpec", "SpaceStatement"),
    ("Feelite", "SquareRootStorageDecision", "storage"): ("Feelite", "SquareRootStorageDecisionSpec", "StorageStatement"),
    ("Feelite", "SquareRootStorageDecision", "statement"): ("Feelite", "SquareRootStorageDecisionSpec", "Statement"),
}
LIFT_AXIOMS = MID_AXIOMS | STORE_AXIOMS


PREP_FINAL = {
    ("Feelite", "ScaledRadicand", "satisfiable"): ("Feelite", "ScaledRadicandSpec", "Satisfiable"),
    ("Feelite", "ScaledRadicand", "cut"): ("Feelite", "ScaledRadicandSpec", "CutStatement"),
    ("Feelite", "ScaledRadicand", "division"): ("Feelite", "ScaledRadicandSpec", "DivisionStatement"),
    ("Feelite", "ScaledRadicand", "division_positive"): ("Feelite", "ScaledRadicandSpec", "PositiveDivisionStatement"),
    ("Feelite", "ScaledRadicand", "prepared_steps"): ("Feelite", "ScaledRadicandSpec", "PreparedStepsStatement"),
    ("Feelite", "ScaledRadicand", "digits"): ("Feelite", "ScaledRadicandSpec", "DigitStatement"),
    ("Feelite", "ScaledRadicand", "scale"): ("Feelite", "ScaledRadicandSpec", "ScaleStatement"),
    ("Feelite", "ScaledRadicand", "layout"): ("Feelite", "ScaledRadicandSpec", "LayoutStatement"),
    ("Feelite", "ScaledRadicand", "domain"): ("Feelite", "ScaledRadicandSpec", "DomainStatement"),
    ("Feelite", "ScaledRadicand", "preparation"): ("Feelite", "ScaledRadicandSpec", "PreparationStatement"),
    ("Feelite", "ScaledRadicand", "preparation_with_division"):
        ("Feelite", "ScaledRadicandSpec", "PreparationWithDivisionStatement"),
    ("Feelite", "ScaledRadicand", "statement"): ("Feelite", "ScaledRadicandSpec", "Statement"),
}
PREP_AXIOMS = LIFT_AXIOMS | DROP_AXIOMS | STREAM_AXIOMS


MEAN_FINAL = {
    ("Feelite", "MeanQuotient", "satisfiable"): ("Feelite", "MeanQuotientSpec", "Satisfiable"),
    ("Feelite", "MeanQuotient", "value"): ("Feelite", "MeanQuotientSpec", "ValueStatement"),
    ("Feelite", "MeanQuotient", "empty"): ("Feelite", "MeanQuotientSpec", "EmptyStatement"),
    ("Feelite", "MeanQuotient", "start"): ("Feelite", "MeanQuotientSpec", "StartStatement"),
    ("Feelite", "MeanQuotient", "start_positive"): ("Feelite", "MeanQuotientSpec", "PositiveStartStatement"),
    ("Feelite", "MeanQuotient", "start_steps"): ("Feelite", "MeanQuotientSpec", "StartStepsStatement"),
    ("Feelite", "MeanQuotient", "space"): ("Feelite", "MeanQuotientSpec", "SpaceStatement"),
    ("Feelite", "MeanQuotient", "down"): ("Feelite", "MeanQuotientSpec", "DownStatement"),
    ("Feelite", "MeanQuotient", "up"): ("Feelite", "MeanQuotientSpec", "UpStatement"),
    ("Feelite", "MeanQuotient", "refusal"): ("Feelite", "MeanQuotientSpec", "RefusalStatement"),
    ("Feelite", "MeanQuotient", "statement"): ("Feelite", "MeanQuotientSpec", "Statement"),
}
MEAN_AXIOMS = DROP_AXIOMS | STORE_AXIOMS | STREAM_AXIOMS

MEAN_RUN_FINAL = {
    ("Feelite", "MeanQuotientRun", "statement"): ("Feelite", "MeanQuotientRunSpec", "Statement"),
    ("Feelite", "MeanQuotientRunModel", "satisfiable"): ("Feelite", "MeanQuotientRunSpec", "Satisfiable"),
}
MEAN_RUN_AXIOMS = MEAN_AXIOMS | {
    ('feelite_decnum', 'core', 'iter', 'traits', 'iterator', 'Iterator', 'cmp', 'default'),
    ('feelite_decnum', 'alloc', 'vec', 'Vec', 'reserve_exact'),
    ('feelite_decnum', 'alloc', 'vec', 'Vec', 'truncate'),
    ('feelite_decnum', 'core', 'cmp', 'Ordering', 'is_eq'),
    ('feelite_decnum', 'core', 'cmp', 'Ordering', 'is_gt'),
    ('feelite_decnum', 'core', 'num', 'niche_types', 'NonZeroU64Inner'),
    ('feelite_decnum', 'core', 'num', 'niche_types', 'NonZeroU64Inner', 'Insts', 'CoreCloneClone', 'clone'),
    ('feelite_decnum', 'core', 'num', 'nonzero', 'NonZero'),
    ('feelite_decnum', 'core', 'num', 'nonzero', 'NonZero', 'get'),
    ('feelite_decnum', 'core', 'num', 'nonzero', 'NonZero', 'new'),
    ('feelite_decnum', 'core', 'slice', 'Slice', 'first'),
    ('feelite_decnum', 'alloc', 'vec', 'Vec', 'as_mut_slice'),
}


MOMENT_FINAL = {
    ("Feelite", "SampleVarianceMoment", "satisfiable"): ("Feelite", "SampleVarianceMomentSpec", "Satisfiable"),
    ("Feelite", "SampleVarianceMoment", "basis"): ("Feelite", "SampleVarianceMomentSpec", "BasisStatement"),
    ("Feelite", "SampleVarianceMoment", "denominator"): ("Feelite", "SampleVarianceMomentSpec", "DenominatorStatement"),
    ("Feelite", "SampleVarianceMoment", "measure"): ("Feelite", "SampleVarianceMomentSpec", "MeasureStatement"),
    ("Feelite", "SampleVarianceMoment", "row"): ("Feelite", "SampleVarianceMomentSpec", "RowStatement"),
    ("Feelite", "SampleVarianceMoment", "profile"): ("Feelite", "SampleVarianceMomentSpec", "ProfileStatement"),
    ("Feelite", "SampleVarianceMoment", "pair_identity"): ("Feelite", "SampleVarianceMomentSpec", "PairStatement"),
    ("Feelite", "SampleVarianceMoment", "fold_correct"): ("Feelite", "SampleVarianceMomentSpec", "FoldStatement"),
    ("Feelite", "SampleVarianceMoment", "exact_moments"): ("Feelite", "SampleVarianceMomentSpec", "ExactStatement"),
    ("Feelite", "SampleVarianceMoment", "bounds"): ("Feelite", "SampleVarianceMomentSpec", "BoundsStatement"),
    ("Feelite", "SampleVarianceMoment", "encoding"): ("Feelite", "SampleVarianceMomentSpec", "EncodingStatement"),
    ("Feelite", "SampleVarianceMoment", "ready"): ("Feelite", "SampleVarianceMomentSpec", "ReadyStatement"),
    ("Feelite", "SampleVarianceMoment", "ready_with_division"):
        ("Feelite", "SampleVarianceMomentSpec", "ReadyWithDivisionStatement"),
    ("Feelite", "SampleVarianceMoment", "statement"): ("Feelite", "SampleVarianceMomentSpec", "Statement"),
}
MOMENT_AXIOMS = ALIGN_AXIOMS | PREP_AXIOMS


FOLD_FINAL = {
    ("Feelite", "SumBandFold", "satisfiable"): ("Feelite", "SumBandFoldSpec", "Satisfiable"),
    ("Feelite", "SumBandFold", "borrow"): ("Feelite", "SumBandFoldSpec", "BorrowStatement"),
    ("Feelite", "SumBandFold", "plan"): ("Feelite", "SumBandFoldSpec", "PlanStatement"),
    ("Feelite", "SumBandFold", "size"): ("Feelite", "SumBandFoldSpec", "SizeStatement"),
    ("Feelite", "SumBandFold", "growth"): ("Feelite", "SumBandFoldSpec", "GrowthStatement"),
    ("Feelite", "SumBandFold", "merge"): ("Feelite", "SumBandFoldSpec", "MergeStatement"),
    ("Feelite", "SumBandFold", "progress"): ("Feelite", "SumBandFoldSpec", "ProgressStatement"),
    ("Feelite", "SumBandFold", "fold_correct"): ("Feelite", "SumBandFoldSpec", "FoldStatement"),
    ("Feelite", "SumBandFold", "finish"): ("Feelite", "SumBandFoldSpec", "FinishStatement"),
    ("Feelite", "SumBandFold", "statement"): ("Feelite", "SumBandFoldSpec", "Statement"),
}
FOLD_AXIOMS = ACC_AXIOMS


GROUPS_FINAL = {
    ("Feelite", "SumGroups", "satisfiable"): ("Feelite", "SumGroupsSpec", "Satisfiable"),
    ("Feelite", "SumGroups", "padding"): ("Feelite", "SumGroupsSpec", "PaddingStatement"),
    ("Feelite", "SumGroups", "convert"): ("Feelite", "SumGroupsSpec", "ConvertStatement"),
    ("Feelite", "SumGroups", "order"): ("Feelite", "SumGroupsSpec", "OrderStatement"),
    ("Feelite", "SumGroups", "terms_correct"): ("Feelite", "SumGroupsSpec", "TermsStatement"),
    ("Feelite", "SumGroups", "pair_inputs"): ("Feelite", "SumGroupsSpec", "PairStatement"),
    ("Feelite", "SumGroups", "partition"): ("Feelite", "SumGroupsSpec", "PartitionStatement"),
    ("Feelite", "SumGroups", "trace"): ("Feelite", "SumGroupsSpec", "TraceStatement"),
    ("Feelite", "SumGroups", "origin"): ("Feelite", "SumGroupsSpec", "OriginStatement"),
    ("Feelite", "SumGroups", "run"): ("Feelite", "SumGroupsSpec", "RunStatement"),
    ("Feelite", "SumGroups", "outputs"): ("Feelite", "SumGroupsSpec", "OutputStatement"),
    ("Feelite", "SumGroups", "sum"): ("Feelite", "SumGroupsSpec", "SumStatement"),
    ("Feelite", "SumGroups", "separate"): ("Feelite", "SumGroupsSpec", "SeparateStatement"),
    ("Feelite", "SumGroups", "statement"): ("Feelite", "SumGroupsSpec", "Statement"),
}
GROUPS_AXIOMS = FOLD_AXIOMS | {
    ("feelite_decnum", "I64", "Insts", "CoreConvertFromU32", "from"),
    ("feelite_decnum", "core", "num", "I64", "abs_diff"),
    ("feelite_decnum", "core", "num", "U64", "trailing_zeros"),
}


SPAN_FINAL = {
    ("Feelite", "SumSpanRejection", "satisfiable"): ("Feelite", "SumGroupsSpec", "Satisfiable"),
    ("Feelite", "SumSpanRejection", "impossible"): ("Feelite", "SumSpanRejectionSpec", "Impossible"),
    ("Feelite", "SumSpanRejection", "gap"): ("Feelite", "SumSpanRejectionSpec", "GapStatement"),
    ("Feelite", "SumSpanRejection", "lower"): ("Feelite", "SumSpanRejectionSpec", "LowerStatement"),
    ("Feelite", "SumSpanRejection", "decision"): ("Feelite", "SumSpanRejectionSpec", "DecisionStatement"),
    ("Feelite", "SumSpanRejection", "pair"): ("Feelite", "SumSpanRejectionSpec", "PairStatement"),
    ("Feelite", "SumSpanRejection", "small"): ("Feelite", "SumSpanRejectionSpec", "SmallStatement"),
    ("Feelite", "SumSpanRejection", "lead"): ("Feelite", "SumSpanRejectionSpec", "LeadStatement"),
    ("Feelite", "SumSpanRejection", "dominance"): ("Feelite", "SumSpanRejectionSpec", "DominanceStatement"),
    ("Feelite", "SumSpanRejection", "wide_call"): ("Feelite", "SumSpanRejectionSpec", "WideStatement"),
    ("Feelite", "SumSpanRejection", "statement"): ("Feelite", "SumSpanRejectionSpec", "Statement"),
}
SPAN_AXIOMS = GROUPS_AXIOMS


ACROSS_FINAL = {
    ("Feelite", "SumAcrossBands", "satisfiable"): ("Feelite", "SumGroupsSpec", "Satisfiable"),
    ("Feelite", "SumAcrossBands", "capacity"): ("Feelite", "SumAcrossBandsSpec", "CapacityStatement"),
    ("Feelite", "SumAcrossBands", "inputs"): ("Feelite", "SumAcrossBandsSpec", "InputsStatement"),
    ("Feelite", "SumAcrossBands", "plan"): ("Feelite", "SumAcrossBandsSpec", "PlanStatement"),
    ("Feelite", "SumAcrossBands", "edge"): ("Feelite", "SumAcrossBandsSpec", "EdgeStatement"),
    ("Feelite", "SumAcrossBands", "progress"): ("Feelite", "SumAcrossBandsSpec", "ProgressStatement"),
    ("Feelite", "SumAcrossBands", "chain"): ("Feelite", "SumAcrossBandsSpec", "ChainStatement"),
    ("Feelite", "SumAcrossBands", "run"): ("Feelite", "SumAcrossBandsSpec", "RunStatement"),
    ("Feelite", "SumAcrossBands", "start"): ("Feelite", "SumAcrossBandsSpec", "StartStatement"),
    ("Feelite", "SumAcrossBands", "statement"): ("Feelite", "SumAcrossBandsSpec", "Statement"),
}
ACROSS_AXIOMS = GROUPS_AXIOMS


BAND_FINAL = {
    ("Feelite", "SeparatedSumBand", name): ("Feelite", "SeparatedSumBandSpec", statement)
    for name, statement in (
        ("pair_correct", "PairStatement"),
        ("dominant", "Dominance"),
        ("bands_correct", "BandStatement"),
    )
}


LOG_INTERVALS_FINAL = {
    ("Feelite", "LogSeriesBounds", name): ("Feelite", "LogSeriesBoundsSpec", statement)
    for name, statement in (
        ("grid_correct", "GridStatement"),
        ("log_series", "LogSeries"),
        ("exp_series", "ExpSeries"),
    )
}


EXP_LOG_KERNEL_FINAL = {
    ("Feelite", "ExpLogKernelDischargedPremises", "expKernelContractWithProvedWordDivision"): (
        "Feelite", "ExpLogKernelDischargedPremises", "ExpKernelContractWithProvedWordDivision"),
    ("Feelite", "ExpLogKernelDischargedPremises", "logKernelContractWithProvedWordDivision"): (
        "Feelite", "ExpLogKernelDischargedPremises", "LogKernelContractWithProvedWordDivision"),
    ("Feelite", "ExpLogKernelPremiseModel", "premises_iff"): ("Feelite", "ExpLogKernelPremiseModel", "PremisesIff"),
    ("Feelite", "ExpLogKernelPremiseModel", "satisfiable"): ("Feelite", "ExpLogKernelPremiseModel", "Satisfiable"),
}
EXP_LOG_DIGITS_FINAL = {
    ("Feelite", "ExpLogKernelDigitCount", "logKernelContractWithProvedDigits"): (
        "Feelite", "ExpLogKernelDigitCount", "LogKernelContractWithProvedDigits"),
}
EXP_LOG_KERNEL_AXIOMS = LEAN_AXIOMS | {
    ('feelite_decnum', 'core', 'num', 'U64', 'carrying_mul_add'),
    ('feelite_decnum', 'core', 'slice', 'Slice', 'first_mut'),
    ('feelite_decnum', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
    ('feelite_decnum', 'I64', 'Insts', 'CoreConvertFromU32', 'from'),
    ('feelite_decnum', 'core', 'cmp', 'Ordering', 'is_ge'),
    ('feelite_decnum', 'core', 'iter', 'traits', 'iterator', 'Iterator', 'cmp', 'default'),
    ('feelite_decnum', 'core', 'num', 'I64', 'abs_diff'),
    ('feelite_decnum', 'core', 'num', 'U64', 'borrowing_sub'),
    ('feelite_decnum', 'core', 'num', 'U64', 'carrying_add'),
    ('feelite_decnum', 'core', 'num', 'U64', 'trailing_zeros'),
    ("LimbDigitsCall", "core", "num", "U64", "bit_width"),
    ("feelite_decnum", "core", "num", "I128", "unsigned_abs"),
    ("feelite_decnum", "core", "cmp", "Ordering", "Insts", "CoreCmpPartialEqOrdering", "eq"),
}

EXP_LOG_CONTRACT_FINAL = {
    ("Feelite", "ExpLogAccuracyProof", "expKernelContract"): ("Feelite", "ExpLogAccuracySpec", "ExpKernelContract"),
    ("Feelite", "ExpLogAccuracyProof", "logKernelContract"): ("Feelite", "ExpLogAccuracySpec", "LogKernelContract"),
    ("Feelite", "ExpLogRepresentationIndependence", "expSame"): ("Feelite", "ExpLogAccuracySpec", "ExpSame"),
    ("Feelite", "ExpLogRepresentationIndependence", "logSame"): ("Feelite", "ExpLogAccuracySpec", "LogSame"),
}
EXP_LOG_IRRATIONAL_FINAL = {
    ("Feelite", "ExpLogRationalIrrationality", "irrational_exp_rat"): ("Feelite", "ExpLogRationalIrrationalityTypes", "Exp"),
    ("Feelite", "ExpLogRationalIrrationality", "irrational_log_rat"): ("Feelite", "ExpLogRationalIrrationalityTypes", "Log"),
}

ORDER_FINAL = {
    ("Feelite", "DecimalOrder", name): ("Feelite", "DecimalOrderSpec", statement)
    for name, statement in (
        ("ordering_result", "OrderingResult"),
        ("null_ordering", "NullOrdering"),
        ("scalar_equality", "ScalarEquality"),
        ("null_equality", "NullEquality"),
    )
}
ORDER_AXIOMS = LEAN_AXIOMS | {
    ("feelite", "Shared0A", "Insts", "CoreCmpOrd", "cmp"),
    ("feelite", "core", "num", "U64", "carrying_mul_add"),
    ("feelite", "core", "slice", "Slice", "first_mut"),
    ("feelite", "core", "iter", "traits", "iterator", "Iterator", "cmp", "default"),
    ("feelite", "core", "num", "I64", "abs_diff"),
    ("feelite", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "rposition"),
    ("feelite", "alloc", "rcs", "arc", "Arc", "Insts", "CoreOpsDerefDeref", "deref"),
    ("value", "Entry"),
    ("value", "ValueLayout"),
    ("core", "str", "Str", "len"),
    ("Str", "Insts", "CoreCmpPartialEqStr", "eq"),
    ("alloc", "rcs", "arc", "Arc", "Insts", "CoreOpsDerefDeref", "deref"),
    ("Bool", "Insts", "CoreCmpOrd", "cmp"),
    ("Str", "Insts", "CoreCmpOrd", "cmp"),
    ("Str", "Insts", "CoreCmpPartialOrdStr", "partial_cmp"),
    ("alloc", "rcs", "arc", "Arc", "Insts", "CoreCmpOrd", "cmp"),
    ("feelite", "outcome", "HostErrorPayload"),
    ("eval", "failure", "type_error"),
    ("eval", "account_data"),
}

OPERANDS_FINAL = {
    ("Feelite", "EqualityOperand", name): ("Feelite", "EqualityOperandSpec", statement)
    for name, statement in (
        ("satisfiable", "Satisfiable"),
        ("accepted", "Accepted"),
        ("rejected", "Rejected"),
        ("number_result", "NumberResult"),
        ("null_result", "NullResult"),
    )
}
OPERANDS_AXIOMS = LEAN_AXIOMS | {
    ("feelite", "outcome", "HostErrorPayload"),
    ("feelite", "Shared0A", "Insts", "CoreCmpOrd", "cmp"),
    ("feelite", "alloc", "rcs", "arc", "Arc", "Insts", "CoreOpsDerefDeref", "deref"),
    ("feelite", "core", "num", "I64", "abs_diff"),
    ("feelite", "core", "num", "U64", "carrying_mul_add"),
    ("feelite", "core", "slice", "Slice", "first_mut"),
    ("feelite", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "rposition"),
    ("feelite", "core", "iter", "traits", "iterator", "Iterator", "cmp", "default"),
    ("value", "Entry"),
    ("value", "ValueLayout"),
    ("eval", "failure", "type_error"),
    ("Str", "Insts", "CoreCmpPartialEqStr", "eq"),
    ("Bool", "Insts", "CoreCmpOrd", "cmp"),
    ("Str", "Insts", "CoreCmpOrd", "cmp"),
    ("Str", "Insts", "CoreCmpPartialOrdStr", "partial_cmp"),
    ("alloc", "rcs", "arc", "Arc", "Insts", "CoreCmpOrd", "cmp"),
    ("core", "mem", "Discriminant"),
    ("core", "mem", "discriminant"),
    ("core", "mem", "Discriminant", "Insts", "CoreCmpPartialEqDiscriminant", "eq"),
}

PARSE_FINAL = {
    ("Feelite", "ComparisonParse", name): ("Feelite", "ComparisonParseSpec", statement)
    for name, statement in (
        ("comparison_action", "ComparisonAction"),
        ("end_action", "EndAction"),
        ("leaf_result", "LeafResult"),
        ("comparison_node", "ComparisonNode"),
    )
}
PARSE_FINAL["Feelite", "ComparisonParse", "satisfiable"] = ("Feelite", "ComparisonParse", "DepthSatisfiable")
PARSE_FINAL["Feelite", "ComparisonParse", "fixtures_exist"] = ("Feelite", "ComparisonParseSpec", "FixturesExist")
PARSE_FINAL["Feelite", "ComparisonParse", "depth_error"] = ("Feelite", "ComparisonParse", "DepthFailure")
PARSE_FINAL["Feelite", "ComparisonParse", "host_comparison"] = ("Feelite", "ComparisonParseSpec", "HostComparison")
PARSE_AXIOMS = LEAN_AXIOMS | {
    ("host_callbacks", "ValidHostFunction"),
    ("host_shapes", "Shape"),
    ("BoxStr", "Insts", "CoreConvertFromShared0Str", "from"),
    ("Str", "Insts", "CoreCmpPartialEqStr", "eq"),
    ("alloc", "string", "String", "into_boxed_str"),
    ("syntax", "parser", "Parser", "unexpected_token"),
    ("syntax", "token", "CompileTokens", "read"),
    ("alloc", "borrow", "CowAStrString", "Insts", "CoreConvertFromSharedAStr", "from"),
    ("alloc", "string", "String", "Insts", "CoreConvertFromShared0Str", "from"),
}

BOUNDARY_FINAL = {
    ("Feelite", "BoundaryProof", f"{name}_holds"): ("Feelite", "BoundaryFinalStatementTypes", name)
    for name in (
        "arithmetic", "modulo", "round", "parity", "endpoint", "exponent", "scale",
        "power", "finish", "kind",
    )
}
for name in ("division", "operator"):
    BOUNDARY_FINAL["Feelite", "BoundaryProof", f"{name}_holds"] = (
        "Feelite", "BoundaryFinalStatementTypes", name
    )
BOUNDARY_FINAL["Feelite", "DecimalArithmetic", "public_arithmetic"] = (
    "Feelite", "DecimalArithmetic", "PublicArithmetic"
)
BOUNDARY_AXIOMS = LEAN_AXIOMS | {
    ('feelite', 'BoxStr', 'Insts', 'CoreConvertFromShared0Str', 'from'),
    ('feelite', 'I128', 'Insts', 'CoreConvertFromU32', 'from'),
    ('feelite', 'I32', 'Insts', 'CoreConvertFromU8', 'from'),
    ('feelite', 'I32', 'Insts', 'CoreConvertTryFromI64TryFromIntError', 'try_from'),
    ('feelite', 'I64', 'Insts', 'CoreConvertFromU32', 'from'),
    ('feelite', 'I64', 'Insts', 'CoreConvertTryFromI128TryFromIntError', 'try_from'),
    ('feelite', 'Shared0A', 'Insts', 'CoreCmpOrd', 'cmp'),
    ('feelite', 'U32', 'Insts', 'CoreConvertTryFromU64TryFromIntError', 'try_from'),
    ('feelite', 'U64', 'Insts', 'CoreConvertTryFromI128TryFromIntError', 'try_from'),
    ('feelite', 'alloc', 'borrow', 'CowAStrString', 'Insts', 'CoreConvertFromSharedAStr', 'from'),
    ('feelite', 'alloc', 'rcs', 'arc', 'Arc', 'Insts', 'CoreCloneClone', 'clone'),
    ('feelite', 'alloc', 'rcs', 'arc', 'Arc', 'Insts', 'CoreOpsDerefDeref', 'deref'),
    ('feelite', 'alloc', 'rcs', 'arc', 'Arc', 'get_mut'),
    ('feelite', 'alloc', 'rcs', 'arc', 'Arc', 'new'),
    ('feelite', 'alloc', 'string', 'String', 'Insts', 'CoreConvertFromShared0Str', 'from'),
    ('feelite', 'alloc', 'string', 'String', 'into_boxed_str'),
    ('feelite', 'core', 'bool', 'Bool', 'then_some'),
    ('feelite', 'core', 'iter', 'traits', 'iterator', 'Iterator', 'cmp', 'default'),
    ('feelite', 'core', 'num', 'I128', 'unsigned_abs'),
    ('feelite', 'core', 'num', 'I64', 'abs_diff'),
    ('feelite', 'core', 'num', 'I64', 'unsigned_abs'),
    ('feelite', 'core', 'num', 'U128', 'trailing_zeros'),
    ('feelite', 'core', 'num', 'U128', 'wrapping_pow'),
    ('feelite', 'core', 'num', 'U64', 'bit_width'),
    ('feelite', 'core', 'num', 'U64', 'borrowing_sub'),
    ('feelite', 'core', 'num', 'U64', 'carrying_add'),
    ('feelite', 'core', 'num', 'U64', 'carrying_mul_add'),
    ('feelite', 'core', 'num', 'U64', 'pow'),
    ('feelite', 'core', 'num', 'U64', 'trailing_zeros'),
    ('feelite', 'core', 'num', 'U64', 'wrapping_pow'),
    ('feelite', 'core', 'ops', 'range', 'RangeInclusive', 'contains'),
    ('feelite', 'core', 'option', 'Option', 'Insts', 'CoreOpsTry_traitFromResidualOptionNever', 'from_residual'),
    ('feelite', 'core', 'option', 'Option', 'Insts', 'CoreOpsTry_traitTry', 'branch'),
    ('feelite', 'core', 'option', 'Option', 'and_then'),
    ('feelite', 'core', 'option', 'Option', 'filter'),
    ('feelite', 'core', 'option', 'Option', 'ok_or_else'),
    ('feelite', 'core', 'result', 'Result', 'ok'),
    ('feelite', 'core', 'slice', 'Slice', 'first'),
    ('feelite', 'core', 'slice', 'Slice', 'first_mut'),
    ('feelite', 'core', 'slice', 'iter', 'Iter', 'Insts', 'CoreIterTraitsIteratorIteratorSharedAT', 'rposition'),
    ('feelite', 'feelite_decnum', 'rounded_power', 'fixed_integer_power_stage'),
    ('feelite', 'outcome', 'HostErrorPayload'),
}


def fail(message):
    raise SystemExit(f"Statement export check: {message}")


def show(name):
    return ".".join(map(str, name))


def main():
    compare_definition_values = False
    if sys.argv[1:2] == ["--power-prefix"]:
        label, final, allowed = "Power prefix", PREFIX_FINAL, LEAN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--bound-increment"]:
        label, final, allowed = "Bound increment", BOUND_INCREMENT_FINAL, LEAN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--product-factors"]:
        label, final, allowed = "Product factors", FACTOR_FINAL, FACTOR_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--restoring-root"]:
        label, final, allowed = "Square root", RESTORE_FINAL, RESTORE_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--root-storage"]:
        label, final, allowed = "Square root storage", STORE_FINAL, STORE_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--root-scale"]:
        label, final, allowed = "Square root scale", GRID_FINAL, GRID_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--signed-sum"]:
        label, final, allowed = "Signed sum", ACC_FINAL, ACC_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sum-alignment"]:
        label, final, allowed = "Sum alignment", ALIGN_FINAL, ALIGN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sum-merge"]:
        label, final, allowed = "Sum merge", ACROSS_FINAL, ACROSS_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sum-rejection"]:
        label, final, allowed = "Sum rejection", SPAN_FINAL, SPAN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sum-groups"]:
        label, final, allowed = "Sum groups", GROUPS_FINAL, GROUPS_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sum-fold"]:
        label, final, allowed = "Sum band", FOLD_FINAL, FOLD_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sample-variance"]:
        label, final, allowed = "Sample variance", MOMENT_FINAL, MOMENT_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--aggregate-quotient"]:
        label, final, allowed = "Aggregate quotient", MEAN_FINAL, MEAN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--aggregate-run"]:
        label, final, allowed = "Aggregate quotient run", MEAN_RUN_FINAL, MEAN_RUN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--scaled-radicand"]:
        label, final, allowed = "Square root radicand", PREP_FINAL, PREP_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--root-storage-decision"]:
        label, final, allowed = "Square root storage decision", LIFT_FINAL, LIFT_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--root-midpoint"]:
        label, final, allowed = "Square root midpoint", MID_FINAL, MID_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--aggregate-expansion"]:
        label, final, allowed = "Aggregate expansion", GROW_FINAL, STREAM_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--aggregate-downshift"]:
        label, final, allowed = "Aggregate downshift", DROP_FINAL, DROP_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--aggregate-digits"]:
        label, final, allowed = "Aggregate digits", STREAM_FINAL, STREAM_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--sum-bands"]:
        label, final, allowed = "Sum bands", BAND_FINAL, LEAN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--log-intervals"]:
        label, final, allowed = "Log intervals", LOG_INTERVALS_FINAL, LEAN_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--exp-log-kernels"]:
        label, final, allowed = "Exp and log kernels", EXP_LOG_KERNEL_FINAL, EXP_LOG_KERNEL_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--exp-log-digits"]:
        label, final, allowed = (
            "Exp and log kernels with the proved digit count", EXP_LOG_DIGITS_FINAL, EXP_LOG_KERNEL_AXIOMS)
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--exp-log-contracts"]:
        label, final, allowed = "Exp and log contracts", EXP_LOG_CONTRACT_FINAL, EXP_LOG_KERNEL_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--exp-log-irrationality"]:
        label, final, allowed = "Exp and log irrationality", EXP_LOG_IRRATIONAL_FINAL, LEAN_AXIOMS
        compare_definition_values = True
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--equality-operands"]:
        label, final, allowed = "Comparison operands", OPERANDS_FINAL, OPERANDS_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--comparison-parser"]:
        label, final, allowed = "Comparison parser", PARSE_FINAL, PARSE_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--evaluator-boundary"]:
        label, final, allowed = "Evaluator boundary", BOUNDARY_FINAL, BOUNDARY_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    elif sys.argv[1:2] == ["--numeric-order"]:
        label, final, allowed = "Comparison order", ORDER_FINAL, ORDER_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    else:
        label, final, allowed = "Exact arithmetic", FINAL, AXIOMS
        source, lean_commit, destination = sys.argv[1:]
    export, config = Path(source), Path(destination)
    names = {0: ()}
    constants = {}
    declarations = {}
    axioms = []
    with export.open() as lines:
        meta = json.loads(next(lines))["meta"]
        if meta["lean"]["githash"] != lean_commit:
            fail("export was not made by the pinned Lean")
        for line in lines:
            record = json.loads(line)
            if "in" in record:
                if "str" in record:
                    part, component, expected = record["str"], record["str"]["str"], str
                else:
                    part, component, expected = record["num"], record["num"]["i"], int
                if type(component) is not expected:
                    fail(f"name record {record['in']} has a component of the wrong kind")
                names[record["in"]] = names[part["pre"]] + (component,)
            elif "ie" in record:
                if "const" in record:
                    constants[record["ie"]] = record["const"]
            elif "il" not in record:
                (kind, body), = record.items()
                if kind == "inductive":
                    continue
                name = names[body["name"]]
                if name in declarations:
                    fail(f"{show(name)} is exported twice")
                declarations[name] = (kind, body)
                if kind == "axiom":
                    axioms.append(name)
    for theorem, statement in final.items():
        kind, body = declarations.get(theorem, (None, None))
        if kind != "thm" or body["levelParams"]:
            fail(f"{show(theorem)} is not an exported theorem without universe parameters")
        statement_kind, statement_body = declarations.get(statement, (None, None))
        if statement_kind != "def":
            fail(f"{show(statement)} is not an exported definition")
        if compare_definition_values:
            matches = body["type"] == statement_body["value"]
        else:
            stated = constants.get(body["type"])
            matches = stated is not None and names[stated["name"]] == statement and not stated["us"]
        if not matches:
            fail(f"{show(theorem)} does not state {show(statement)}")
    if set(axioms) != allowed or len(axioms) != len(allowed):
        fail(f"exported axioms {sorted(map(show, axioms))} differ from {sorted(map(show, allowed))}")
    config.write_text(json.dumps({
        "export_file_path": str(export),
        "use_stdin": False,
        "permitted_axioms": sorted(map(show, allowed)),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True,
    }, indent=2) + "\n")
    print(f"{label} checked {len(final)} fixed theorem types and {len(axioms)} expected axioms")


if __name__ == "__main__":
    main()
