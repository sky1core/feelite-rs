# SPDX-License-Identifier: Apache-2.0
import re

from aeneas_declarations import copied, declarations, rewritten, statement


def aggregate_calls(caller):
    entries = declarations(caller)
    keys = (
        "value.Kinds",
        "eval.BuiltinArguments",
        "eval.builtin_binding.IntegerSlots",
        "eval.builtin_binding.IntegerSlots.bind.closure",
        "eval.numeric.integer_argument",
        "eval.builtin_binding.IntegerSlots.bind.closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call",
        "eval.builtin_binding.IntegerSlots.bind.closure_1",
        "eval.builtin_binding.IntegerSlots.bind.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ValueResultOptionI64EvaluationFailure.call_once",
        "eval.builtin_binding.IntegerSlots.bind.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ValueResultOptionI64EvaluationFailure",
        "core.option.OptionResult.transpose",
        "eval.builtin_binding.validate_call",
        "value.ValueKind",
        "value.Value.kind",
        "value.Kinds.of",
        "value.Kinds.union",
        "value.Kinds.EMPTY",
        "core.alloc.AllocatorClone",
        "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone",
        "alloc.alloc.Global.Insts.CoreAllocAllocatorClone",
        "core.iter.adapters.filter_map.FilterMap",
        "core.iter.traits.iterator.Iterator.filter_map.default",
        "core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next",
        "core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator",
        "core.num.niche_types.NonZeroU64Inner",
        "core.num.nonzero.NonZero",
        "core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN",
        "core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add",
        "feelite_decnum.wide.Wide",
        "feelite_decnum.fixed_division.mean_quotient.calculate",
        "feelite_decnum.DecimalScale.get",
        "feelite_decnum.wide.mean.store_sum",
        "eval.builtin_aggregate.BoundAggregate",
        "core.slice.Slice.split_first",
        "value.Kinds.fits",
        "value.Collection.layout",
        "value.Collection.as_slice",
        "value.Kinds.nullable",
        "eval.failure.arity_error",
        "eval.failure.type_error",
        "eval.builtin_collection.failure",
        "eval.builtin_binding.kinds_mismatch",
        "eval.builtin_binding.ItemDomain",
        "eval.builtin_binding.ItemDomain.takes.closure",
        "eval.builtin_binding.ItemDomain.takes.closure.Insts.CoreOpsFunctionFnTupleValueKindBool.call",
        "eval.builtin_binding.ItemDomain.takes",
        "eval.builtin_binding.list_required",
        "eval.builtin_binding.call_items",
        "value.Value.as_list",
        *(key for key in entries if key.startswith("eval.builtin_binding.unwrapped_kinds")),
        "eval.builtin_binding.unwrap_refused",
        "eval.builtin_binding.refused_items",
        "eval.builtin_aggregate.inputs.closure_1",
        "eval.builtin_aggregate.inputs.closure_1.Insts.CoreOpsFunctionFnTupleEvaluationFailure.call",
        "eval.builtin_aggregate.inputs.closure",
        "eval.builtin_aggregate.inputs.closure.Insts.CoreOpsFunctionFnTupleValueKindBool.call",
        "eval.builtin_aggregate.inputs",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0ValueOptionShared0Number.call_once",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0ValueOptionShared0Number",
        "Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number.call_mut",
        "Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number",
        "alloc.rcs.arc.Arc.new",
        "value.LayoutUse.scalar",
        "value.ValueLayout.scalar",
        "value.ValueLayout.empty",
        "value.Collection.with_layout",
        "value.Value.Number.constructor",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue",
        "syntax.names.NumericAggregate.Insts.CoreCmpPartialEqNumericAggregate.eq",
        "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend",
        "eval.builtin_aggregate.number_references",
        "Tuple.Insts.CoreCloneClone.clone",
        "core.iter.adapters.filter_map.FilterMap.Insts.CoreCloneClone.clone",
        "core.iter.adapters.filter_map.FilterMap.Insts.CoreCloneClone",
        "core.slice.iter.Iter.Insts.CoreCloneClone.clone",
        "core.slice.iter.Iter.Insts.CoreCloneClone",
        *(key for key in entries if key.startswith((
            "core.iter.adapters.chain.Chain", "core.iter.traits.iterator.Iterator.chain.default",
            "core.iter.sources.once.", "feelite_decnum.fixed_exact.product.",
            "U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace",
            "U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace"
        ))),
        "feelite_decnum.fixed_exact.normalized.ExactDecimal.from_fixed",
        *(key for key in entries if key.startswith("eval.builtin_aggregate.product.closure")),
        "eval.builtin_aggregate.product",
        "eval.builtin_aggregate.variance.Plan",
        "eval.builtin_aggregate.variance.VarianceNumerator",
        "eval.builtin_aggregate.variance.Plan.prepare",
        "eval.builtin_aggregate.variance.Plan.calculate",
        "eval.builtin_aggregate.variance.VarianceNumerator.coefficient_words",
        "eval.builtin_aggregate.variance.VarianceNumerator.exponent",
        "feelite_decnum.fixed_sqrt.FixedSqrtError",
        "feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio",
        *(key for key in entries if key.startswith("eval.builtin_aggregate.stddev.closure")),
        "eval.builtin_aggregate.stddev",
        "eval.builtin_aggregate.aggregate_sort.sort",
        "eval.builtin_aggregate.median_pair",
        "core.iter.traits.iterator.Iterator.map.default",
        "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next",
        "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator",
        "core.iter.traits.iterator.Iterator.max.default",
        "core.iter.traits.iterator.Iterator.count.default",
        "core.iter.traits.iterator.Iterator.filter.default",
        *(key for key in entries if key.startswith("core.iter.adapters.filter.Filter")),
        "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator",
        "core.iter.sources.from_fn.FromFn",
        "core.iter.sources.from_fn.from_fn",
        "core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator.next",
        "core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator",
        "core.option.Option.map_or",
        "core.option.Option.or",
        "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
        "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize.call_once",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize",
        "value.DepthLimit",
        "value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq",
        "value.ValueLayout.push_sized",
        "value.LayoutUse.append",
        "value.ValueLayout.child_size",
        "limits.MAX_VALUE_DEPTH",
        "value.ValueLayout.check_depth",
        "value.ValueLayout.push",
        *(key for key in entries if key.startswith("eval.builtin_aggregate.numeric_runs.closure")),
        "eval.builtin_aggregate.numeric_runs",
        "eval.collection_depth_limit",
        "core.mem.size_of",
        "core.option.Option.ok_or_else",
        *(key for key in entries if key == "eval.state.memory_diagnostic" or key.startswith((
            "eval.state.Evaluation.spend_memory", "eval.state.Evaluation.list"
        ))),
        *(key for key in entries if key.startswith("eval.builtin_aggregate.mode.closure")),
        "eval.builtin_aggregate.mode",
        "eval.builtin_aggregate.Extremum.improves",
        "eval.builtin_aggregate.number_extremum_next",
        "eval.builtin_aggregate.number_extremum",
        *(key for key in entries if key.startswith("eval.builtin_aggregate.string_extremum.closure")),
        "eval.builtin_aggregate.string_extremum_next",
        "eval.builtin_aggregate.string_extremum",
        "eval.builtin_aggregate.prepare_terms",
        "eval.builtin_aggregate.SumPurpose",
        "eval.builtin_aggregate.expanded_sum",
        "core.array.iter.IntoIter.Insts.CoreCloneClone.clone",
        "core.array.iter.IntoIter.Insts.CoreCloneClone",
        "core.iter.adapters.map.Map.Insts.CoreCloneClone.clone",
        "core.iter.adapters.map.Map.Insts.CoreCloneClone",
        "Shared0T.Insts.CoreCloneClone",
        *(key for key in entries if key.startswith((
            "Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal",
            "feelite_decnum.fixed_exact.sum.", "I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient",
            "I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient",
            "eval.builtin_aggregate.aggregate_sum", "eval.builtin_aggregate.evaluate.closure"
        ))),
        "eval.builtin_aggregate.evaluate",
        "eval.builtin_binding.IntegerSlots.bind",
        "eval.eval_builtin_values",
    )

    def link(key):
        original = key
        code = re.sub(r"^impl_def\s+", "def ", statement(entries[key]))
        head, tail = code.split(key, 1)

        def prefix(ns, names):
            nonlocal tail
            tail = re.sub(r"(?<![.\w])(?:" + names + r")\b", lambda m: ns + "." + m[0], tail)

        if key == "value.Value.as_list":
            tail = re.sub(r"(?<![.\w])value(?![.\w])", "item", tail)
        if key.startswith("eval.state.Evaluation.list_loop"):
            prefix("BinaryExtract", r"value\.Value\.layout")
            tail = re.sub(r"(?<![.\w])value(?![.\w])", "item", tail)
        if key == "eval.state.Evaluation.list_from":
            prefix("feelite", r"core\.num\.Usize\.saturating_mul")
        if key.startswith("Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize"):
            prefix("BinaryExtract", r"core\.str\.Str\.len")
        if key.startswith("eval.builtin_aggregate.mode.closure."):
            tail = tail.replace("(c :", "(_c :")
        prefix("OperandCall", r"value\.(?:Value(?!\.kind|\.as_list|\.Number\.constructor|\.layout)|"
                             r"Collection(?!\.(?:as_slice|layout|with_layout))|"
                             r"FunctionValue|CollectionBacking|LayoutUse(?!\.(?:scalar|append))|"
                             r"ValueLayout(?!\.(?:empty|scalar|push_sized|child_size|with_child_size|check_depth|push_checked|push)))")
        if key == "feelite_decnum.fixed_exact.normalized.ExactDecimal.from_fixed":
            return copied(caller, key, "def aggregate_from_fixed" + tail.replace(
                "feelite_decnum.fixed_exact.normalized.", "feelite.feelite_decnum.fixed_exact.normalized."))
        if key in ("value.Collection.as_slice", "value.Collection.layout"):
            prefix("BinaryExtract", r"alloc\.rcs\.arc\.Arc")
        if key.startswith(("eval.builtin_aggregate.evaluate.closure.",
                           "eval.builtin_aggregate.stddev.closure.",
                           "eval.builtin_aggregate.product.closure_1.")) and key.endswith(".call_once"):
            if tail.count("(tupled_args :") != 1:
                raise ValueError("Unexpected range error closure")
            tail = tail.replace("(tupled_args :", "(_tupled_args :")
        if key.startswith("eval.builtin_aggregate.product.closure.") and key.endswith(
                (".clone", ".call_mut", ".call_once")):
            if tail.count("(c :") != 1:
                raise ValueError("Unexpected product projection closure")
            tail = tail.replace("(c :", "(_c :")
        if key.startswith("eval.builtin_aggregate.string_extremum"):
            if key.endswith((".call_mut", ".call_once")):
                if tail.count("(c :") != 1:
                    raise ValueError("Unexpected string extrema projection")
                tail = tail.replace("(c :", "(_c :")
            prefix("BinaryExtract", r"alloc\.rcs\.arc\.Arc\.Insts\.CoreOpsDerefDeref\.deref|comparison\.compare_strings")
            prefix("OperandCall", r"alloc\.rcs\.arc\.Arc")
        if key == "eval.builtin_aggregate.Extremum.improves":
            prefix("feelite_decnum", r"core\.cmp\.Ordering\.Insts\.CoreCmpPartialEqOrdering\.eq")
        if key in ("eval.builtin_aggregate.BoundAggregate", "alloc.rcs.arc.Arc.new",
                   "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone"):
            prefix("OperandCall", r"alloc\.rcs\.arc\.Arc")
        if key == "eval.numeric.integer_argument":
            prefix("feelite", r"number\.Number\.exact_operand|feelite_decnum\.fixed_index")
        unused = {"eval.builtin_binding.validate_call": ("span", "operation", "args"),
                  "eval.builtin_binding.IntegerSlots.bind": ("args",)}
        for arg in unused.get(key, ()):
            tail = tail.replace(f"({arg} :", f"(_{arg} :")
        if key == "value.ValueKind":
            head = "@[discriminant isize]\n" + head
        if key == "alloc.alloc.Global.Insts.CoreAllocAllocatorClone":
            key = "Global.Insts.CoreAllocAllocatorClone"
        if key == "eval.builtin_aggregate.evaluate":
            allocator = "alloc.alloc.Global.Insts.CoreAllocAllocatorClone"
            if tail.count(allocator) != 1:
                raise ValueError("Unexpected extremum string clone")
            tail = tail.replace(allocator, "Global.Insts.CoreAllocAllocatorClone")
        prefix("OutcomeCall", r"syntax\.names(?!\.NumericAggregate\.Insts)|alloc\.rcs\.arc\.Arc(?!\.Insts\.CoreCloneClone|\.new)")
        prefix("BinaryExtract", r"Array\.Insts\.CoreIterTraitsCollectIntoIteratorTIntoIter|"
                                 r"core\.array\.iter\.IntoIter(?!\.Insts\.CoreCloneClone)")
        prefix("PowerBudgetExtract", r"eval\.state\.Evaluation(?!\.(?:list|spend_memory))|eval\.account_data")
        prefix("LinearExtract", r"number\.Number\.Insts\.CoreCloneClone\.clone")
        prefix("RootCall", r"eval\.numeric\.store(?!_exact)")
        prefix("_root_.feelite_decnum", r"core\.num\.nonzero\.NonZero\.get|"
                                        r"core\.num\.niche_types\.NonZeroU128Inner|"
                                        r"U64\.Insts\.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner")
        prefix("feelite", r"feelite_decnum\.(?:Uint256|decimal_factors|decimal_limb|payload|"
                           r"fixed_division\.(?:CompactDivisionError|CompactDivisionKind|wide\.divide_fixed))|"
                           r"U(?:64|128)\.Insts\.Feelite_decnumFixed_exactNormalized\w+(?:\.read)?|"
                           r"I128\.Insts\.CoreConvertFromU(?:32|64)\.from|core\.num\.I128\.unsigned_abs")
        prefix("BinaryExtract", r"eval\.failure\.EvaluationFailure(?=\.Insts)|eval\.content_units")
        prefix("feelite", r"diagnostic\.(?:Span|Diagnostic)|eval\.failure\.(?:EvaluationFailure|semantic_stop)|"
                          r"outcome\.RuntimeFailure|feelite_decnum\.(?:DecimalScale(?!\.get)|fixed_exact\.normalized|"
                          r"fixed_compare\.exact_decimal_order)|number\.WideSlots|"
                          r"number\.Number(?!\.Insts)|eval\.numeric\.(?:store_exact|range_overflow|NUMERIC_CAUSE)|"
                          r"alloc\.string\.String\.Insts\.CoreConvertFromShared0Str")
        if key == "eval.builtin_aggregate.aggregate_sort.sort":
            if head != "axiom " or tail.split() != ": Slice feelite.number.Number → Result (Slice feelite.number.Number)".split():
                raise ValueError("Different median and mode sort call")
            return "def " + key + tail + " :=\n  feelite." + key + "_numbers"
        tail = tail.replace("feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal.from_fixed",
                            "aggregate_from_fixed")
        code = head + key + tail
        code = code.replace("core.iter.sources.from_fn.from_fn", "core.iter.sources.from_fn.make")
        if key.startswith("eval.builtin_aggregate.mode.closure_1.") and key.endswith(".call_mut"):
            old = "ok (count = c, c)"
            if code.count(old) != 1:
                raise ValueError("Unexpected mode filter comparison")
            return rewritten(entries[original], statement(entries[original]),
                             code.replace(old, "ok (decide (count = (show Usize from c)), c)"))
        return copied(caller, original, code.replace("numeric_runs.closure.closure", "numeric_runs.closure.matches_value"))

    return "\n\n".join(link(k) for k in keys) + "\n"


def content_calls(caller, replace):
    entries = declarations(caller)
    keys = ("core.iter.traits.iterator.Iterator.fold.default", "value.Kinds.EMPTY", "value.ValueLayout.scalar",
            "value.LayoutUse.scalar", "value.LayoutUse.ATOM_BYTES", "value.Collection.layout",
            "number.LOGICAL_NUMBER_BYTES", "value.Value.layout", "eval.contents", "eval.content_units")
    pieces = []
    for name in entries:
        if name not in keys and not name.startswith("eval.contents.closure"):
            continue
        code = statement(entries[name])
        head, tail = code.split(name, 1)
        tail = re.sub(r"(?<!\.)\bvalue\.(?:Kinds(?!\.EMPTY)|ValueLayout(?!\.scalar)|LayoutUse(?!\.(?:scalar|ATOM_BYTES))|"
                      r"Collection(?!\.layout)|Value(?!\.layout))\b", lambda m: "OperandCall." + m[0], tail)
        if name == "value.Value.layout":
            tail = replace(tail, "number.Number.public_domain", "feelite.number.Number.public_domain")
            tail = replace(tail, "core.result.Result.err", "PublicationExtract.core.result.Result.err")
        if name.endswith(".call_mut"):
            tail = replace(tail, "value.Value.layout", "BinaryExtract.value.Value.layout")
        key = name
        if name == "core.iter.traits.iterator.Iterator.fold.default":
            name = name.removesuffix(".default")
        if name == "eval.contents":
            iterator = "coreitertraitscollectIntoIteratorT1SharedAValueClause0_IntoIterInst.iteratorInst"
            pieces.append(head + name + replace(tail, iterator + ".fold",
                                                "core.iter.traits.iterator.Iterator.fold " + iterator))
        else:
            pieces.append(copied(caller, key, head + name + tail))
    return "\n\n".join(pieces) + "\n"
