#!/usr/bin/env bash
set -euo pipefail

fail() { printf "%s\n" "$*" >&2; exit 1; }

[[ $# == 3 || ( $# == 4 && "$4" == --update ) ]] ||
    fail "usage: $0 PRODUCT_CHECKOUT OUTPUT_DIR RESULT_STORE [--update]"
update="${4:-}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)" || fail 'Cannot resolve the script directory'
. "$here/../tool-versions.env"
checkout="$(cd "$1" && pwd)" || fail 'Cannot find the product checkout'
mkdir -p "$2" || fail 'Cannot create the output directory'
out="$(cd "$2" && pwd)" || fail 'Cannot resolve the output directory'
mkdir -p "$3" || fail 'Cannot create the result store directory'
store="$(cd "$3" && pwd)" || fail 'Cannot resolve the result store directory'
: "${CHARON_BIN:?set pinned charon}" "${AENEAS_BIN:?set pinned aeneas}" "${RUSTC_BIN:?set pinned rustc, not a rustup shim}"
absolute() {
    local dir
    dir="$(cd "$(dirname "$1")" && pwd)" || return 1
    printf '%s/%s\n' "$dir" "$(basename "$1")"
}
charon="$(absolute "$CHARON_BIN")" || fail 'Cannot resolve CHARON_BIN'
aeneas="$(absolute "$AENEAS_BIN")" || fail 'Cannot resolve AENEAS_BIN'
rustc="$(absolute "$RUSTC_BIN")" || fail 'Cannot resolve RUSTC_BIN'
rustbin="$(dirname "$rustc")"
[[ -x "$charon" && -x "$(dirname "$charon")/charon-driver" && -x "$aeneas" && -x "$rustc" && -x "$rustbin/cargo" ]] ||
    fail 'Expected executable Charon, charon-driver, Aeneas, rustc and sibling cargo'
charon_version="$("$charon" version)" || fail 'Cannot read Charon version'
[[ "$charon_version" == "$CHARON_VERSION ($CHARON_COMMIT)" ]] ||
    fail "Unexpected Charon version: $charon_version"
aeneas_version="$("$aeneas" -version)" || fail 'Cannot read Aeneas version'
case "$aeneas_version" in
    "aeneas $AENEAS_SHORT_COMMIT"|"aeneas nightly-"[0-9][0-9][0-9][0-9].[0-9][0-9].[0-9][0-9]-"$AENEAS_SHORT_COMMIT") ;;
    *) fail "Expected Aeneas commit $AENEAS_COMMIT, got: $aeneas_version" ;;
esac
printf '%s\n' "$charon_version" "$aeneas_version"
"$rustc" -vV | grep -Fx "commit-hash: $RUST_NIGHTLY_COMMIT" ||
    fail 'Rust compiler commit does not match'
sha() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
python3 "$here/model-sources.py" rows >"$out/product-sources.sha256" || fail 'Cannot list the product sources of the manifest'
(cd "$checkout" && sha -c "$out/product-sources.sha256" >"$out/source-check.log") ||
    fail "Source checksum mismatch; see $out/source-check.log"

export PATH="$rustbin:$PATH" CHARON_TOOLCHAIN_IS_IN_PATH=1
unset RUSTUP_TOOLCHAIN
sysroot="$("$rustc" --print sysroot)" || fail 'Cannot locate the pinned Rust sysroot'
rustlib="$sysroot/lib"
export LD_LIBRARY_PATH="$rustlib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export DYLD_FALLBACK_LIBRARY_PATH="$rustlib${DYLD_FALLBACK_LIBRARY_PATH:+:$DYLD_FALLBACK_LIBRARY_PATH}"
work="$(mktemp -d)" || fail 'Cannot create temporary directory'
trap 'rm -rf -- "$work"' EXIT
cd "$checkout" || fail 'Cannot enter product checkout'
same() {
    local relative="${2#"$here/"}" registered="$work/generated/$name" destination
    grep -Fx -- "$relative" "$here/extracted-paths.txt" >/dev/null || fail "Unregistered extracted path: $relative"
    destination="$here/extracted/$relative"
    mkdir -p "$registered/$(dirname "$relative")" "$models/$(dirname "$relative")" || return 1
    ln -s "$1" "$registered/$relative" && ln -s "$1" "$models/$relative" || return 1
    printf '%s\n' "$destination" >>"$work/$name.compared" || return 1
    if [[ -f "$destination" ]] && cmp "$1" "$destination"; then return 0; fi
    [[ -n "$update" ]] || return 1
    mkdir -p "$(dirname "$destination")" && cp "$1" "$destination.updating" &&
        mv "$destination.updating" "$destination" && printf 'Updated %s\n' "$destination"
}
rust_identity="$("$rustc" -vV)" || fail 'Cannot read the Rust compiler identity'
stored() { python3 -B "$here/stored-run.py" "$store" "$@"; }
extraction_inputs="$(python3 "$here/model-sources.py" inputs)" || fail 'Cannot list the files that the extraction reads'
sources=()
while IFS= read -r item; do sources+=(--input "$item"); done <<<"$extraction_inputs"
translate() {
    local expected="$1" log="$2" destination="$3" model="$4" status=0
    shift 4
    : >"$work/$name.translating" || return 125
    stored --input "$aeneas" --input "$model" --status "$expected" \
        --capture "$destination" --log "$log" -- "$aeneas" "$@" -dest "$destination" "$model" || status=$?
    find "$destination" -name '*.lean' -newer "$work/$name.translating" >>"$work/$name.aeneas" || return 125
    return "$status"
}
separate_division_diagnostic() {
    grep -F "Could not translate the body of function 'feelite_decnum::div_word::div_word::" "$1" >/dev/null &&
        grep -F "Can't end abstraction" "$1" >/dev/null &&
        grep -F 'Unimplemented' "$1" >/dev/null &&
        grep -F 'because of 2 errors, including 2 unique errors' "$1" >/dev/null
}
needs() {
    case "$1" in
        PowerStageProbe) echo PowerEndpointProbe PowerDigitsProbe PowerReciprocalProbe PowerAssignProbe NormalizeExtract DivisionProbe PowerCallees MeanCalculate PowerSubtractProbe PowerDriverCallees BlockWriterProbe BoundIncrementProbe PowerMultiplyProbe WordDivisionDigitExtract SeparateDivisionProbe ;;
        PowerDriverCallees) echo PowerPrecisionProbe NumberDomainProbe ;;
        OperationBudgetProbe) echo DecimalScaleProbe NumberDomainProbe FailureConversions ;;
        OperandProbe) echo operate_binary RootCallerProbe NumberDomainProbe ;;
        QuantizeProbe) echo SeparateDivisionProbe ;;
        IntegerValueProbe) echo OperandProbe NumberDomainProbe ;;
        StringProbe) echo NumberDomainProbe ;;
        JsonProbe) echo NumberDomainProbe StringProbe ;;
        BinaryProbe) echo OperationBudgetProbe OperandProbe NumberDomainProbe PowerDriverCallees NumberProbe NumericOrder ;;
        EqualityProbe) echo OperandProbe BinaryProbe NumberDomainProbe ;;
        OutcomeProbe) echo OperandProbe PrepareInputProbe NumberDomainProbe ;;
        OutcomeExecution) echo OutcomeProbe FailureConversions OperationBudgetProbe PrepareInputProbe ;;
        ProgramProbe) echo OutcomeExecution LinearProbe DecimalScaleProbe OperationBudgetProbe NumberDomainProbe OperandProbe OutcomeProbe FailureConversions ;;
        CompiledProbe) echo ProgramProbe PrepareInputProbe NumberDomainProbe OptionsProbe DeclaredProbe LexerProbe AtomProbe ScanProbe LiteralProbe LinearProbe ;;
        ScalarProbe) echo OperandProbe NumberDomainProbe OutcomeProbe ;;
        ScalarBinding) echo OperandProbe NumberDomainProbe ScalarProbe ;;
        ScalarCaller) echo NumberDomainProbe BinaryProbe HostProbe OperandProbe OutcomeProbe ScalarProbe TranscendentalCallerProbe RootCallerProbe ;;
        CountCaller) echo ScalarCaller OperandProbe IntegerValueProbe ScalarBinding CountBinding CountList BinaryProbe ;;
        LinearScalar) echo LinearArithmetic LinearOrdering LinearExact ScalarCaller NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe PrepareInputProbe PublicationProbe FailureConversions ;;
        LinearOrdering) echo NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe LinearExact PrepareInputProbe PublicationProbe FailureConversions ;;
        LinearProbe|LinearExact|LinearArithmetic|LinearDecimal) echo NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe PrepareInputProbe PublicationProbe FailureConversions ;;
        LinearIndex) echo NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe LinearOrdering CollectionIndexCallees PrepareInputProbe PublicationProbe FailureConversions ;;
        LinearInterval) echo NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe LinearExact LinearOrdering CollectionIndexCallees PrepareInputProbe PublicationProbe FailureConversions ;;
        AggregateCaller) echo NumberDomainProbe OperationBudgetProbe PrepareInputProbe BinaryProbe OutcomeProbe ScalarCaller RootCallerProbe BandSplitProbe ContentProbe LinearProbe VariancePrepareProbe DivisionProbe SampleRatio StoreSum MeanCalculate ProductCallees PowerDriverCallees ;;
        ContentProbe) echo NumberDomainProbe PrepareInputProbe PublicationProbe BinaryProbe ;;
        LiteralProbe) echo NumberDomainProbe ;;
        AtomProbe) echo NumberDomainProbe OutcomeProbe PrepareInputProbe LiteralProbe CursorProbe ReadProbe DeclaredProbe OptionsProbe ;;
        WidthProbe) echo NumberDomainProbe LiteralProbe ;;
        LexerProbe) echo NumberDomainProbe PrepareInputProbe TextPredicateProbe OutcomeProbe LiteralProbe CursorProbe ReadProbe FindProbe ValidNameProbe ScanProbe TriviaProbe PlainProbe ReferenceProbe HeadProbe TailProbe ActionProbe FlowProbe DeclaredProbe AtomProbe WidthProbe ExponentProbe BinaryProbe ;;
        TranscendentalCallerProbe) echo RootCallerProbe NumberDomainProbe SampleRatio DivisionProbe ;;
        VariancePrepareProbe) echo RootCallerProbe NumberDomainProbe DivisionProbe SampleRatio ;;
        LinearCount) echo LinearOrdering LinearExact ScalarCaller CountCaller ContentProbe NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe PrepareInputProbe PublicationProbe FailureConversions ;;
        LinearAggregate) echo LinearOrdering LinearExact ScalarCaller AggregateCaller DivisionProbe ProductCallees RootCallerProbe ContentProbe NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe PrepareInputProbe PublicationProbe FailureConversions ;;
        LinearString|LinearStringNamed) echo NumberDomainProbe OperationBudgetProbe OperandProbe BinaryProbe OutcomeProbe HostProbe PrepareInputProbe PublicationProbe FailureConversions StringProbe ;;
        BlockWriterProbe) echo PowerWriterProbe ;;
        PowerDigitsProbe) echo BlockWriterProbe ;;
        PowerWriterProbe) echo WordDivisionDigitExtract ;;
        SeparateDivisionProbe) echo WordDivisionDigitExtract ;;
        PowerCallees) echo MeanCalculate ;;
        PowerSubtractProbe) echo PowerCallees ;;
        SignedAddProbe) echo DivisionProbe MeanCalculate ;;
        OrderedProbe) echo DivisionProbe ;;
        MeanCalculate) echo DivisionProbe ;;
        ProductCallees) echo DivisionProbe ;;
        SampleRatio) echo DivisionProbe MeanCalculate MeanDivisorProbe ;;
        RootCallerProbe) echo NumberDomainProbe MeanCalculate SampleRatio DivisionProbe ;;
        MedianComparatorProbe) echo NumberDomainProbe ;;
        LimbDigitsProbe) echo DivisionProbe ;;
        BandSplitProbe) echo DivisionProbe MeanCalculate FoldBandProbe ;;
        FoldBandProbe) echo DivisionProbe ;;
        PrepareInputProbe|IterationProbe) echo DecnumIntegerProbe ;;
        PublicationProbe) echo RootCallerProbe ;;
        CollectionIndexCallees) echo PrepareInputProbe ;;
        StoreSum) echo DivisionProbe MeanCalculate ;;
    esac
}
show_dependencies() {
    local name="$1" seen="$2" need
    for need in $(needs "$name"); do
        until [[ -e "$work/$need.status" ]]; do
            kill -0 "$(started "$need")" 2>/dev/null || [[ -e "$work/$need.status" ]] ||
                fail "$need, which $name reads, ended without a result"
            sleep 0.2
        done
        [[ "$(<"$work/$need.status")" == 0 ]] || fail "$need, which $name reads, failed"
        ln -s "$out/$need" "$seen/$need" || fail "Cannot show $need to $name"
        if [[ -d "$work/generated/$need" ]]; then
            cp -RP "$work/generated/$need/." "$models" || fail "Cannot show regenerated models of $need to $name"
        fi
    done
}
probe() (
    name="$1" expected="$2" package="$3"
    shift 3
    dir="$out/$name"
    mkdir -p "$dir" || fail "Cannot create probe directory: $dir"
    trap 'printf "%s\n" "$?" >"$work/$name.ending" && mv "$work/$name.ending" "$work/$name.status"' EXIT
    seen="$work/seen-$name"
    models="$work/models-$name"
    mkdir "$models" || fail "Cannot isolate regenerated models for $name"
    export FEELITE_REGENERATION_MODELS="$models"
    mkdir "$seen" && ln -s "$dir" "$seen/$name" || fail "Cannot create the directory of visible outputs: $seen"
    if [[ "$name" == RootCallerProbe || "$name" == AggregateCaller || "$name" == HostProbe || "$name" == LinearIndex ]]; then
        local mir_function=median_pair
        if [[ "$name" == AggregateCaller ]]; then mir_function='builtin_aggregate::product|builtin_aggregate::aggregate_sum'; fi
        if [[ "$name" == HostProbe ]]; then mir_function=eval_host; fi
        if [[ "$name" == LinearIndex ]]; then mir_function=finish_filter_index; fi
        set -- "$@" --rustc-arg="-Zdump-mir=$mir_function" --rustc-arg="-Zdump-mir-dir=$dir/mir" \
            --rustc-arg=-Zidentify-regions=yes --rustc-arg=-Zverbose-internals=yes
    fi
    flags=(-backend lean -print-error-diagnostics -filter-trait-methods -sequential)
    if [[ "$name" == IntegerValueProbe ]]; then
        flags+=(-namespace IntegerValueExtract)
    elif [[ "$name" == StringProbe ]]; then
        flags+=(-namespace RenderExtract)
    elif [[ "$name" == JsonProbe ]]; then
        flags+=(-namespace JsonExtract -loops-to-rec)
    elif [[ "$name" == OperationBudgetProbe ]]; then
        flags+=(-namespace PowerBudgetExtract)
    elif [[ "$name" == PublicationProbe ]]; then
        flags+=(-namespace PublicationExtract)
    elif [[ "$name" == CollectionIndexCallees ]]; then
        flags+=(-namespace CollectionIndexExtract)
    elif [[ "$name" == LinearProbe || "$name" == LinearExact || "$name" == LinearOrdering || "$name" == LinearArithmetic || "$name" == LinearDecimal || "$name" == LinearScalar || "$name" == LinearCount || "$name" == LinearAggregate || "$name" == LinearString || "$name" == LinearStringNamed || "$name" == LinearInterval || "$name" == LinearIndex ]]; then
        flags+=(-namespace LinearExtract -loops-to-rec -no-progress-bar)
    elif [[ "$name" == ScalarBinding ]]; then
        flags+=(-namespace BindingExtract)
    elif [[ "$name" == CountBinding || "$name" == CountList || "$name" == CountCaller ]]; then
        flags+=(-namespace "${name}Extract")
    elif [[ "$name" == AggregateCaller ]]; then
        flags+=(-namespace AggregateExtract)
    elif [[ "$name" == ContentProbe ]]; then
        flags+=(-namespace ContentExtract)
    elif [[ "$name" == ScalarCaller ]]; then
        flags+=(-namespace ScalarCallerExtract)
    elif [[ "$name" == HostProbe ]]; then
        flags+=(-namespace HostProbe)
    elif [[ "$name" == ProgramProbe ]]; then
        flags+=(-namespace ProgramExtract)
    elif [[ "$name" == OutcomeExecution ]]; then
        flags+=(-namespace OutcomeCall)
    elif [[ "$name" == LiteralProbe ]]; then
        flags+=(-namespace LiteralExtract)
    elif [[ "$name" == AtomProbe ]]; then
        flags+=(-namespace AtomExtract)
    elif [[ "$name" == CursorProbe ]]; then
        flags+=(-namespace CursorExtract)
    elif [[ "$name" == WidthProbe ]]; then
        flags+=(-namespace WidthExtract)
    elif [[ "$name" == LexerProbe ]]; then
        flags+=(-namespace LexerExtract)
    elif [[ "$name" == FindProbe ]]; then
        flags+=(-namespace HostLookup)
    elif [[ "$name" == ExponentProbe ]]; then
        flags+=(-namespace ExponentExtract)
    elif [[ "$name" == FailureConversions ]]; then
        flags+=(-namespace ConversionExtract)
    elif [[ "$name" == BinaryProbe ]]; then
        flags+=(-namespace BinaryExtract)
    elif [[ "$name" == EqualityProbe ]]; then
        flags+=(-namespace EqualityExtract)
    elif [[ "$name" == ScalarProbe ]]; then
        flags+=(-namespace ScalarExtract)
    elif [[ "$name" == PrepareInputProbe ]]; then
        flags+=(-namespace PrepareInputExtract)
    elif [[ "$name" == FoldBandProbe ]]; then
        flags+=(-namespace FoldBandExtract)
    elif [[ "$name" == IterationProbe ]]; then
        flags+=(-namespace IterationExtract)
    elif [[ "$name" == SlotHasherProbe ]]; then
        flags+=(-namespace SlotHasherExtract)
    fi
    split_model=
    case "$name" in
        NumericOrder)
            split_model='numeric ordering model'
            external_script=numeric-order-external.py
            ;;
        ComparisonInfixProbe)
            split_model='comparison infix model'
            external_script=comparison-infix-external.py
            ;;
    esac
    if [[ -n "$split_model" ]]; then
        flags+=(-split-files)
        dir="$(mktemp -d "$dir/model.XXXXXXXX")" || fail "Cannot isolate $split_model"
    fi
    export CARGO_TARGET_DIR="$work/target-$name"
    rm -f "$dir/$name.llbc" "$dir/$name.lean" || fail "Cannot clear probe output: $dir"
    stored "--key=$rust_identity" --input "$charon" --input "$(dirname "$charon")/charon-driver" \
        "${sources[@]}" --reads --capture "$dir" --log "$dir/charon.log" -- \
        "$charon" cargo --preset aeneas --sysroot default "$@" '--rustc-arg=--emit=dep-info=<reads>' \
        --dest-file "$dir/$name.llbc" -- --locked --offline --lib -p "$package" || {
        cat "$dir/charon.log" >&2; exit 1;
    }
    "$charon" pretty-print "$dir/$name.llbc" >"$dir/$name.pretty.txt" || fail "Cannot print LLBC for $name"
    model="$dir/$name.llbc"
    if [[ "$name" == LinearProbe || "$name" == LinearExact || "$name" == LinearOrdering || "$name" == LinearArithmetic || "$name" == LinearDecimal || "$name" == LinearScalar || "$name" == LinearCount || "$name" == LinearAggregate || "$name" == LinearString || "$name" == LinearStringNamed || "$name" == LinearInterval || "$name" == LinearIndex ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate the prepared linear evaluator'
        model="$dir/selected/$name.llbc"
        local selection=("$dir/$name.llbc" "$model")
        if [[ "$name" == LinearExact ]]; then
            selection+=(--instructions Binary Finish --targets --expressions Binary Number \
                --operations Static --cloned-values Null Number)
        elif [[ "$name" == LinearOrdering ]]; then
            selection+=(--instructions Input Binary Finish --targets --expressions Host Number Null Boolean Binary \
                --operations Static)
        elif [[ "$name" == LinearArithmetic ]]; then
            selection+=(--instructions Copy Negate Binary Finish --targets --expressions Negate Binary Number \
                --operations Static --cloned-values Null Number)
        elif [[ "$name" == LinearDecimal ]]; then
            selection+=(--instructions Copy Finish --targets --expressions Number \
                --operations Static --cloned-values Null Number)
        elif [[ "$name" == LinearScalar ]]; then
            selection+=(--instructions Copy Call Negate Finish --targets Builtin --call-arguments positional \
                --expressions Builtin Number Null Negate --operations Static Name \
                --cloned-values Null Number)
        elif [[ "$name" == LinearCount ]]; then
            selection+=(--instructions Input Call Finish --targets Builtin --call-arguments positional \
                --expressions Builtin Host --operations Static Name \
                --cloned-values Null)
        elif [[ "$name" == LinearAggregate ]]; then
            selection+=(--instructions Copy Call Finish --targets Builtin --call-arguments positional \
                --expressions Builtin Number --operations Static Name \
                --cloned-values Null Number)
        elif [[ "$name" == LinearString || "$name" == LinearStringNamed ]]; then
            call_arguments=positional
            if [[ "$name" == LinearStringNamed ]]; then call_arguments=named; fi
            selection+=(--instructions Copy Call Finish --targets Conversion --call-arguments "$call_arguments" \
                --expressions Conversion Number --operations Static \
                --cloned-values Null Number)
        elif [[ "$name" == LinearInterval ]]; then
            selection+=(--instructions Outlined Copy Input Finish --outlined BeginIteration IterationNext \
                --targets --expressions Iteration Number Local Host)
        elif [[ "$name" == LinearIndex ]]; then
            selection+=(--instructions Outlined Copy Input Finish BeginCollection CheckItem List --outlined BeginIndex Index \
                --targets --expressions Filter Host RowName Number Local Null Boolean List \
                --index-mir "$dir/mir")
        fi
        python3 -B "$here/prepare-linear-llbc.py" "${selection[@]}" ||
            fail 'Cannot prepare the linear evaluator and lowering'
        python3 -B "$here/prepare-failure-conversions.py" "$model" "$model" ||
            fail 'Cannot abstract the dynamic host payload in the linear evaluator'
    elif [[ "$name" == CollectionIndexCallees ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate collection layout preparation'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-expression-stack.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot prepare collection layout'
    elif [[ "$name" == HostProbe || "$name" == ScalarBinding || "$name" == CountBinding ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate the expression stack'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-expression-stack.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot select the numeric expression path'
    elif [[ "$name" == CountList ]]; then
        mkdir "$dir/selected" || fail 'Cannot prepare list evaluation'
        model="$dir/selected/$name.llbc"
        intermediate="$dir/count-branch/$name.llbc"
        mkdir "$dir/count-branch" || fail 'Cannot isolate count branch'
        python3 -B "$here/prepare-count-list.py" "$dir/$name.llbc" "$intermediate" &&
            python3 -B "$here/prepare-band-length.py" "$intermediate" "$model" ||
            fail 'Cannot select list access for count'
    elif [[ "$name" == JsonProbe ]]; then
        mkdir "$dir/selected" || fail 'Cannot prepare JSON encoding'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-json-llbc.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot lower the JSON writer'
    elif [[ "$name" == TranscendentalCallerProbe ]]; then
        mkdir "$dir/selected" || fail 'Cannot prepare the transcendental calls'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-transcendental.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot prepare the transcendental evaluation'
    elif [[ "$name" == ProgramProbe ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate the Program entry points'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-program-llbc.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot prepare the Program calls'
    elif [[ "$name" == LiteralProbe || "$name" == AtomProbe || "$name" == CursorProbe ||
            "$name" == LexerProbe || "$name" == ExponentProbe ||
            "$name" == ReadProbe || "$name" == ScanProbe || "$name" == TriviaProbe ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate a decimal token'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-literal-llbc.py" "$dir/$name.llbc" "$model" ||
            fail "Cannot select the token path in $name"
    elif [[ "$name" == PlainProbe || "$name" == ReferenceProbe || "$name" == HeadProbe ||
            "$name" == TailProbe || "$name" == ActionProbe || "$name" == FlowProbe ||
            "$name" == DeclaredProbe || "$name" == OptionsProbe || "$name" == CompiledProbe ]]; then
        mkdir "$dir/selected" || fail "Cannot isolate $name"
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-parser-llbc.py" "$dir/$name.llbc" "$model" ||
            fail "Cannot select the comparison path in $name"
    elif [[ "$name" == WidthProbe || "$name" == ScalarProbe || "$name" == StringProbe ||
          "$name" == ScalarCaller || "$name" == CountCaller || "$name" == AggregateCaller ]]; then
        mkdir "$dir/selected" || fail "Cannot isolate $name"
        model="$dir/selected/$name.llbc"
        length_args=("$dir/$name.llbc" "$model")
        if [[ "$name" == WidthProbe ]]; then
            show_dependencies "$name" "$seen"
            length_args+=("$seen/LiteralProbe/LiteralProbe.llbc")
        fi
        python3 -B "$here/prepare-band-length.py" "${length_args[@]}" ||
            fail "Cannot prepare slice patterns in $name"
        if [[ "$name" == AggregateCaller ]]; then
            python3 -B "$here/link-median-region.py" "$model" "$dir/regions.llbc" "$dir/mir" aggregate ||
                fail "Cannot connect the product operand borrow"
            model="$dir/regions.llbc"
            raw="$dir/loops"
            mkdir "$raw" || fail "Cannot isolate aggregate loop diagnostics"
            status=0
            translate 1 "$raw/aeneas.log" "$raw" "$model" "${flags[@]}" || status=$?
            [[ "$status" == 1 ]] || { cat "$raw/aeneas.log" >&2; exit 1; }
            missing="Could not translate the body of function 'feelite::eval::builtin_aggregate::"
            grep -F "${missing}number_extremum because" "$raw/aeneas.log" >/dev/null &&
                grep -F "${missing}string_extremum because" "$raw/aeneas.log" >/dev/null &&
                grep -F "${missing}string_extremum::{impl core::ops::function::FnMut" "$raw/aeneas.log" >/dev/null &&
                [[ "$(grep -cF Unimplemented "$raw/aeneas.log")" == 1 ]] &&
                grep -F "${missing}mode because" "$raw/aeneas.log" >/dev/null &&
                grep -F "${missing}numeric_runs because" "$raw/aeneas.log" >/dev/null &&
                grep -F "${missing}numeric_runs::{impl core::ops::function::FnMut" "$raw/aeneas.log" >/dev/null &&
                [[ "$(grep -cF "Can't end abstraction" "$raw/aeneas.log")" == 2 ]] &&
                [[ "$(grep -cF 'Internal error, please file an issue' "$raw/aeneas.log")" == 3 ]] &&
                grep -F 'because of 6 errors, including 5 unique errors' "$raw/aeneas.log" >/dev/null ||
                fail "Unexpected aggregate loop diagnostics"
            python3 -B "$here/prepare-extremum-llbc.py" "$model" "$raw/extrema.llbc" ||
                fail "Cannot prepare the extremum loops"
            python3 -B "$here/prepare-mode-llbc.py" "$raw/extrema.llbc" "$raw/$name.llbc" ||
                fail "Cannot prepare the mode loop"
            model="$raw/$name.llbc"
            "$charon" pretty-print "$model" >"$raw/$name.pretty.txt" || fail "Cannot print the prepared aggregate loops"
        fi
    elif [[ "$name" == EqualityProbe ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate the first equality pair'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-equality-llbc.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot select the first equality pair'
    elif [[ "$name" == OperationBudgetProbe ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate the budget calls'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-failure-conversions.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot abstract the dynamic host payload in budget calls'
    elif [[ "$name" == FailureConversions || "$name" == OutcomeExecution ]]; then
        mkdir "$dir/selected" || fail 'Cannot isolate the failure calls'
        model="$dir/selected/$name.llbc"
        python3 -B "$here/prepare-failure-conversions.py" "$dir/$name.llbc" "$model" ||
            fail 'Cannot isolate the concrete failure conversions'
    fi
    status=0
    translate "$expected" "$dir/aeneas.log" "$dir" "$model" "${flags[@]}" || status=$?
    printf '%s: Charon=0 Aeneas=%s\n' "$name" "$status"
    [[ "$status" == "$expected" ]] || { cat "$dir/aeneas.log" >&2; exit 1; }
    if [[ "$name" != WidthProbe ]]; then
        show_dependencies "$name" "$seen"
    fi
    if [[ "$name" == PowerAssignProbe ]]; then
        missing="feelite_decnum::rounded_power::{feelite_decnum::rounded_power::Bound<'a>}::multiply_assign"
        grep -F "Could not translate the body of function '$missing" "$dir/aeneas.log" >/dev/null &&
            grep -F 'Unreachable' "$dir/aeneas.log" >/dev/null &&
            grep -F 'because of 1 errors, including 1 unique errors' "$dir/aeneas.log" >/dev/null ||
            fail "Unexpected multiplication diagnostic for $name"
        python3 -B "$here/prepare-power-assign.py" "$dir/$name.llbc" "$dir/Read.llbc" "$dir/Write.llbc" ||
            fail "Cannot separate multiplication inputs and writes"
        for part in Read Write; do
            "$charon" pretty-print "$dir/$part.llbc" >"$dir/$part.pretty.txt" ||
                fail "Cannot print $name $part"
            translate 0 "$dir/$part.log" "$dir" "$dir/$part.llbc" "${flags[@]}" || {
                cat "$dir/$part.log" >&2; exit 1;
            }
            printf '%s %s: prepared Aeneas=0\n' "$name" "$part"
        done
        python3 -B "$here/drop-source-line-spans.py" "$dir/$name.lean" "$dir/Read.lean" "$dir/Write.lean" ||
            fail "Cannot drop source line spans: $name"
        return 0
    fi
    if [[ "$name" == RootCallerProbe ]]; then
        missing='feelite::eval::builtin_aggregate::median_pair::'
        grep -F "Could not translate the body of function '${missing}{impl core::ops::function::FnMut<(&'_1 feelite::value::Value,), feelite_decnum::fixed_exact::normalized::ExactDecimalRef<'_2>>" "$dir/aeneas.log" >/dev/null &&
            [[ "$(grep -cF "Can't end abstraction" "$dir/aeneas.log")" == 1 ]] &&
            grep -F 'because of 1 errors, including 1 unique errors' "$dir/aeneas.log" >/dev/null ||
            fail "Unexpected median diagnostics"
        raw="$dir"
        dir="$(mktemp -d "$raw/linked.XXXXXXXX")" || fail "Cannot isolate $name"
        python3 -B "$here/link-median-region.py" "$raw/$name.llbc" "$dir/$name.llbc" "$raw/mir" ||
            fail "Cannot connect the median operand borrow"
        translate 0 "$dir/aeneas.log" "$dir" "$dir/$name.llbc" "${flags[@]}" || {
            cat "$dir/aeneas.log" >&2; exit 1;
        }
    fi
    if [[ "$name" == BandSplitProbe ||
            "$name" == PowerSubtractProbe || "$name" == PowerReciprocalProbe ||
            "$name" == PowerEndpointProbe || "$name" == PowerDigitsProbe ]]; then
        errors=1
        if [[ "$name" == PowerDigitsProbe ]]; then
            prepare=prepare-power-digits.py
            reason=Unimplemented
            grep -Fx 'axiom rounded_power.Bound.from_nonzero_words' "$dir/$name.lean" >/dev/null ||
                fail "Missing original opaque constructor for $name"
        elif [[ "$name" == PowerReciprocalProbe ]]; then
            prepare=prepare-power-reciprocal.py
            missing='feelite_decnum::rounded_power::reciprocal_endpoint'
            reason='Joining region abstractions containing shared loans'
        elif [[ "$name" == PowerSubtractProbe ]]; then
            prepare=prepare-power-subtract.py
            missing='feelite_decnum::rounded_power::subtract_residue'
            reason=Unreachable
        elif [[ "$name" == PowerEndpointProbe ]]; then
            prepare=prepare-power-endpoints.py
            missing="feelite_decnum::rounded_power::{feelite_decnum::rounded_power::Bound<'_0>}::quantize"
            reason='Joining region abstractions containing shared loans'
            errors=2
            grep -F "Could not translate the body of function 'feelite_decnum::rounded_power::convert_bracket " \
                "$dir/aeneas.log" >/dev/null && grep -F 'Unreachable' "$dir/aeneas.log" >/dev/null ||
                fail "Unexpected bracket conversion diagnostic for $name"
        elif [[ "$name" == BandSplitProbe ]]; then
            prepare=prepare-band-length.py
            missing='feelite::eval::builtin_aggregate::expanded_sum'
            reason='Unsupported operation: &raw const'
            errors=2
            guard='feelite::eval::builtin_aggregate::separated_sum_cannot_fit'
            grep -F "Could not translate the body of function '$guard" "$dir/aeneas.log" >/dev/null &&
                grep -F 'Inconsistent projection:' "$dir/aeneas.log" >/dev/null ||
                fail "Unexpected slice guard diagnostic for $name"
        fi
        if [[ "$name" != PowerDigitsProbe ]]; then
            grep -F "Could not translate the body of function '$missing" "$dir/aeneas.log" >/dev/null ||
                fail "Unexpected missing body for $name"
        fi
            grep -F "$reason" "$dir/aeneas.log" >/dev/null &&
            grep -F "because of $errors errors, including $errors unique errors" "$dir/aeneas.log" >/dev/null ||
            fail "Unexpected diagnostic for $name"
        raw="$dir"
        dir="$(mktemp -d "$raw/linked.XXXXXXXX")" || fail "Cannot isolate $name"
        python3 -B "$here/$prepare" "$raw/$name.llbc" "$dir/$name.llbc" ||
            fail "Cannot prepare the $name body"
        "$charon" pretty-print "$dir/$name.llbc" >"$dir/$name.pretty.txt" || fail "Cannot print the prepared $name"
        translate 0 "$dir/aeneas.log" "$dir" "$dir/$name.llbc" "${flags[@]}" || {
            cat "$dir/aeneas.log" >&2; exit 1;
        }
        printf '%s: prepared Aeneas=0\n' "$name"
    fi
    generated=("$dir"/*.lean)
    [[ ! -e "${generated[0]}" ]] || python3 "$here/drop-source-line-spans.py" "${generated[@]}" ||
        fail "Cannot drop source line spans: $name"
    if [[ "$name" == NumberDomainProbe ]]; then
        python3 "$here/link-power-positive.py" "$dir/$name.pretty.txt" "$dir/$name.lean" ||
            fail "Cannot type the Boolean in $name"
        python3 "$here/link-render-public.py" "$dir/$name.lean" ||
            fail "Cannot link render_public in $name"
    fi
    if [[ -n "$split_model" ]]; then
        python3 "$here/$external_script" "$dir" "$dir" || fail "Cannot link $split_model"
        for module in TypesExternal Types FunsExternal Funs; do
            same "$dir/$module.lean" "$here/$name/$module.lean" || fail "Regenerated $name/$module does not match"
            sha "$dir/$module.lean" || fail "Cannot hash regenerated $name/$module"
        done
    elif [[ "$name" == NumberDomainProbe ]]; then
        python3 "$here/prepare-result-discriminant.py" "$dir/$name.llbc" || fail 'Cannot bind the Result tags'
        same "$dir/NumberWithTags.lean" "$here/$name.lean" || fail 'Regenerated number model differs'
        sha "$dir/NumberWithTags.lean" || fail 'Cannot hash regenerated number model'
    elif [[ "$name" == PowerPrecisionProbe ]]; then
        [[ -s "$dir/$name.lean" ]] || fail 'Missing precision callee extraction'
    elif [[ "$name" == PowerDriverCallees ]]; then
        python3 -B "$here/link-power-driver.py" "$dir/$name.lean" \
            "$seen/PowerPrecisionProbe/PowerPrecisionProbe.lean" "$models/NumberDomainProbe.lean" \
            "$dir/linked.lean" || fail 'Cannot link the power driver'
        same "$dir/linked.lean" "$here/RoundedPowerDriverCallees.lean" ||
            fail 'Regenerated power driver differs'
    elif [[ "$name" == PowerSubtractProbe ]]; then
        python3 -B "$here/link-power-subtract.py" "$dir/$name.lean" "$dir/linked.lean" \
            || fail "Cannot link the power subtraction"
        same "$dir/linked.lean" "$here/$name.lean" || fail "Regenerated $name differs"
        sha "$dir/linked.lean" || fail "Cannot hash regenerated subtraction"
    elif [[ "$name" == PowerEndpointProbe || "$name" == PowerReciprocalProbe ]]; then
        cp "$dir/$name.lean" "$raw/prepared.lean" || fail "Cannot save prepared $name"
    elif [[ "$name" == PowerCallees ]]; then
        grep -F 'Joining region abstractions containing shared loans' "$dir/aeneas.log" >/dev/null ||
            fail 'Missing expected power callee diagnostic'
        (cd "$dir" && python3 -B "$here/link-power-callees.py") || fail 'Cannot link power callees'
        same "$dir/PowerCalleesLinked.lean" "$here/RoundedPowerCallees.lean" ||
            fail 'Regenerated power callees differ'
    elif [[ "$name" == SignedAddProbe || "$name" == OrderedProbe ]]; then
        prepare=(python3 -B "$here/prepare-signed-add.py")
        if [[ "$name" == OrderedProbe ]]; then
            prepare+=(--ordered)
            entry=combine_ordered
            link=link-ordered.py
            template=OrderedCombine.lean.in
        else
            entry=add_to
            link=link-signed-add.py
            template=SignedAdd.lean.in
        fi
        grep -F "Could not translate the body of function 'feelite_decnum::wide::mean::limb_workspace::$entry::" "$dir/aeneas.log" >/dev/null &&
            grep -F "Can't end abstraction" "$dir/aeneas.log" >/dev/null &&
            grep -F 'because of 1 errors, including 1 unique errors' "$dir/aeneas.log" >/dev/null ||
            fail 'Unexpected word combination closure diagnostic'
        "${prepare[@]}" "$dir/$name.llbc" "$dir/Prepared.llbc" ||
            fail 'Cannot specialize the word combination iterator'
        "$charon" pretty-print "$dir/Prepared.llbc" >"$dir/Prepared.pretty.txt" ||
            fail 'Cannot print the word combination iterator'
        translate 0 "$dir/Prepared.log" "$dir" "$dir/Prepared.llbc" "${flags[@]}" || {
            cat "$dir/Prepared.log" >&2; exit 1;
        }
        printf '%s: prepared Aeneas=0\n' "$name"
        python3 -B "$here/drop-source-line-spans.py" "$dir/Prepared.lean" &&
        python3 -B "$here/$link" "$dir/$name.lean" "$dir/Prepared.lean" "$dir/$template" ||
            fail 'Cannot link the word combination'
        same "$dir/$template" "$here/$template" ||
            fail 'Regenerated word combination differs'
        sha "$dir/$template" || fail 'Cannot hash regenerated word combination'
    elif [[ "$name" == SeparateDivisionProbe ]]; then
        separate_division_diagnostic "$dir/aeneas.log" ||
            fail "Unexpected separate division diagnostic for $name"
        python3 -B "$here/prepare-separate-division.py" "$dir/$name.llbc" "$dir/Separate.llbc" ||
            fail 'Cannot specialize the separate quotient traversal'
        "$charon" pretty-print "$dir/Separate.llbc" >"$dir/Separate.pretty.txt" ||
            fail 'Cannot print the separate quotient traversal'
        translate 0 "$dir/Separate.log" "$dir" "$dir/Separate.llbc" "${flags[@]}" || {
            cat "$dir/Separate.log" >&2; exit 1;
        }
        printf '%s: prepared Aeneas=0\n' "$name"
        python3 -B "$here/drop-source-line-spans.py" "$dir/Separate.lean" &&
        python3 -B "$here/link-separate-division.py" "$dir/Separate.lean" "$dir/SeparateLinked.lean" ||
            fail 'Cannot link the separate quotient traversal'
        same "$dir/SeparateLinked.lean" "$here/$name.lean" ||
            fail 'Regenerated separate quotient traversal differs'
        sha "$dir/SeparateLinked.lean" || fail 'Cannot hash the separate quotient traversal'
    elif [[ "$name" == QuantizeProbe ]]; then
        separate_division_diagnostic "$dir/aeneas.log" ||
            fail "Unexpected separate division diagnostic for $name"
        python3 -B "$here/link-word-division.py" --quantize "$dir/$name.lean" \
            "$seen/SeparateDivisionProbe/SeparateDivisionProbe.lean" "$dir/QuantizeLinked.lean" ||
            fail 'Cannot link the separate division used by quantize'
        same "$dir/QuantizeLinked.lean" "$here/$name.lean" || fail "Regenerated $name differs"
        sha "$dir/QuantizeLinked.lean" || fail "Cannot hash regenerated $name"
    elif [[ "$name" == BlockWriterProbe ]]; then
        python3 -B "$here/prepare-block-writer.py" "$dir/$name.llbc" "$dir/Writer.llbc" "$dir/Reverse.llbc" ||
            fail 'Cannot specialize the decimal block writer'
        "$charon" pretty-print "$dir/Writer.llbc" >"$dir/Writer.pretty.txt" ||
            fail 'Cannot print the decimal block writer'
        translate 0 "$dir/Writer.log" "$dir" "$dir/Writer.llbc" "${flags[@]}" || {
            cat "$dir/Writer.log" >&2; exit 1;
        }
        printf '%s: prepared Aeneas=0\n' "$name"
        python3 -B "$here/drop-source-line-spans.py" "$dir/Writer.lean" &&
        python3 -B "$here/link-block-writer.py" "$dir/$name.lean" "$dir/Writer.lean" "$dir/WriterLinked.lean" ||
            fail 'Cannot link the decimal block writer'
        same "$dir/WriterLinked.lean" "$here/$name.lean" ||
            fail 'Regenerated decimal block writer differs'
        sha "$dir/WriterLinked.lean" || fail 'Cannot hash the decimal block writer'
        python3 -B "$here/specialize-decimal-blocks.py" "$dir/Reverse.llbc" "$dir/Captured.llbc" ||
            fail 'Cannot instantiate the decimal block writer'
        translate 0 "$dir/Captured.log" "$dir" "$dir/Captured.llbc" "${flags[@]}" || {
            cat "$dir/Captured.log" >&2; exit 1;
        }
        printf '%s: captured writer Aeneas=0\n' "$name"
        python3 -B "$here/link-captured-writer.py" "$dir/$name.lean" "$dir/Writer.lean" \
            "$dir/Captured.lean" "$dir/CapturedWriter.lean" || fail 'Cannot link the captured writer'
        same "$dir/CapturedWriter.lean" "$here/CapturedWriter.lean" ||
            fail 'Regenerated CapturedWriter does not match'
        sha "$dir/CapturedWriter.lean" || fail 'Cannot hash the captured writer'
    elif [[ "$name" == PowerStageProbe || "$name" == PowerDigitsProbe ||
            "$name" == PowerWriterProbe || "$name" == WordDivisionDigitExtract ]]; then
        case "$name" in
            PowerStageProbe) link=power-stage ;;
            PowerDigitsProbe) link=power-digits-callees ;;
            PowerWriterProbe) link=power-writer-callees ;;
            WordDivisionDigitExtract) link=word-division-digit ;;
        esac
        if [[ "$name" == PowerDigitsProbe ]]; then
            cp "$dir/$name.lean" "$raw/prepared.lean" || fail "Cannot save prepared $name"
        elif [[ "$expected" == 1 ]]; then
            grep -F 'set as non-endable' "$dir/aeneas.log" >/dev/null ||
                fail "Missing expected division diagnostic for $name"
        fi
        python3 "$here/link-$link.py" "$dir/$name.lean" "$dir/linked.lean" ||
            fail "Cannot link $name"
        linked="$dir/linked.lean"
        if [[ "$name" == PowerStageProbe ]]; then
            python3 -B "$here/link-power-endpoints.py" "$seen/PowerEndpointProbe/prepared.lean" \
                "$linked" "$dir/with-endpoints.lean" || fail "Cannot link the power endpoints"
            python3 -B "$here/link-power-words.py" "$seen/PowerDigitsProbe/prepared.lean" \
                "$dir/with-endpoints.lean" "$dir/with-words.lean" || fail "Cannot link the digit constructor"
            source="$seen/PowerAssignProbe"
            python3 -B "$here/link-power-assign.py" "$source/PowerAssignProbe.lean" "$source/Read.lean" \
                "$source/Write.lean" "$dir/with-words.lean" "$dir/PowerAssignProbe.lean" \
                "$dir/with-multiply.lean" || fail "Cannot link the power multiplication"
            same "$dir/PowerAssignProbe.lean" "$here/PowerAssignProbe.lean" ||
                fail "Regenerated PowerAssignProbe differs"
            sha "$dir/PowerAssignProbe.lean" || fail "Cannot hash regenerated multiplication"
            python3 -B "$here/link-power-reciprocal.py" "$seen/PowerReciprocalProbe/prepared.lean" \
                "$dir/with-multiply.lean" "$dir/with-reciprocal.lean" || fail "Cannot link the power reciprocal"
            linked="$dir/with-reciprocal.lean"
        fi
        if [[ "$name" == PowerStageProbe || "$name" == PowerWriterProbe ]]; then
            python3 -B "$here/link-word-division.py" "$linked" "$dir/with-division.lean" ||
                fail "Cannot link in-place division for $name"
            linked="$dir/with-division.lean"
        elif [[ "$name" == WordDivisionDigitExtract ]]; then
            same "$linked" "$here/$name.lean" || fail "Regenerated $name differs"
            grep -F "Unimplemented" "$dir/aeneas.log" >/dev/null &&
            grep -F "because of 2 errors, including 2 unique errors" "$dir/aeneas.log" >/dev/null ||
                fail 'Unexpected in-place division diagnostic'
            python3 -B "$here/prepare-word-division.py" "$dir/$name.llbc" "$dir/InPlace.llbc" ||
                fail 'Cannot specialize the in-place traversal'
            "$charon" pretty-print "$dir/InPlace.llbc" >"$dir/InPlace.pretty.txt" ||
                fail 'Cannot print the in-place traversal'
            translate 0 "$dir/InPlace.log" "$dir" "$dir/InPlace.llbc" "${flags[@]}" || {
                cat "$dir/InPlace.log" >&2; exit 1;
            }
            printf '%s: prepared Aeneas=0\n' "$name"
            python3 -B "$here/drop-source-line-spans.py" "$dir/InPlace.lean" &&
            python3 -B "$here/link-word-division.py" "$dir/InPlace.lean" "$dir/WordDivisionInPlace.lean" ||
                fail 'Cannot connect in-place division to the scalar step'
            same "$dir/WordDivisionInPlace.lean" "$here/WordDivisionInPlace.lean" ||
                fail 'Regenerated in-place division differs'
            sha "$dir/WordDivisionInPlace.lean" || fail 'Cannot hash in-place division'
        fi
        [[ "$name" == WordDivisionDigitExtract ]] || same "$linked" "$here/$name.lean" || fail "Regenerated $name differs"
        sha "$linked" || fail "Cannot hash regenerated $name"
    elif [[ "$name" == MeanCalculate ]]; then
        (cd "$dir" && python3 "$here/link-mean-calculate.py") || fail 'Cannot link the mean calculation'
        same "$dir/MeanCalculateLinked.lean" "$here/MeanQuotientCalculate.lean" ||
            fail 'Regenerated MeanQuotientCalculate does not match'
        sha "$dir/MeanCalculateLinked.lean" || fail 'Cannot hash regenerated MeanQuotientCalculate'
    elif [[ "$name" == ProductCallees ]]; then
        (cd "$dir" && python3 "$here/link-product-callees.py") || fail 'Cannot link the product callees'
        same "$dir/ProductCalleesLinked.lean" "$here/ExactProductCallees.lean" ||
            fail 'Regenerated ExactProductCallees does not match'
        sha "$dir/ProductCalleesLinked.lean" || fail 'Cannot hash regenerated ExactProductCallees'
    elif [[ "$name" == SampleRatio ]]; then
        python3 "$here/check-root-calls.py" "$dir/$name.llbc" || fail "Unexpected root call paths in $name"
        python3 "$here/link-sample-ratio.py" "$dir/SampleRatio.lean" "$seen/MeanDivisorProbe/MeanDivisorProbe.lean" "$dir/NonZeroConstruction.lean" \
            "$dir/SampleRatioProbe.lean" || fail 'Cannot link the sample-ratio extraction'
        same "$dir/NonZeroConstruction.lean" "$here/NonZeroConstruction.lean" ||
            fail 'Regenerated NonZeroConstruction does not match'
        sha "$dir/NonZeroConstruction.lean" || fail 'Cannot hash regenerated NonZeroConstruction'
        same "$dir/SampleRatioProbe.lean" "$here/SampleRatioProbe.lean" ||
            fail 'Regenerated SampleRatioProbe does not match'
        sha "$dir/SampleRatioProbe.lean" || fail 'Cannot hash regenerated SampleRatioProbe'
    elif [[ "$name" == MeanDivisorProbe ]]; then
        [[ -s "$dir/$name.lean" ]] || fail 'Missing nonzero minimum extraction'
    elif [[ "$name" == DecimalScaleProbe ]]; then
        [[ -s "$dir/$name.lean" ]] || fail 'Missing decimal scale extraction'
    elif [[ "$name" == OperationBudgetProbe ]]; then
        python3 -B "$here/link-budget-inputs.py" "$dir/$name.lean" \
            "$seen/DecimalScaleProbe/DecimalScaleProbe.lean" "$dir/BudgetLinked.lean" ||
            fail 'Cannot link the scale and budget extractions'
        same "$dir/BudgetLinked.lean" "$here/OperationBudgetProbe.lean" ||
            fail 'Regenerated OperationBudgetProbe does not match'
        sha "$dir/BudgetLinked.lean" || fail 'Cannot hash regenerated OperationBudgetProbe'
    elif [[ "$name" == LimbDigitsProbe ]]; then
        python3 -B "$here/link-limb-digits.py" "$dir/$name.lean" "$models/DivisionProbe.lean" "$dir/LimbDigitsCall.lean" ||
            fail 'Cannot link the decimal digit counter'
        same "$dir/LimbDigitsCall.lean" "$here/LimbDigitsCall.lean" ||
            fail 'Regenerated LimbDigitsCall does not match'
        sha "$dir/LimbDigitsCall.lean" || fail 'Cannot hash regenerated LimbDigitsCall'
    elif [[ "$name" == BandSplitProbe ]]; then
        python3 -B "$here/link-band-split.py" "$dir/$name.lean" "$dir/linked.lean" ||
            fail 'Cannot link the aggregate grouping'
        same "$dir/linked.lean" "$here/$name.lean" || fail "Regenerated $name differs"
        sha "$dir/linked.lean" || fail "Cannot hash regenerated $name"
    elif [[ "$name" == FoldBandProbe ]]; then
        python3 -B "$here/link-fold-band.py" "$dir/$name.lean" "$models/DivisionProbe.lean" "$dir/linked.lean" ||
            fail 'Cannot link the aggregate loop'
        same "$dir/linked.lean" "$here/$name.lean" || fail "Regenerated $name differs"
        sha "$dir/linked.lean" || fail "Cannot hash regenerated $name"
    elif [[ "$name" == PrepareInputProbe || "$name" == IterationProbe ]]; then
        python3 -B "$here/link-value-model.py" "$dir/$name.lean" "$dir/linked.lean" ||
            fail "Cannot link $name"
        same "$dir/linked.lean" "$here/$name.lean" || fail "Regenerated $name differs"
        sha "$dir/linked.lean" || fail "Cannot hash regenerated $name"
    elif [[ "$name" == TextPredicateProbe ]]; then
        python3 -B "$here/link-identifier.py" "$dir/$name.lean" "$dir/IdentifierCall.lean" ||
            fail 'Cannot parameterize the identifier calls'
        same "$dir/IdentifierCall.lean" "$here/IdentifierCall.lean" ||
            fail 'Regenerated IdentifierCall does not match'
        sha "$dir/IdentifierCall.lean" || fail 'Cannot hash regenerated IdentifierCall'
    elif [[ "$name" == TranscendentalCallerProbe ]]; then
        python3 -B "$here/link-transcendental-calls.py" "$dir/$name.lean" \
            "$dir/TranscendentalCalls.lean" "$seen/RootCallerProbe/RootCallers.lean" || fail 'Cannot link the transcendental calls'
        same "$dir/TranscendentalCalls.lean" "$here/TranscendentalCalls.lean" ||
            fail 'Regenerated TranscendentalCalls does not match'
        sha "$dir/TranscendentalCalls.lean" "$seen/RootCallerProbe/RootCallers.lean" || fail 'Cannot hash regenerated TranscendentalCalls'
    elif [[ "$name" == VariancePrepareProbe ]]; then
        python3 -B "$here/link-variance-prepare.py" "$dir/$name.lean" "$dir/VariancePrepareCalls.lean" \
            "$seen/RootCallerProbe/RootCallers.lean" ||
            fail 'Cannot link the variance preparation calls'
        same "$dir/VariancePrepareCalls.lean" "$here/VariancePrepareCalls.lean" ||
            fail 'Regenerated VariancePrepareCalls does not match'
        sha "$dir/VariancePrepareCalls.lean" \
            "$seen/RootCallerProbe/RootCallers.lean" || fail 'Cannot hash regenerated VariancePrepareCalls'
    elif [[ "$name" == PublicationProbe ]]; then
        python3 -B "$here/prepare-exact-operators.py" --link-publication \
            "$dir/$name.lean" "$dir/linked.lean" || fail 'Cannot link the publication type'
        same "$dir/linked.lean" "$here/$name.lean" || fail 'Regenerated publication model differs'
        sha "$dir/linked.lean" || fail 'Cannot hash regenerated publication model'
    elif [[ "$name" == JsonProbe ]]; then
        python3 -B "$here/link-json.py" "$dir/$name.lean" "$seen/StringProbe/StringProbe.lean" \
            "$seen/NumberDomainProbe/NumberWithTags.lean" "$dir/JsonCalls.lean" || fail 'Cannot link JSON encoding'
        same "$dir/JsonCalls.lean" "$here/JsonCalls.lean" || fail 'Regenerated JsonCalls does not match'
        sha "$dir/JsonCalls.lean" || fail 'Cannot hash regenerated JsonCalls'
    elif [[ "$name" == StringProbe ]]; then
        python3 -B "$here/link-string.py" "$dir/$name.lean" "$seen/NumberDomainProbe/NumberWithTags.lean" \
            "$dir/RenderCalls.lean" || fail 'Cannot link the string conversion'
        same "$dir/RenderCalls.lean" "$here/RenderCalls.lean" || fail 'Regenerated RenderCalls does not match'
        sha "$dir/RenderCalls.lean" || fail 'Cannot hash regenerated RenderCalls'
    elif [[ "$name" == IntegerValueProbe ]]; then
        python3 -B "$here/link-integer-values.py" "$dir/$name.lean" \
            "$seen/OperandProbe/OperandProbe.lean" "$seen/NumberDomainProbe/NumberWithTags.lean" \
            "$dir/IntegerValueCalls.lean" || fail 'Cannot link the integer callers'
        same "$dir/IntegerValueCalls.lean" "$here/IntegerValueCalls.lean" ||
            fail 'Regenerated IntegerValueCalls does not match'
        sha "$dir/IntegerValueCalls.lean" || fail 'Cannot hash regenerated IntegerValueCalls'
    elif [[ "$name" == OperandProbe ]]; then
        python3 -B "$here/link-operand-calls.py" "$dir/$name.lean" \
            "$seen/operate_binary/operate_binary.llbc" "$dir/OperandCalls.lean" ||
            fail 'Cannot link the operand tests and calls'
        same "$dir/OperandCalls.lean" "$here/OperandCalls.lean" ||
            fail 'Regenerated OperandCalls does not match'
        sha "$dir/OperandCalls.lean" || fail 'Cannot hash regenerated OperandCalls'
    elif [[ "$name" == BinaryProbe ]]; then
        python3 -B "$here/link-binary.py" "$dir/$name.lean" \
            "$seen/OperationBudgetProbe/OperationBudgetProbe.lean" "$seen/OperandProbe/OperandProbe.lean" \
            "$dir/BinaryCalls.lean" || fail 'Cannot link binary operators'
        same "$dir/BinaryCalls.lean" "$here/BinaryCalls.lean" ||
            fail 'Regenerated BinaryCalls does not match'
        sha "$dir/BinaryCalls.lean" || fail 'Cannot hash regenerated BinaryCalls'
    elif [[ "$name" == EqualityProbe ]]; then
        python3 -B "$here/link-equality.py" "$dir/$name.lean" "$seen/BinaryProbe/BinaryProbe.lean" \
            "$seen/OperandProbe/OperandProbe.lean" "$models/NumberDomainProbe.lean" \
            "$dir/EqualityCalls.lean" || fail 'Cannot link equality'
        same "$dir/EqualityCalls.lean" "$here/EqualityCalls.lean" ||
            fail 'Regenerated EqualityCalls does not match'
        sha "$dir/EqualityCalls.lean" || fail 'Cannot hash regenerated EqualityCalls'
    elif [[ "$name" == OutcomeProbe ]]; then
        python3 -B "$here/link-outcome.py" "$dir/$name.lean" \
            "$seen/OperandProbe/OperandProbe.lean" "$seen/PrepareInputProbe/linked.lean" \
            "$dir/OutcomeCalls.lean" ||
            fail 'Cannot link the evaluation outcome'
        same "$dir/OutcomeCalls.lean" "$here/OutcomeCalls.lean" ||
            fail 'Regenerated OutcomeCalls does not match'
        sha "$dir/OutcomeCalls.lean" || fail 'Cannot hash regenerated OutcomeCalls'
    elif [[ "$name" == OutcomeExecution ]]; then
        host="$dir/host"
        mkdir "$host" || fail 'Cannot isolate the host-aware wrapper'
        python3 -B "$here/prepare-program-llbc.py" --host-projections "$model" "$host/HostWrapper.llbc" ||
            fail 'Cannot prepare host-aware reference projections'
        translate 0 "$host/aeneas.log" "$host" "$host/HostWrapper.llbc" "${flags[@]}" || {
            cat "$host/aeneas.log" >&2; exit 1;
        }
        python3 -B "$here/drop-source-line-spans.py" "$host/HostWrapper.lean" ||
            fail 'Cannot normalize the host-aware wrapper'
        python3 -B "$here/link-outcome-execution.py" "$host/HostWrapper.lean" "$dir/linked.lean" ||
            fail 'Cannot link the lowered outcome delivery'
        same "$dir/linked.lean" "$here/$name.lean" || fail 'Regenerated outcome execution does not match'
        sha "$dir/linked.lean" || fail 'Cannot hash regenerated outcome execution'
    elif [[ "$name" == ScalarProbe ]]; then
        python3 -B "$here/link-scalar.py" "$dir/$name.lean" \
            "$seen/OperandProbe/OperandProbe.lean" "$dir/ScalarCalls.lean" ||
            fail 'Cannot link scalar operations'
        same "$dir/ScalarCalls.lean" "$here/ScalarCalls.lean" ||
            fail 'Regenerated ScalarCalls does not match'
        sha "$dir/ScalarCalls.lean" || fail 'Cannot hash regenerated ScalarCalls'
    elif [[ "$name" == ScalarBinding ]]; then
        python3 -B "$here/link-scalar.py" --binding "$dir/$name.lean" \
            "$seen/OperandProbe/OperandProbe.lean" "$dir/NumericBindingCalls.lean" ||
            fail 'Cannot link the direct numeric argument check'
        same "$dir/NumericBindingCalls.lean" "$here/NumericBindingCalls.lean" ||
            fail 'Regenerated NumericBindingCalls does not match'
        sha "$dir/NumericBindingCalls.lean" || fail 'Cannot hash the direct numeric argument check'
    elif [[ "$name" == AggregateCaller ]]; then
        python3 -B "$here/prepare-expression.py" --link-aggregate "$seen" "$dir/AggregateBoundaryCalls.lean" ||
            fail 'Cannot link the aggregate caller'
        same "$dir/AggregateBoundaryCalls.lean" "$here/AggregateBoundaryCalls.lean" ||
            fail 'Regenerated AggregateBoundaryCalls does not match'
        sha "$dir/AggregateBoundaryCalls.lean" || fail 'Cannot hash regenerated AggregateBoundaryCalls'
    elif [[ "$name" == ContentProbe ]]; then
        python3 -B "$here/prepare-expression.py" --link-content "$seen" "$dir/ContentCalls.lean" ||
            fail 'Cannot link the content charge'
        same "$dir/ContentCalls.lean" "$here/ContentCalls.lean" ||
            fail 'Regenerated ContentCalls does not match'
        sha "$dir/ContentCalls.lean" || fail 'Cannot hash regenerated ContentCalls'
    elif [[ "$name" == ScalarCaller ]]; then
        python3 -B "$here/link-scalar.py" --caller "$seen" "$dir/ScalarBuiltinCalls.lean" ||
            fail 'Cannot link the scalar builtin callees'
        same "$dir/ScalarBuiltinCalls.lean" "$here/ScalarBuiltinCalls.lean" ||
            fail 'Regenerated ScalarBuiltinCalls does not match'
        sha "$dir/ScalarBuiltinCalls.lean" || fail 'Cannot hash regenerated ScalarBuiltinCalls'
    elif [[ "$name" == CountCaller ]]; then
        python3 -B "$here/prepare-expression.py" --link-count "$seen" "$dir/CountFrameCalls.lean" ||
            fail 'Cannot link count evaluation'
        same "$dir/CountFrameCalls.lean" "$here/CountFrameCalls.lean" ||
            fail 'Regenerated CountFrameCalls does not match'
        sha "$dir/CountFrameCalls.lean" || fail 'Cannot hash regenerated CountFrameCalls'
    elif [[ "$name" == CollectionIndexCallees ]]; then
        python3 -B "$here/link-collection-index.py" "$dir/$name.lean" "$dir/CollectionIndexCalls.lean" ||
            fail 'Cannot link collection and index callees'
        same "$dir/CollectionIndexCalls.lean" "$here/CollectionIndexCalls.lean" ||
            fail 'Regenerated CollectionIndexCalls does not match'
        sha "$dir/CollectionIndexCalls.lean" || fail 'Cannot hash regenerated collection and index callees'
    elif [[ "$name" == LinearProbe ]]; then
        python3 -B "$here/link-linear-model.py" "$dir/$name.lean" "$dir/LinearModel.lean" ||
            fail 'Cannot link the evaluator and lowering model'
        same "$dir/LinearModel.lean" "$here/LinearModel.lean" ||
            fail 'Regenerated LinearModel does not match'
        sha "$dir/LinearModel.lean" || fail 'Cannot hash regenerated LinearModel'
    elif [[ "$name" == LinearExact ]]; then
        local linked="$dir/linked"
        mkdir "$linked" || fail 'Cannot isolate the exact expression model'
        python3 -B "$here/link-linear-model.py" --exact "$dir/$name.lean" "$linked/LinearExact.lean" ||
            fail 'Cannot link the exact evaluator and lowering model'
        same "$linked/LinearExact.lean" "$here/LinearExact.lean" ||
            fail 'Regenerated LinearExact does not match'
        sha "$linked/LinearExact.lean" || fail 'Cannot hash regenerated LinearExact'
    elif [[ "$name" == LinearArithmetic || "$name" == LinearDecimal || "$name" == LinearScalar || "$name" == LinearCount || "$name" == LinearAggregate || "$name" == LinearString || "$name" == LinearStringNamed || "$name" == LinearInterval || "$name" == LinearIndex ]]; then
        local linked="$dir/linked"
        mkdir "$linked" || fail "Cannot isolate $name"
        python3 -B "$here/link-linear-model.py" --family "$name" "$dir/$name.lean" "$linked/$name.lean" ||
            fail "Cannot link $name evaluator and lowering"
        same "$linked/$name.lean" "$here/$name.lean" || fail "Regenerated $name does not match"
        sha "$linked/$name.lean" || fail "Cannot hash regenerated $name"
    elif [[ "$name" == LinearOrdering ]]; then
        local linked="$dir/linked"
        mkdir "$linked" || fail 'Cannot isolate the ordering model'
        python3 -B "$here/link-linear-model.py" --ordering "$dir/$name.lean" \
            "$seen/HostProbe/HostProbe.lean" "$linked/LinearOrdering.lean" ||
            fail 'Cannot link the ordering evaluator and lowering model'
        same "$linked/LinearOrdering.lean" "$here/LinearOrdering.lean" ||
            fail 'Regenerated LinearOrdering does not match'
        sha "$linked/LinearOrdering.lean" || fail 'Cannot hash regenerated LinearOrdering'
    elif [[ "$name" == ProgramProbe ]]; then
        python3 -B "$here/link-linear-program.py" "$dir/$name.lean" \
            "$seen/OutcomeExecution/host/HostWrapper.lean" "$seen/LinearProbe/LinearModel.lean" \
            "$seen/DecimalScaleProbe/DecimalScaleProbe.lean" \
            "$seen/OperationBudgetProbe/BudgetLinked.lean" "$dir" ||
            fail 'Cannot link the extracted Program inputs and evaluation'
        same "$dir/ProgramInputs.lean" "$here/ProgramInputs.lean" ||
            fail 'Regenerated ProgramInputs does not match'
        sha "$dir/ProgramInputs.lean" || fail 'Cannot hash regenerated ProgramInputs'
        same "$dir/ProgramEvaluation.lean" "$here/ProgramEvaluation.lean" ||
            fail 'Regenerated ProgramEvaluation does not match'
        sha "$dir/ProgramEvaluation.lean" || fail 'Cannot hash regenerated ProgramEvaluation'
    elif [[ "$name" == CompiledProbe ]]; then
        python3 -B "$here/prepare-literal.py" "$seen" "$dir/LinearCompileCalls.lean" ||
            fail 'Cannot link the extracted compiler to lowering'
        same "$dir/LinearCompileCalls.lean" "$here/LinearCompileCalls.lean" ||
            fail 'Regenerated LinearCompileCalls does not match'
        sha "$dir/LinearCompileCalls.lean" || fail 'Cannot hash regenerated LinearCompileCalls'
    elif [[ "$name" == CursorProbe || "$name" == ExponentProbe || "$name" == HostProbe ||
            "$name" == CountBinding || "$name" == CountList ||
            "$name" == ValidNameProbe || "$name" == ReadProbe || "$name" == ScanProbe ||
            "$name" == TriviaProbe || "$name" == PlainProbe || "$name" == ReferenceProbe ||
            "$name" == HeadProbe || "$name" == TailProbe || "$name" == ActionProbe ||
            "$name" == FlowProbe || "$name" == DeclaredProbe || "$name" == OptionsProbe ]]; then
        [[ -s "$dir/$name.lean" ]] || fail "Missing linker input for $name"
        if grep -E '(^|[[:space:]])(sorry|admit)([[:space:]]|$)' "$dir/$name.lean"; then
            fail "Incomplete linker input for $name"
        fi
        sha "$dir/$name.lean" || fail "Cannot hash linker input for $name"
    elif [[ "$name" == LiteralProbe || "$name" == AtomProbe || "$name" == WidthProbe || "$name" == LexerProbe ]]; then
        parts=("${name%Probe}Calls.lean")
        if [[ "$name" == LexerProbe ]]; then
            parts+=(PlainCalls.lean ReferenceCalls.lean ParserCalls.lean)
        fi
        for part in "${parts[@]}"; do
            python3 -B "$here/prepare-literal.py" "$seen" "$dir/$part" || fail "Cannot link $part"
            same "$dir/$part" "$here/$part" || fail "Regenerated $part does not match"
            sha "$dir/$part" || fail "Cannot hash regenerated $part"
        done
    elif [[ "$name" == RootCallerProbe ]]; then
        python3 "$here/check-root-calls.py" "$dir/$name.llbc" || fail "Unexpected root call paths in $name"
        python3 "$here/prepare-result-discriminant.py" "$dir/$name.llbc" || fail 'Unexpected root result tags'
        python3 -B "$here/link-root-callers.py" "$dir/RootCallerProbe.lean" "$raw/RootCallers.lean" ||
            fail 'Cannot link the square root and sample deviation callers'
        same "$raw/RootCallers.lean" "$here/RootCallers.lean" ||
            fail 'Regenerated RootCallers does not match'
        sha "$raw/RootCallers.lean" || fail 'Cannot hash regenerated RootCallers'
    elif [[ "$name" == MedianComparatorProbe ]]; then
        grep -F 'set as non-endable' "$dir/aeneas.log" >/dev/null ||
            fail 'Missing expected sort borrowing diagnostic'
        raw="$dir/generic"
        mkdir "$raw" || fail 'Cannot isolate the parametric sort'
        python3 -B "$here/prepare-median-sort.py" "$dir/$name.llbc" "$raw/$name.llbc" ||
            fail 'Cannot isolate sort element and comparator parameters'
        "$charon" pretty-print "$raw/$name.llbc" >"$raw/$name.pretty.txt" || fail 'Cannot print the prepared sort'
        translate 0 "$raw/aeneas.log" "$raw" "$raw/$name.llbc" "${flags[@]}" || {
            cat "$raw/aeneas.log" >&2; exit 1;
        }
        python3 "$here/drop-source-line-spans.py" "$raw/$name.lean" || fail 'Cannot drop the sort source line spans'
        python3 -B "$here/link-median-comparator.py" "$dir/$name.lean" "$dir/MedianComparator.lean" \
            "$raw/$name.lean" "$dir/MedianSortCalls.lean" || fail 'Cannot link the median comparator'
        same "$dir/MedianSortCalls.lean" "$here/MedianSortCalls.lean" || fail 'Regenerated median sort differs'
        sha "$dir/MedianSortCalls.lean" || fail 'Cannot hash regenerated median sort'
        same "$dir/MedianComparator.lean" "$here/MedianComparator.lean" ||
            fail 'Regenerated median comparator differs'
        sha "$dir/MedianComparator.lean" || fail 'Cannot hash regenerated median comparator'
    elif [[ "$name" == StoreSum ]]; then
        python3 "$here/link-store-sum.py" "$dir/StoreSum.lean" "$dir/SumStorage.lean" ||
            fail 'Cannot link the store_sum extraction'
        same "$dir/SumStorage.lean" "$here/SumStorage.lean" ||
            fail 'Regenerated SumStorage does not match'
        sha "$dir/SumStorage.lean" || fail 'Cannot hash regenerated SumStorage'
    elif [[ "$expected" == 0 ]]; then
        committed="$here/$name.lean"
        [[ "$name" != NormalizeExtract ]] || committed="$here/normalize-words-extracted.lean.in"
        same "$dir/$name.lean" "$committed" || fail "Regenerated $name does not match"
        sha "$dir/$name.lean" || fail "Cannot hash regenerated $name"
    else
        [[ ! -e "$dir/$name.lean" ]] || fail "Unexpected Lean model for $name"
        grep -F 'Dynamic trait types are not supported yet' "$dir/aeneas.log" >/dev/null || fail "Missing expected diagnostic for $name: Dynamic trait types are not supported yet"
        grep -F 'dyn core::error::Error' "$dir/$name.pretty.txt" >/dev/null &&
            grep -F 'feelite::outcome::RuntimeFailure' "$dir/aeneas.log" >/dev/null ||
            fail "Missing the dynamic error in RuntimeFailure for $name"
        if [[ "$name" == operate_binary ]]; then
            grep -F 'Continue to outer loops are not supported yet' "$dir/aeneas.log" >/dev/null || fail "Missing expected diagnostic for $name: Continue to outer loops are not supported yet"
        fi
    fi
)
ret=0
limit="$(getconf _NPROCESSORS_ONLN)" || fail 'Cannot count the processors'
names=() pids=() states=()
descendants() {
    local child
    for child in $(pgrep -P "$1"); do
        printf '%s\n' "$child"
        descendants "$child"
    done
}
trap 'for pid in $(jobs -pr); do kill "$pid" $(descendants "$pid") 2>/dev/null || :; done; exit 1' INT TERM
started() {
    local i
    for i in "${!names[@]}"; do
        [[ "${names[$i]}" != "$1" ]] || { printf '%s\n' "${pids[$i]}"; return 0; }
    done
    return 1
}
start_probe() {
    local need
    for need in $(needs "$1"); do
        started "$need" >/dev/null || fail "$1 reads $need, which must be started before it"
    done
    while (( $(jobs -pr | wc -l) >= limit )); do sleep 0.2; done
    probe "$@" >"$out/$1.out" 2>"$out/$1.err" &
    names+=("$1") pids+=("$!") states+=('')
}
queued=()
launch() {
    queued+=("$1")
    printf '%s\0' "$@" >"$work/$1.args" || fail "Cannot queue $1"
}
start_all() {
    local name need arg progress remaining="${#queued[@]}"
    local args=()
    while (( remaining )); do
        progress=0
        for name in "${queued[@]}"; do
            [[ -f "$work/$name.args" ]] || continue
            for need in $(needs "$name"); do
                started "$need" >/dev/null || continue 2
            done
            args=()
            while IFS= read -r -d '' arg; do args+=("$arg"); done <"$work/$name.args"
            start_probe "${args[@]}"
            rm "$work/$name.args"
            (( remaining -= 1 )) || :
            progress=1
        done
        (( progress )) || fail 'Unresolved probe dependency graph'
    done
}
finished() {
    local i
    for i in "${!names[@]}"; do
        [[ "${names[$i]}" == "$1" ]] || continue
        if [[ -z "${states[$i]}" ]]; then
            states[$i]=0
            wait "${pids[$i]}" || states[$i]=1
        fi
        return "${states[$i]}"
    done
    fail "No probe named $1 was started"
}
launch NumericOrder 0 feelite \
    --opaque crate::value::Entry \
    --opaque crate::eval::failure::EvaluationFailure \
    --opaque crate::eval::failure::type_error \
    --start-from crate::eval::eval_ordering \
    --opaque crate::eval::state::Evaluation \
    --opaque crate::outcome::RuntimeFailure \
    --opaque crate::eval::account_data \
    --opaque crate::eval::failure::_::from \
    --opaque crate::number::Number \
    --opaque crate::number::_::compare \
    --opaque crate::value::ValueLayout \
    --start-from crate::eval::builtin_collection_equal::scalar_identical \
    --include core::cmp::_::is_le \
    --include core::cmp::_::is_ge \
    --include core::cmp::_::is_lt \
    --include core::cmp::_::is_gt \
    --start-from crate::eval::builtin_collection_equal::check_operands
launch NumberProbe 0 feelite --start-from crate::number::Number::compare --include feelite_decnum
launch operate_binary 2 feelite --start-from crate::eval::operate_binary --include feelite_decnum
launch OperandProbe 0 feelite \
    --start-from crate::value::_::as_number \
    --start-from crate::syntax::ast::_::text \
    --start-from crate::eval::failure::type_error \
    --opaque crate::number::Number \
    --opaque crate::value::ValueLayout --opaque crate::value::Entry \
    --opaque crate::outcome::RuntimeFailure
launch ScalarProbe 0 feelite \
    --start-from crate::eval::builtin_scalar::evaluate \
    --no-dedup-serialized-ast \
    --opaque crate::value::Entry \
    --opaque crate::value::ValueLayout \
    --opaque crate::number::Number \
    --opaque crate::eval::builtin_scalar::fixed_division \
    --opaque crate::eval::builtin_scalar::parity \
    --opaque crate::eval::builtin_scalar::round \
    --opaque crate::eval::builtin_scalar::modulo \
    --opaque crate::eval::builtin_scalar::quantize_target \
    --opaque crate::number::_::absolute \
    --opaque crate::eval::builtin_scalar::issue \
    --opaque crate::eval::builtin_binding::check_numeric_arguments \
    --opaque crate::eval::numeric::integer_argument \
    --opaque crate::eval::failure::EvaluationFailure \
    --include feelite_decnum::DecimalScale \
    --include feelite_decnum::fixed_division::CompactDivisionKind \
    --include feelite_decnum::quantize::RoundingMode
launch eval_ordering 2 feelite --start-from crate::eval::eval_ordering --include feelite_decnum
launch DecnumIntegerProbe 0 feelite-decnum \
    --include 'core::bool::_::then_some' \
    --include core::option::_::map_or \
    --start-from crate::fixed_index::fixed_i64 \
    --start-from crate::fixed_index::integer_parity \
    --start-from crate::fixed_index::bounded_integer_endpoint \
    --opaque crate::div_word::div_word_in_place
launch NumberDomainProbe 0 feelite \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --include core::result::_::is_err \
    --include core::option::_::map_or \
    --include core::option::_::copied \
    --start-from crate::number::Number::from_exact \
    --start-from crate::number::decimal_text::classify_number \
    --include feelite_decnum \
    --opaque feelite_decnum::fixed_decimal_coefficient::coefficient_into_decimal \
    --start-from crate::number::Number::to_decimal_text \
    --start-from crate::number::Number::from_i64 \
    --start-from crate::number::Number::from_u64 \
    --start-from crate::number::Number::from_fixed \
    --start-from crate::number::Number::from_parsed_literal \
    --start-from crate::number::Number::negated \
    --start-from crate::number::Number::absolute \
    --opaque feelite_decnum::div_word::div_word \
    --opaque feelite_decnum::div_word::div_word_in_place \
    --start-from crate::number::literal::DecimalDigits::into_number \
    --start-from crate::eval::numeric::fixed_stored_operation \
    --start-from crate::eval::builtin_scalar::fixed_division \
    --start-from crate::eval::builtin_scalar::modulo \
    --start-from crate::eval::builtin_scalar::round \
    --start-from crate::eval::builtin_scalar::parity \
    --start-from crate::number::Number::compare \
    --start-from crate::eval::numeric::integer_power_exponent \
    --start-from crate::eval::iteration_endpoint \
    --opaque crate::outcome::RuntimeFailure \
    --start-from crate::eval::numeric::arithmetic \
    --start-from crate::eval::builtin_scalar::quantize_target \
    --start-from crate::eval::numeric::prepare_power \
    --start-from crate::eval::numeric::finish_integer_power \
    --opaque feelite_decnum::rounded_power::fixed_integer_power_stage \
    --start-from crate::eval::numeric::division_kind \
    --start-from crate::diagnostic::Diagnostic::at_source \
    --include core::option::_::clone
number_repr_args=(
    --include crate::number::Number --include crate::number::Repr
    --include crate::number::NarrowNumber --include crate::number::NarrowFlags
    --include crate::number::WideNumber
)
launch StringProbe 0 feelite \
    --no-dedup-serialized-ast --opaque crate \
    --start-from crate::eval::finish_conversion --include crate::eval::finish_conversion \
    --include crate::syntax::ast::Conversion --include crate::syntax::ast::ScalarConversion --include crate::syntax::ast::_::text \
    --include crate::eval::conversion::render_string --include crate::eval::conversion::StringRendering --include crate::eval::conversion::RenderStep \
    --include crate::eval::conversion::_::advance --include crate::eval::conversion::_::write --include crate::eval::state::memory_diagnostic \
    --include crate::eval::state::_::string --include crate::eval::reserve_string_append \
    --include crate::eval::conversion::function_string_error --include crate::eval::failure::EvaluationFailure --include crate::eval::failure::arity_error \
    --include crate::number::render_segments::fits_output --include crate::value::_::is_null --include crate::value::_::layout \
    --include crate::value::_::scalar --include crate::value::_::as_slice \
    --include crate::value::_::numeric_domain \
    --include crate::value::Value --include crate::value::FunctionValue --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::value::ValueLayout --include crate::value::LayoutUse --include crate::value::Entry --include crate::value::Kinds \
    "${number_repr_args[@]}" --include crate::number::render_segments::DigitDomain \
    --include feelite_decnum::fixed_exact::normalized::FixedExactDecimal --include crate::number::decimal_text::PlainDecimal \
    --include crate::number::_::render_checked_digits --include crate::number::_::public_domain --include crate::number::decimal_text::_::as_bytes \
    --include crate::number::decimal_text::_::as_str \
    --include crate::number::LOGICAL_NUMBER_BYTES \
    --include crate::diagnostic::Span \
    --include crate::eval::publication::validate --include crate::eval::failure::semantic_stop --include crate::eval::failure::type_error \
    --include crate::eval::numeric::NUMERIC_CAUSE --include crate::number::_::diagnostic_fields --include crate::number::NUMERIC_RANGE_MESSAGE \
    --include crate::value::_::EMPTY --include crate::value::_::ATOM_BYTES \
    --include crate::diagnostic::Diagnostic --include crate::diagnostic::_::new --include crate::diagnostic::_::at_operation --include crate::diagnostic::_::with_cause \
    --start-from crate::eval::builtin_list::count --include crate::eval::builtin_list::count \
    --include crate::eval::content_units --include crate::eval::contents --include crate::eval::data_units
launch JsonProbe 0 feelite \
    --no-dedup-serialized-ast --opaque crate \
    --start-from crate::value::Value::to_json --start-from crate::value::Value::to_tagged_json \
    --include crate::json_interchange \
    --include crate::number::render_segments::fits_output \
    --include crate::json_wire::Format --include crate::json_wire::WireError --include crate::json_wire::VERSION \
    --include crate::json_wire::Writer --include crate::json_wire::_::new --include crate::json_wire::_::put \
    --include crate::json_wire::_::finish --include crate::json_wire::_::quoted_decimal --include crate::json_wire::_::quoted \
    --include crate::json_wire::_::eq --include crate::json_wire::_::len \
    --include crate::number::literal::DECIMAL_CAUSE --include crate::number::_::diagnostic_fields --include crate::number::NUMERIC_RANGE_MESSAGE \
    --include crate::value::_::layout --include core::result::_::map_err \
    --include crate::value::_::scalar --include crate::value::_::as_slice \
    --include crate::value::Value --include crate::value::FunctionValue --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::value::ValueLayout --include crate::value::LayoutUse --include crate::value::Entry --include crate::value::Kinds \
    "${number_repr_args[@]}" --include crate::number::render_segments::DigitDomain \
    --include feelite_decnum::fixed_exact::normalized::FixedExactDecimal --include crate::number::decimal_text::PlainDecimal \
    --include crate::number::_::render_checked_digits --include crate::number::_::public_domain --include crate::number::decimal_text::_::as_bytes \
    --include crate::number::decimal_text::render_number \
    --include crate::number::LOGICAL_NUMBER_BYTES \
    --include crate::diagnostic::Span \
    --include crate::value::_::EMPTY --include crate::value::_::ATOM_BYTES \
    --include crate::diagnostic::Diagnostic --include crate::diagnostic::_::new --include crate::diagnostic::_::at_operation --include crate::diagnostic::_::with_cause
launch IntegerValueProbe 0 feelite \
    --no-dedup-serialized-ast --opaque crate \
    --start-from crate::value --include crate::value --exclude crate::value::_ \
    --include 'crate::value::{core::convert::From<crate::value::Value, i64>}' --include 'crate::value::{core::convert::From<crate::value::Value, i64>}::from' \
    --start-from crate::eval::builtin_list::count --include crate::eval::builtin_list::count \
    --include crate::number::_::from_i64 --include crate::number::_::from_u64 \
    --include feelite_decnum::fixed_exact::normalized::_::from_i64 --include feelite_decnum::fixed_exact::normalized::_::from_u64 \
    --include crate::value::Value --include crate::value::FunctionValue --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::number::Number --include crate::number::render_segments::DigitDomain \
    --include feelite_decnum::fixed_exact::normalized::FixedExactDecimal --opaque crate::value::Entry --opaque crate::value::ValueLayout \
    --include feelite_decnum::fixed_exact::normalized::_::from_parts --include feelite_decnum::_::is_zero
launch ModuloProbe 0 feelite-decnum \
    --include 'core::convert::num::{core::convert::From<i128, u32>}::from' \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --include 'core::convert::num::{core::convert::From<i64, u32>}::from' \
    --include 'core::num::_::abs_diff' \
    --include 'core::cmp::impls::{impl core::cmp::Ord for &_}::cmp' \
    --include core::option::_::map_or \
    --start-from crate::fixed_modulo::decimal_modulo \
    --opaque crate::div_word::div_word \
    --opaque crate::div_word::div_word_in_place
division_probe_args=(
    --include core::mem::take
    --include 'core::convert::num::{core::convert::From<i32, u8>}::from'
    --include 'core::option::_::and_then'
    --include 'core::option::_::branch'
    --include 'core::cmp::impls::{impl core::cmp::Ord for &_}::cmp'
    --include core::num::error::TryFromIntError
    --include core::num::error::IntErrorKind
    --include 'core::convert::num::_::try_from'
    --include 'core::convert::num::{core::convert::From<i128, u32>}::from'
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from'
    --include core::option::_::map_or
    --start-from crate::fixed_division::wide::divide_fixed
    --start-from crate::fixed_exact::product::split_factors
    --start-from crate::fixed_sqrt::restoring_root_into
    --start-from crate::fixed_division::mean_quotient::decimal_digit_words
    --start-from crate::fixed_division::mean_quotient::append_stream_digit
    --start-from crate::fixed_exp_log::GRID_DIGITS
    --start-from crate::fixed_exp_log::GRID
    --start-from crate::fixed_exp_log::LN2
    --start-from crate::fixed_exp_log::LN10
    --start-from crate::fixed_exp_log::LOG_TERMS
    --start-from crate::fixed_exp_log::EXP_TERMS
    --start-from crate::fixed_exp_log::interval_const
    --opaque crate::div_word::div_word
    --opaque crate::div_word::div_word_in_place
    --start-from crate::fixed_exp_log::interval_coefficient
    --start-from crate::fixed_exp_log::scaled_input
    --start-from crate::fixed_exp_log::decimal_exp
    --start-from crate::fixed_sqrt::store_scaled_root
    --start-from crate::wide::mean::limb_workspace::scale_into
    --start-from crate::wide::mean::decimal_alignment_steps
    --start-from crate::wide::mean::right_alignment
    --start-from crate::wide::mean::add_aligned_to
    --opaque crate::wide::mean::limb_workspace::add_to
    --start-from crate::wide::mean::limb_workspace::signed_order
    --start-from crate::decimal_discard::Discard::midpoint
    --start-from crate::fixed_exp_log::decimal_log
    --start-from crate::wide::borrow_fixed_wide
    --start-from crate::wide::WideRead::signed_words
    --start-from crate::wide::Wide::read
    --start-from crate::wide::WideRead::coefficient_words
    --start-from crate::wide::Wide::coefficient_words
    --start-from crate::fixed_exact::normalized::separated_fixed_sum_cannot_fit
    --start-from crate::wide::Wide::exponent
)
limb_digits_args=("${division_probe_args[@]}")
division_probe_args+=(--opaque crate::decimal_limb::_::digits)
launch DivisionProbe 0 feelite-decnum "${division_probe_args[@]}" \
    --start-from crate::quantize::quantize_fixed
launch SignedAddProbe 1 feelite-decnum --no-dedup-serialized-ast \
    --start-from crate::wide::mean::limb_workspace::add_to \
    --include core::iter::adapters::map::Map \
    --include core::iter::adapters::enumerate::Enumerate \
    --include core::option::_::map_or \
    --include 'core::cmp::impls::{impl core::cmp::Ord for &_}::cmp'
launch OrderedProbe 1 feelite-decnum --no-dedup-serialized-ast \
    --start-from crate::wide::mean::limb_workspace::combine_ordered \
    --include core::iter::adapters::map::Map \
    --include core::iter::adapters::enumerate::Enumerate \
    --include core::option::_::map_or \
    --include core::iter::adapters::zip::Zip
launch PowerMultiplyProbe 0 feelite-decnum \
    --start-from crate::rounded_power::multiply_prefix
launch BoundIncrementProbe 0 feelite-decnum \
    --start-from crate::rounded_power::Bound::increment
launch ExactArithmeticProbe 0 feelite-decnum \
    --include 'core::convert::num::_::try_from' \
    --include core::num::error::TryFromIntError \
    --include core::num::error::IntErrorKind \
    --include 'core::convert::num::{core::convert::From<i128, u32>}::from' \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --include 'core::num::_::unsigned_abs' \
    --include core::option::_::map_or \
    --start-from crate::fixed_exact::normalized::exact_arithmetic \
    --opaque crate::div_word::div_word \
    --opaque crate::div_word::div_word_in_place
launch NormalizeExtract 0 feelite-decnum \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --start-from crate::fixed_exact::normalized::normalize_words \
    --start-from crate::Uint256::remove_decimal_padding \
    --opaque crate::div_word::div_word \
    --opaque crate::div_word::div_word_in_place
mean_finish_args=(
    --no-dedup-serialized-ast
    --include core::option::_::map_or
    --include 'core::ops::bit::_::bitand'
    --opaque crate::div_word::div_word_in_place
    --opaque crate::div_word::div_word
    --include core::num::error::TryFromIntError
    --include core::num::error::IntErrorKind
    --include 'core::convert::num::_::try_from'
    --include 'core::convert::num::{core::convert::From<i128, u32>}::from'
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from'
)
launch MeanCalculate 0 feelite-decnum "${mean_finish_args[@]}" "${division_probe_args[@]}" \
    --start-from crate::fixed_division::mean_quotient::calculate
launch ProductCallees 0 feelite-decnum --no-dedup-serialized-ast \
    --start-from crate::fixed_exact::product::fixed_product \
    --include core::num::error::TryFromIntError \
    --include core::num::error::IntErrorKind \
    --include 'core::convert::num::_::try_from' \
    --include 'core::convert::num::{core::convert::From<i128, u32>}::from' \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --include core::option::_::map_or \
    --opaque crate::div_word::div_word \
    --opaque crate::div_word::div_word_in_place
launch PowerEndpointProbe 1 feelite-decnum \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --start-from crate::rounded_power::_::quantize \
    --opaque crate::radix_carry::combine_equal_width \
    --no-dedup-serialized-ast \
    --start-from crate::rounded_power::convert_bracket \
    --opaque crate::div_word::div_word \
    --opaque crate::div_word::div_word_in_place
launch BlockWriterProbe 0 feelite-decnum \
    --start-from crate::fixed_decimal_coefficient::coefficient_into_decimal \
    --include core::option::_::map_or \
    --opaque crate::div_word::div_word_in_place --no-dedup-serialized-ast
launch PowerDigitsProbe 1 feelite-decnum \
    --start-from crate::rounded_power::_::from_nonzero_words \
    --opaque crate::fixed_decimal_coefficient::coefficient_into_decimal \
    --no-dedup-serialized-ast
launch PowerSubtractProbe 1 feelite-decnum \
    --start-from crate::rounded_power::subtract_residue \
    --opaque crate::rounded_power::residue_order \
    --no-dedup-serialized-ast
launch PowerReciprocalProbe 1 feelite-decnum \
    --start-from crate::rounded_power::reciprocal_endpoint \
    --opaque crate::radix_carry::combine_equal_width \
    --opaque crate::rounded_power::subtract_residue \
    --no-dedup-serialized-ast
launch PowerAssignProbe 1 feelite-decnum \
    --start-from crate::rounded_power::_::multiply_assign \
    --opaque crate::rounded_power::multiply_prefix \
    --opaque crate::rounded_power::_::increment \
    --no-dedup-serialized-ast
launch PowerStageProbe 0 feelite-decnum \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --start-from crate::rounded_power::fixed_integer_power_stage \
    --start-from crate::rounded_power::rounded_bracket \
    --opaque crate::rounded_power::_::multiply_assign \
    --opaque crate::rounded_power::_::quantize \
    --opaque crate::rounded_power::_::from_nonzero_words \
    --opaque crate::div_word::div_word \
    --opaque crate::div_word::div_word_in_place \
    --opaque crate::rounded_power::reciprocal_endpoint \
    --opaque crate::rounded_power::convert_bracket
launch PowerCallees 1 feelite-decnum \
    --start-from crate::rounded_power::_::quantize \
    --start-from crate::rounded_power::reciprocal_endpoint \
    --opaque crate::radix_carry::combine_equal_width
launch PowerWriterProbe 1 feelite-decnum \
    --start-from crate::fixed_decimal_coefficient::coefficient_into_decimal \
    --include core::option::_::map_or
launch SeparateDivisionProbe 1 feelite-decnum \
    --start-from crate::div_word::div_word --no-dedup-serialized-ast
launch QuantizeProbe 1 feelite-decnum \
    --include core::option::_::map_or \
    --start-from crate::quantize::quantize_fixed \
    --start-from crate::fixed_exact::normalized::ExactDecimalRef::from_wide \
    --opaque crate::div_word::div_word_in_place
launch WordDivisionDigitExtract 1 feelite-decnum \
    --start-from crate::div_word::div_word_in_place \
    --start-from crate::div_word::divide_limb --no-dedup-serialized-ast
launch PowerPrecisionProbe 0 feelite-decnum \
    --start-from crate::rounded_power::_::doubled \
    --start-from crate::rounded_power::_::INITIAL
launch PowerDriverCallees 0 feelite \
    --start-from crate::eval::wide_work_units \
    --start-from 'crate::eval::numeric::_::stage_bound' \
    --start-from 'feelite_decnum::rounded_power::_::doubled' \
    --include feelite_decnum \
    --opaque feelite_decnum::fixed_decimal_coefficient::coefficient_into_decimal
launch MeanDivisorProbe 0 feelite --opaque crate \
    --start-from 'core::num::nonzero::_::MIN' \
    --include 'core::num::nonzero::_::MIN'
launch SampleRatio 0 feelite-decnum \
    --start-from crate::fixed_sqrt::sample_ratio::sample_ratio \
    --start-from crate::fixed_sqrt::decimal_sqrt \
    --start-from crate::fixed_sqrt::NonnegativeRadicand::new \
    --start-from crate::fixed_sqrt::NonnegativeRadicand::without_padding "${division_probe_args[@]}" \
    --include 'core::num::nonzero::_::MIN' \
    --include 'core::cmp::impls::_::cmp' \
    --opaque 'core::cmp::impls::{core::cmp::Ord<i8>}::cmp' \
    --opaque 'core::cmp::impls::{core::cmp::Ord<u64>}::cmp' \
    --opaque 'core::cmp::impls::{core::cmp::Ord<u128>}::cmp' \
    --opaque 'core::cmp::impls::{core::cmp::Ord<usize>}::cmp' \
    --include 'core::convert::num::{core::convert::From<i32, u8>}::from' \
    --include 'core::convert::num::{core::convert::From<i128, u32>}::from' \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --include 'core::convert::num::_::try_from' \
    --include 'core::option::_::and_then' \
    --include 'core::option::_::branch'
launch MedianComparatorProbe 1 feelite --no-dedup-serialized-ast \
    --start-from crate::eval::builtin_aggregate::aggregate_sort::sort
launch RootCallerProbe 1 feelite --no-dedup-serialized-ast \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --include core::result::_::is_err \
    --start-from crate::eval::builtin_transcendental::sqrt \
    --start-from crate::eval::builtin_aggregate::stddev \
    --include core::result::_::map_err \
    --include feelite_decnum \
    --opaque feelite_decnum::fixed_sqrt::decimal_sqrt \
    --opaque feelite_decnum::fixed_sqrt::sample_ratio::sample_ratio \
    --opaque feelite_decnum::fixed_decimal_coefficient::coefficient_into_decimal \
    --opaque feelite_decnum::div_word::div_word \
    --opaque feelite_decnum::div_word::div_word_in_place \
    --opaque crate::value::ValueLayout \
    --opaque crate::value::Entry \
    --opaque crate::eval::failure::EvaluationFailure \
    --opaque crate::eval::numeric::range_overflow \
    --start-from crate::eval::builtin_aggregate::variance::Plan::calculate \
    --opaque feelite_decnum::wide::mean::limb_workspace::combine_ordered \
    --opaque feelite_decnum::wide::mean::limb_workspace::signed_order \
    --opaque feelite_decnum::wide::mean::limb_workspace::scale_into \
    --opaque feelite_decnum::fixed_exact::normalized::mul_active \
    --opaque feelite_decnum::payload::integer_words \
    --opaque feelite_decnum::wide::mean::exponent_gap \
    --start-from crate::eval::builtin_aggregate::median_pair \
    --start-from crate::eval::builtin_aggregate::prepare_terms
launch DecimalScaleProbe 0 feelite-decnum \
    --start-from 'crate::_::DEFAULT' \
    --start-from crate::DecimalScale::new \
    --start-from crate::DecimalScale::get \
    --include 'core::convert::num::{core::convert::From<i32, u8>}::from'
launch OperationBudgetProbe 0 feelite --no-dedup-serialized-ast \
    --start-from 'crate::eval::state::_::with_context' \
    --opaque 'crate::slot_map::SlotHasher' \
    --opaque 'crate::evaluation_context::EvaluationContext' \
    --opaque 'crate::host_callbacks::ValidHostFunction' \
    --opaque 'crate::value::Value' \
    --opaque 'crate::environment::DivisionMode' \
    --opaque 'crate::environment::_::default' \
    --opaque 'crate::diagnostic::Diagnostic' \
    --start-from 'crate::eval::state::_::spend_data' \
    --opaque 'crate::evaluation_context::_::is_cancelled' \
    --opaque 'crate::outcome::_::from' \
    --opaque 'crate::diagnostic::_::new' \
    --opaque 'crate::diagnostic::_::at_operation' \
    --start-from 'crate::environment::_::from_declarations_with_division' \
    --include feelite_decnum::DecimalScale \
    --include 'feelite_decnum::DecimalScale::new' \
    --opaque 'crate::environment::_::from_declarations' \
    --opaque 'crate::host_shapes::Declaration' \
    --opaque 'crate::host_shapes::Shape' \
    --start-from crate::eval::account_data
launch LimbDigitsProbe 0 feelite-decnum "${limb_digits_args[@]}" \
    --start-from crate::quantize::quantize_fixed
launch BandSplitProbe 1 feelite --start-from crate::eval::builtin_aggregate::expanded_sum \
    --opaque crate::eval::builtin_aggregate::fold_band \
    --opaque crate::eval::builtin_aggregate::merge \
    --include feelite_decnum::wide::mean::exponent_gap \
    --include feelite_decnum::fixed_exact::normalized::FixedExactDecimal \
    --include feelite_decnum::wide::Wide \
    --no-dedup-serialized-ast
launch FoldBandProbe 0 feelite --start-from crate::eval::builtin_aggregate::fold_band \
    --opaque feelite_decnum::wide::mean::add_aligned_to \
    --opaque feelite_decnum::wide::mean::right_alignment \
    --opaque feelite_decnum::wide::mean::limb_workspace::scale_into \
    --include 'feelite_decnum::wide::{core::default::Default<feelite_decnum::wide::Wide>}::default' \
    --include feelite_decnum::wide::Wide
launch PrepareInputProbe 0 feelite --start-from crate::environment::_::prepare_input \
    --start-from crate::environment::PreparedInput::set \
    --opaque 'crate::slot_map::SlotHasher' \
    --opaque 'crate::slot_map::{impl core::hash::Hasher for crate::slot_map::SlotHasher}' \
    --opaque 'crate::slot_map::{impl core::default::Default for crate::slot_map::SlotHasher}' \
    --start-from crate::environment::check_binding_size \
    --opaque crate::host_shapes::Shape \
    --opaque crate::host_callbacks::ValidHostFunction \
    --opaque crate::host_shapes::_::plan_match \
    --opaque crate::host_shapes::_::matches \
    --include feelite_decnum
launch SlotHasherProbe 0 feelite \
    --start-from '{impl core::default::Default for crate::slot_map::SlotHasher}' \
    --start-from '{impl core::hash::Hasher for crate::slot_map::SlotHasher}'
launch IterationProbe 0 feelite --start-from crate::eval::source_eval::Iteration::next \
    --include core::option::_::transpose \
    --start-from crate::eval::source_eval::open_iteration \
    --opaque crate::iteration::_::next \
    --opaque crate::iteration::ListCursor \
    --opaque crate::value::_::clone \
    --opaque crate::eval::linear::_::text \
    --opaque crate::outcome::RuntimeFailure \
    --opaque feelite_decnum::fixed_index::bounded_integer_endpoint \
    --opaque crate::eval::failure::type_error \
    --opaque crate::iteration::_::list \
    --include feelite_decnum
launch TextPredicateProbe 0 feelite --no-dedup-serialized-ast \
    --start-from crate::syntax::names::identifier
launch TranscendentalCallerProbe 0 feelite --no-dedup-serialized-ast \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --start-from crate::eval::builtin_transcendental::evaluate \
    --include core::result::_::map_err \
    --include core::result::_::map \
    --opaque feelite_decnum::div_word::div_word \
    --opaque feelite_decnum::div_word::div_word_in_place \
    --include feelite_decnum \
    --opaque feelite_decnum::fixed_sqrt::decimal_sqrt \
    --opaque feelite_decnum::fixed_exp_log::decimal_exp \
    --opaque feelite_decnum::fixed_exp_log::decimal_log \
    --opaque crate::eval::builtin_binding::check_numeric_arguments \
    --opaque crate::eval::numeric::store \
    --opaque crate::value::ValueLayout \
    --opaque crate::value::Entry \
    --opaque crate::outcome::RuntimeFailure
launch VariancePrepareProbe 0 feelite --no-dedup-serialized-ast \
    --include 'core::convert::num::{core::convert::From<i128, u64>}::from' \
    --start-from crate::eval::builtin_aggregate::variance::Plan::prepare \
    --include feelite_decnum \
    --opaque feelite_decnum::div_word::div_word \
    --opaque feelite_decnum::div_word::div_word_in_place \
    --opaque feelite_decnum::payload::integer_words \
    --opaque feelite_decnum::wide::mean::exponent_gap
binary_args=(
    --start-from crate::eval::operate_binary
    --opaque 'crate::slot_map::SlotHasher'
    --no-dedup-serialized-ast
    --opaque crate::value::ValueLayout
    --opaque crate::value::Entry
    --opaque crate::number::Number
    --opaque crate::evaluation_context::EvaluationContext
    --opaque crate::host_callbacks::ValidHostFunction
    --opaque crate::environment::DivisionMode
    --opaque crate::eval::builtin_collection_equal::check_operands
    --opaque crate::eval::builtin_collection_equal::compare_expression
    --opaque crate::eval::content_units
    --opaque crate::eval::eval_ordering
    --opaque crate::eval::numeric::arithmetic
    --opaque crate::eval::numeric::division_kind
    --opaque crate::eval::numeric::prepare_power
    --opaque crate::eval::numeric::finish_integer_power
    --opaque crate::eval::numeric::_::stage_bound
    --opaque crate::eval::numeric::PowerOperands
    --include feelite_decnum::DecimalScale
    --include feelite_decnum::rounded_power::PowerPrecision
    --opaque crate::eval::failure::type_error
    --opaque crate::diagnostic::Diagnostic
    --opaque crate::diagnostic::_::new
    --opaque crate::diagnostic::_::at_operation
    --opaque crate::evaluation_context::_::is_cancelled
)
launch PublicationProbe 0 feelite \
    --start-from crate::eval::publication::validate --no-dedup-serialized-ast \
    --opaque crate::value::Entry --opaque crate::outcome::RuntimeFailure \
    --opaque crate::value::_::layout \
    --opaque feelite_decnum::fixed_exact::normalized::FixedExactDecimal
launch FailureConversions 0 feelite "${binary_args[@]}"
launch BinaryProbe 0 feelite "${binary_args[@]}" \
    --opaque crate::eval::state::_::spend_data \
    --opaque crate::outcome::RuntimeFailure \
    --opaque crate::eval::failure::_::from \
    --opaque crate::eval::failure::EvaluationFailure
launch EqualityProbe 0 feelite \
    --start-from crate::eval::builtin_collection_equal::compare_expression --no-dedup-serialized-ast \
    --opaque crate::number::Number \
    --opaque crate::number::_::compare \
    --opaque crate::value::ValueLayout \
    --opaque crate::eval::failure::type_error \
    --opaque crate::outcome::RuntimeFailure \
    --opaque crate::value::Entry \
    --opaque crate::eval::builtin_collection_equal::first_child \
    --opaque crate::eval::builtin_collection_equal::match_context_keys
launch OutcomeProbe 0 feelite \
    --start-from crate::eval::semantic_outcome \
    --start-from crate::syntax::ast::Expr \
    --start-from crate::syntax::ast::ParsedTree \
    --start-from crate::eval::iteration_operation \
    --opaque crate::value::ValueLayout \
    --opaque crate::value::Entry \
    --opaque crate::number::Number \
    --opaque crate::diagnostic::Diagnostic \
    --opaque crate::syntax::ast::ContextEntry \
    --opaque crate::syntax::ast::SourceType \
    --opaque crate::eval::iteration_operation \
    --no-dedup-serialized-ast \
    --start-from crate::outcome::EvaluationOutcome::into_value_result \
    --include core::option::_::map_or \
    --include 'core::result::Result::Err' \
    --include 'core::result::Result::_::call_once'
launch OutcomeExecution 1 feelite \
    --start-from crate::eval::evaluate_host_aware --no-dedup-serialized-ast --opaque crate \
    --include crate::number::WideSlots --include crate::number::_::default \
    --include crate::eval::evaluate_host_aware --include crate::eval::semantic_outcome \
    --include crate::eval::state::Evaluation \
    --include crate::eval::state::_::start \
    --include crate::eval::linear::LinearProgram --include crate::eval::linear::Site \
    --include crate::eval::linear::Operation --include crate::eval::linear::_::text \
    --include crate::eval::linear::Instr --include crate::eval::linear::Outlined --include crate::eval::linear::Operand \
    --include crate::eval::linear::Key \
    --include crate::eval::linear::Target --include crate::eval::linear::CallSite \
    --include crate::eval::linear::Function --include crate::eval::linear::SelectionSite \
    --include crate::eval::linear::FilterSite --include crate::eval::linear::IterationSite \
    --include crate::eval::linear::RowNameSite --include crate::eval::linear::RowMiss \
    --include crate::environment::Environment --include crate::environment::PreparedInputData \
    --include crate::environment::DivisionMode --include crate::environment::EvaluationLimits \
    --include crate::environment::_::default --include crate::environment::_::_::call_once \
    --start-from '{impl core::default::Default for crate::environment::DivisionMode}' \
    --include crate::value::Value --include crate::value::Collection \
    --include crate::value::CollectionBacking --include crate::value::FunctionValue \
    --include crate::diagnostic::Span --include crate::outcome::EvaluationOutcome \
    --include crate::outcome::RuntimeFailure --include crate::outcome::_::from \
    --include crate::eval::failure::EvaluationFailure \
    --include core::result::_::and_then --include core::option::_::map_or \
    --include core::option::_::map --include core::option::_::map_or_else
launch HostProbe 0 feelite \
    --start-from crate::eval::eval_host --no-dedup-serialized-ast \
    --opaque 'crate::slot_map::SlotHasher' \
    --opaque 'crate::slot_map::{impl core::hash::Hasher for crate::slot_map::SlotHasher}' \
    --opaque 'crate::slot_map::{impl core::default::Default for crate::slot_map::SlotHasher}' \
    --opaque crate::value::ValueLayout --opaque crate::value::Entry \
    --opaque crate::host_callbacks::ValidHostFunction --opaque crate::outcome::RuntimeFailure \
    --opaque crate::evaluation_context::EvaluationContext --opaque crate::environment::DivisionMode \
    --include feelite_decnum::DecimalScale \
    --include core::option::_::and_then --include core::option::_::cloned --include core::option::_::ok_or_else
launch ScalarBinding 0 feelite \
    --start-from crate::eval::builtin_binding::check_numeric_arguments \
    --no-dedup-serialized-ast \
    --opaque crate \
    --include crate::eval::builtin_binding::check_numeric_arguments \
    --include crate::eval::builtin_binding::match_candidates \
    --include crate::eval::builtin_binding::conforms \
    --opaque 'crate::eval::builtin_binding::conforms::_::call_once' \
    --include crate::eval::builtin_binding::check_match \
    --include crate::eval::builtin_binding::NumericArity \
    --include crate::eval::builtin_binding::ArgumentMatch \
    --include crate::syntax::forms::Formal \
    --include crate::syntax::forms::Element \
    --include crate::value::Value \
    --include crate::diagnostic::Span \
    --include crate::eval::failure::EvaluationFailure
launch CountBinding 0 feelite \
    --start-from crate::eval::builtin_binding::check_collection_arguments \
    --no-dedup-serialized-ast --opaque crate \
    --include crate::eval::builtin_binding::check_collection_arguments \
    --include crate::eval::builtin_binding::collection_contract \
    --include crate::eval::builtin_binding::CollectionContract \
    --include crate::eval::builtin_binding::match_candidates \
    --include crate::eval::builtin_binding::conforms \
    --include crate::eval::builtin_binding::check_match \
    --include crate::eval::builtin_binding::ArgumentMatch \
    --include crate::eval::builtin_binding::_::kind \
    --include crate::syntax::forms::collection_forms \
    --include crate::syntax::forms::Form \
    --include crate::syntax::forms::Formal \
    --include crate::syntax::forms::Element \
    --include crate::syntax::names::CollectionBuiltin \
    --include crate::syntax::names::ListBuiltin \
    --include crate::syntax::names::BulkListBuiltin \
    --include crate::eval::BuiltinArguments \
    --include crate::value::Kinds \
    --include crate::value::Value \
    --include crate::value::ValueKind \
    --include crate::diagnostic::Span \
    --include crate::eval::failure::EvaluationFailure \
    --opaque crate::eval::builtin_binding::conforms::_::call_once \
    --include crate::syntax::names::StringBuiltin \
    --include crate::syntax::names::ContextBuiltin \
    --include crate::syntax::names::RegexBuiltin \
    --include crate::syntax::names::RelationBuiltin \
    --include crate::syntax::names::CollectionRelation
launch CountList 0 feelite \
    --start-from crate::eval::builtin_list::evaluate \
    --no-dedup-serialized-ast --opaque crate \
    --include crate::eval::builtin_list::evaluate \
    --include crate::value::Value \
    --include crate::value::Collection \
    --include crate::value::_::as_slice \
    --include crate::syntax::names::ListBuiltin \
    --include crate::diagnostic::Span \
    --include crate::eval::failure::EvaluationFailure \
    --include crate::value::CollectionBacking \
    --include crate::value::_::_::call_once
linear_args=(
    --start-from crate::eval::source_eval::evaluate \
    --start-from crate::eval::linear::_::lower \
    --start-from crate::eval::source_eval::open_iteration \
    --no-dedup-serialized-ast --opaque crate \
    --include crate::eval::source_eval --include crate::eval::linear \
    --include crate::eval::eval_builtin_values --include crate::eval::BuiltinArguments \
    --include core::slice::_::_::call_once --include core::option::_::map_or --include core::option::_::transpose \
    --include crate::eval::ReadScope --include crate::eval::Rows \
    --include crate::eval::builtin_binding::IntegerSlots --include crate::syntax::names \
    --include crate::syntax::ast --opaque crate::syntax::ast::ContextEntry \
    --include crate::value::Value --include crate::value::FunctionValue \
    --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::value::Entry --include crate::value::Kinds --include crate::value::ValueKind \
    --include crate::value::_::clone \
    --include crate::value::_::kind --include crate::value::_::of --include crate::value::_::union \
    --include crate::diagnostic::Span --include crate::diagnostic::Diagnostic \
    --include crate::eval::failure::EvaluationFailure --include crate::outcome::RuntimeFailure \
    --include crate::eval::failure::subset_stop --opaque crate::eval::failure::_::from \
    --include crate::eval::state::Evaluation --include crate::eval::state::StepBudget \
    --include crate::eval::state::StepRefusal --include crate::eval::state::_::spend_step \
    --include crate::eval::state::_::new \
    "${number_repr_args[@]}" --include crate::number::_::clone \
    --include crate::number::render_segments::DigitDomain \
    --include crate::number::render_segments::_::clone \
    --include feelite_decnum::DecimalScale \
    --include feelite_decnum::fixed_exact::normalized::FixedExactDecimal \
    --include feelite_decnum::fixed_exact::normalized::_::clone \
    --include crate::logic_truth --include crate::eval::builtin_collection::ListBuilder \
    --include crate::iteration \
    --opaque crate::eval::source_eval::_::place_named \
    --opaque crate::iteration::iteration_output::_::push_entry \
    --opaque crate::iteration::iteration_output::_::check_value \
    --opaque crate::eval::source_eval::read_row_name \
    --opaque crate::eval::lookup_context \
    --opaque crate::eval::source_eval::invoke_host \
    --opaque crate::eval::source_eval::check_arity \
    --opaque crate::eval::source_eval::filter_item_kept \
    --opaque crate::eval::source_eval::_::retain
)
linear_opaque_index=(
    --opaque crate::eval::source_eval::filter_receiver
    --opaque crate::eval::source_eval::finish_filter_index
)
launch LinearProbe 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}" --opaque crate::syntax::ast::SourceType
launch LinearExact 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}"
launch LinearOrdering 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}"
launch LinearArithmetic 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}" \
    --include crate::eval::finish_negate
launch LinearDecimal 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}"
launch LinearScalar 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}" \
    --include crate::value::_::EMPTY
launch LinearCount 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}" \
    --include crate::value::_::EMPTY
launch LinearAggregate 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}" \
    --include crate::value::_::EMPTY
launch LinearString 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}"
linear_named_args=("${linear_args[@]}")
for index in "${!linear_named_args[@]}"; do
    if [[ "${linear_named_args[index]}" == crate::eval::source_eval::_::place_named ]]; then
        [[ "${linear_named_args[index-1]}" == --opaque ]] || fail 'Unexpected named placement extraction policy'
        linear_named_args[index-1]=--include
    fi
done
linear_named_args+=(--include core::iter::traits::iterator::Iterator::map
    --include core::iter::traits::iterator::Iterator::collect
    --include core::iter::adapters::map::Map)
launch LinearStringNamed 0 feelite "${linear_named_args[@]}" "${linear_opaque_index[@]}"
launch CollectionIndexCallees 0 feelite --no-dedup-serialized-ast --opaque crate \
    --start-from crate::eval::collection_depth_limit --include crate::eval::collection_depth_limit \
    --start-from crate::iteration::iteration_output::_::check_value \
    --include crate::iteration::iteration_output::Size \
    --include crate::iteration::iteration_output::_::check_value \
    --include crate::iteration::iteration_output::_::check_child_layout \
    --start-from crate::value::_::with_layout --include crate::value::_::with_layout \
    --start-from crate::value::_::as_slice --include crate::value::_::as_slice \
    --include crate::value::Value --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::value::ValueLayout --include crate::value::LayoutUse --include crate::value::DepthLimit \
    --include crate::value::Kinds --include crate::value::ValueKind \
    --include crate::value::_::kind --include crate::value::_::union \
    --include crate::value::_::eq "${number_repr_args[@]}" \
    --include crate::number::render_segments::DigitDomain \
    --include feelite_decnum::fixed_exact::normalized::FixedExactDecimal \
    --include crate::value::_::EMPTY --include crate::value::_::of \
    --include crate::value::_::layout --include crate::value::_::empty \
    --include crate::value::_::scalar --include crate::value::_::ATOM_BYTES \
    --include crate::value::_::push_checked --include crate::value::_::with_child_size \
    --include crate::value::_::check_depth --include crate::value::_::child_size \
    --include crate::value::_::push_sized --include crate::value::_::append \
    --include core::str::_::_::call_once \
    --include crate::number::LOGICAL_NUMBER_BYTES --include crate::number::_::public_domain \
    --include crate::limits::MAX_VALUE_DEPTH \
    --include crate::diagnostic::Span --include crate::eval::failure::EvaluationFailure \
    --start-from crate::value::_::empty
launch LinearInterval 0 feelite "${linear_args[@]}" "${linear_opaque_index[@]}" \
    --include crate::eval::iteration_operation \
    --include crate::eval::truth --include crate::eval::truth_value \
    --include crate::eval::builtin_collection::_::new \
    --include crate::eval::builtin_collection::_::push \
    --include crate::eval::builtin_collection::_::finish \
    --include crate::eval::state::_::list_from
launch LinearIndex 0 feelite "${linear_args[@]}" \
    --include core::option::_::branch --include core::option::_::from_residual \
    --include feelite_decnum::fixed_index::FixedI64 \
    --include crate::number::_::exact_operand \
    --include crate::value::_::_::call_once
builtin_args=(
    --start-from crate::eval::eval_builtin_values --no-dedup-serialized-ast --opaque crate
    --include crate::eval::eval_builtin_values --include crate::eval::BuiltinArguments
    --include crate::eval::ReadScope --include crate::eval::Rows
    --include crate::eval::builtin_binding::IntegerSlots
)
builtin_types=(
    --include crate::eval::builtin_binding::validate_call --include crate::eval::state::Evaluation
    --include crate::value::Kinds --include crate::diagnostic::Span
    --include crate::eval::failure::EvaluationFailure --include crate::syntax::names::Builtin
    --include crate::syntax::names::RegularBuiltin --include crate::syntax::names::CollectionBuiltin
    --include crate::syntax::names::ListBuiltin --include crate::syntax::names::BulkListBuiltin
    --include crate::syntax::names::ContextBuiltin --include crate::syntax::names::ScalarBuiltin
    --include crate::syntax::names::StringBuiltin --include feelite_decnum::DecimalScale
)
caller_args=(
    "${builtin_args[@]}" --include crate::eval::builtin_binding::_::bind
    "${builtin_types[@]}" --include crate::eval::numeric::integer_argument --include crate::value::Value
    --include feelite_decnum::fixed_index::FixedI64
)
launch ScalarCaller 0 feelite "${caller_args[@]}" --include crate::syntax::names::TranscendentalBuiltin
launch CountCaller 0 feelite "${builtin_args[@]}" "${builtin_types[@]}" \
    --include crate::value::Value --include crate::syntax::names::TranscendentalBuiltin
launch ContentProbe 0 feelite \
    --start-from crate::eval::content_units --no-dedup-serialized-ast --opaque crate \
    --include crate::eval::content_units --include crate::eval::contents \
    --include crate::eval::data_units --include crate::value::Value \
    --include crate::value::ValueLayout --include crate::value::LayoutUse \
    --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::value::Kinds --include crate::value::_::layout \
    --include crate::value::_::scalar --include crate::value::_::ATOM_BYTES \
    --include crate::value::_::EMPTY --include crate::number::LOGICAL_NUMBER_BYTES \
    --include crate::number::render_segments::DigitDomain
launch AggregateCaller 0 feelite "${caller_args[@]}" \
    --include core::slice::_::_::call_once \
    --include crate::syntax::names::Aggregate --include crate::syntax::names::NumericAggregate \
    --include crate::eval::builtin_aggregate::BoundAggregate \
    --include crate::eval::builtin_aggregate::inputs \
    --include crate::eval::builtin_binding::call_items --include crate::eval::builtin_binding::item_type_error \
    --include crate::eval::builtin_binding::unwrapped_kinds --include crate::eval::builtin_binding::unwrap_refused \
    --include crate::eval::builtin_binding::kinds_mismatch \
    --include crate::eval::builtin_binding::ItemDomain --include crate::eval::builtin_binding::_::takes \
    --include crate::eval::failure::arity_error --include crate::eval::failure::type_error \
    --include crate::value::ValueKind \
    --include crate::value::_::of --include crate::value::_::nullable --include crate::value::_::fits \
    --include crate::value::_::union --include crate::value::_::kind --include crate::value::_::as_list \
    --include crate::value::ValueLayout --include crate::eval::numeric::NUMERIC_CAUSE \
    --include crate::eval::builtin_binding::list_required \
    --include crate::eval::builtin_aggregate::evaluate \
    --include crate::eval::builtin_aggregate::number_references \
    --include crate::number::_::_::call_once \
    --include crate::value::_::as_number::_::clone \
    --include feelite_decnum::fixed_exact::normalized::_::_::call_once \
    --include feelite_decnum::fixed_exact::sum --include feelite_decnum::fixed_exact::product \
    --include feelite_decnum::fixed_exact::normalized::ExactDecimalRef \
    --include feelite_decnum::fixed_exact::normalized::_::parts \
    --include feelite_decnum::fixed_exact::normalized::_::from_fixed \
    --include crate::eval::builtin_aggregate::aggregate_sum \
    --include crate::eval::builtin_aggregate::product --include crate::eval::builtin_aggregate::stddev \
    --include crate::eval::builtin_aggregate::SumPurpose --include crate::syntax::names::Extremum \
    --include crate::value::_::as_number --include crate::value::_::_::call_once \
    --include crate::value::_::_::call_mut --include crate::syntax::names::_::eq \
    --include crate::value::Collection --include crate::value::CollectionBacking \
    --include crate::value::_::as_slice --include crate::value::_::layout \
    --include crate::value::LayoutUse \
    --include crate::value::_::empty --include crate::value::_::with_layout --include crate::value::_::scalar \
    --include crate::value::_::EMPTY \
    --include crate::eval::builtin_aggregate::number_extremum --include crate::eval::builtin_aggregate::string_extremum \
    --include crate::eval::builtin_aggregate::_::improves \
    --include crate::comparison::compare_strings \
    --include crate::eval::builtin_aggregate::mode --include crate::eval::builtin_aggregate::numeric_runs \
    --include crate::eval::state::_::list --include crate::eval::state::_::list_from \
    --include crate::eval::state::_::spend_memory --include crate::eval::state::memory_diagnostic \
    --include crate::eval::collection_depth_limit --include crate::value::_::push \
    --include crate::value::DepthLimit --include crate::value::_::push_checked --include crate::value::_::with_child_size \
    --include crate::value::_::check_depth --include crate::value::_::child_size --include crate::value::_::push_sized \
    --include crate::value::_::append --include crate::value::_::eq --include crate::value::_::ATOM_BYTES \
    --include crate::number::LOGICAL_NUMBER_BYTES \
    --include crate::limits::MAX_VALUE_DEPTH \
    --include core::str::_::_::call_once
launch ProgramProbe 0 feelite \
    --start-from crate::program::Program::evaluate_value --start-from crate::program::Program::evaluate_prepared_value \
    --no-dedup-serialized-ast --opaque crate --start-from crate::evaluation_context::EvaluationContext::is_cancelled \
    --include crate::number::WideSlots --include crate::number::_::default \
    --include crate::program::Program --include crate::program::SourceRecord \
    --start-from crate::program::Evaluator::new --start-from crate::program::Evaluator::evaluate \
    --include crate::program::Evaluator --include crate::program::_::default --include crate::program::_::new \
    --include crate::program::_::evaluate_value --include crate::program::_::evaluate --include crate::program::_::evaluate_with_context \
    --include crate::program::_::evaluate_prepared --include crate::program::_::evaluate_prepared_value --include crate::program::_::run \
    --opaque crate::eval::evaluate_host_aware \
    --include crate::diagnostic::Diagnostic --include crate::diagnostic::Span --include crate::diagnostic::_::at_source \
    --include crate::outcome::ValueEvaluationError --include crate::outcome::EvaluationOutcome --include crate::outcome::RuntimeFailure \
    --include crate::evaluation_context::_::new \
    --include crate::environment::Environment --include crate::environment::EnvironmentIdentity --include crate::environment::PreparedInput \
    --include crate::environment::EvaluationLimits \
    --include crate::environment::PreparedInputData \
    --include crate::value::Value --include crate::value::Collection --include crate::value::CollectionBacking --include crate::value::FunctionValue \
    --include feelite_decnum::DecimalScale \
    --include crate::environment::DivisionMode \
    --include crate::evaluation_context::_::_::call_once \
    --include crate::evaluation_context::EvaluationContext \
    --include crate::evaluation_context::_::default --include crate::evaluation_context::_::is_cancelled
launch LiteralProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::number::literal::digits --opaque crate \
    --include crate::number::literal::digits --include crate::number::literal::TextStyle \
    --include crate::number::literal::DecimalDigits --include crate::number::literal::LiteralFailure \
    --include crate::number::literal::check_input_width --include crate::number::literal::MAX_DECIMAL_INPUT_BYTES \
    --include crate::number::literal::DECIMAL_DIGITS
row_name_types=(--include crate::syntax::ast::RowName --include crate::syntax::ast::NameFallback)
launch CursorProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::parser::Parser::bump --opaque crate \
    --include crate::syntax::parser::Parser --include crate::syntax::parser::_::bump \
    --include crate::syntax::parser::_::current --include crate::syntax::parser::_::peek \
    --include crate::syntax::parser::OpenBracket \
    --include crate::syntax::token::CompileTokens --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::diagnostic::Span
launch FindProbe 0 feelite \
    --start-from crate::syntax::parser::find_ordered_name --no-dedup-serialized-ast
launch ValidNameProbe 0 feelite \
    --start-from crate::syntax::names::valid_declaration_name --no-dedup-serialized-ast --opaque crate \
    --include crate::syntax::names::valid_declaration_name \
    --include crate::syntax::names::reserved_definition \
    --include crate::syntax::names::keyword --include crate::syntax::names::ReferenceName
launch ReadProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::token::CompileTokens::read --opaque crate \
    --include crate::syntax::token::CompileTokens --include crate::syntax::token::_::read \
    --include crate::syntax::token::Token --include crate::syntax::token::TokenKind \
    --include crate::diagnostic::Span
launch ScanProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::token::CompileTokens::scan --opaque crate \
    --include crate::syntax::token::CompileTokens --include crate::syntax::token::_::scan \
    --include crate::syntax::token::Lexer --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::diagnostic::Span
launch TriviaProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::token::Lexer::skip_trivia --opaque crate \
    --include crate::syntax::token::Lexer --include crate::syntax::token::_::skip_trivia \
    --include crate::diagnostic::Span
launch PlainProbe 0 feelite \
    --start-from crate::syntax::parser::Parser::resolve_plain_reference --no-dedup-serialized-ast \
    --opaque crate --include crate::syntax::parser::_::resolve_plain_reference \
    --include crate::syntax::parser::find_ordered_name --include crate::syntax::parser::Parser \
    --include crate::syntax::parser::ReferenceAction --include crate::syntax::parser::LocalBinding \
    --include crate::syntax::ast::Callee --include crate::syntax::ast::CalleeKind \
    --include crate::syntax::ast::ExprKind --include crate::syntax::ast::Expr "${row_name_types[@]}" \
    --include crate::syntax::ast::Bracket --include crate::syntax::ast::FilterMode \
    --include crate::syntax::parser::OpenBracket \
    --include crate::syntax::parser::_::value_reference \
    --include crate::syntax::parser::_::bracket_reference \
    --include crate::diagnostic::Span --include crate::syntax::parser::_::leaf \
    --include crate::syntax::names::BareReferenceRestriction
launch ReferenceProbe 0 feelite \
    --start-from crate::syntax::parser::Parser::prepare_reference --no-dedup-serialized-ast --opaque crate \
    --include crate::syntax::parser::_::prepare_reference --include crate::syntax::parser::Parser \
    --include crate::syntax::parser::ReferenceAction --include crate::syntax::names::ReferenceName \
    --include crate::syntax::names::BareReferenceRestriction --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::syntax::token::MultiwordName \
    --include crate::diagnostic::Span \
    --include core::option::_::and_then
launch HeadProbe 0 feelite \
    --start-from crate::syntax::parser::Parser::expression_head --no-dedup-serialized-ast --opaque crate \
    --include crate::syntax::parser::entry::_::expression_head \
    --include crate::syntax::parser::primary_exclusion --include crate::syntax::parser::Parser \
    --include crate::syntax::parser::ReferenceAction --include crate::syntax::parser::ExpressionStop \
    --include crate::syntax::parser::entry::Head --include crate::syntax::parser::entry::CallHead \
    --include crate::syntax::ast::IterationKind --include crate::syntax::ast::Op \
    --include crate::syntax::token::Token --include crate::syntax::token::TokenKind \
    --include crate::diagnostic::Span
launch TailProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::parser::Parser::tail_until_invocation \
    --opaque crate --include crate::syntax::parser::Parser "${row_name_types[@]}" \
    --include crate::syntax::token::CompileTokens --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::syntax::ast::Op \
    --include crate::diagnostic::Span --include crate::syntax::parser::entry::_::tail_until_invocation \
    --include crate::syntax::parser::entry::TailProgress --include crate::syntax::parser::TailAction \
    --include crate::syntax::ast::Expr --include crate::syntax::ast::ExprKind
launch ActionProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::parser::Parser::tail_action --opaque crate \
    --include crate::syntax::parser::_::tail_action --include crate::syntax::parser::TailAction \
    --include crate::syntax::parser::Infix --include crate::syntax::token::TokenKind \
    --include crate::syntax::token::Token --include crate::syntax::ast::Op \
    --include crate::syntax::ast::_::precedence --include crate::diagnostic::Span
launch FlowProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::parser::Parser::expression --opaque crate \
    --include crate::syntax::parser::entry::_::expression --include crate::syntax::parser::entry::Head \
    --include crate::syntax::parser::entry::TailProgress \
    --include crate::syntax::parser::entry::ExpressionFrame --include crate::syntax::parser::Parser \
    --include crate::syntax::token::CompileTokens "${row_name_types[@]}" \
    --include crate::syntax::token::Token --include crate::syntax::token::TokenKind \
    --include crate::syntax::ast::Op --include crate::diagnostic::Span \
    --include crate::syntax::parser::entry::_::resume_expression \
    --include crate::syntax::parser::entry::PendingHead --include crate::syntax::parser::entry::Resume \
    --include crate::syntax::parser::Infix --include crate::syntax::parser::_::infix_tail \
    --include crate::syntax::parser::_::finish_node --include crate::syntax::parser::MAX_AST_DEPTH \
    --include crate::syntax::parser::AST_LIMIT_MESSAGE --include crate::syntax::token::limit \
    --include crate::diagnostic::_::join --include crate::diagnostic::Diagnostic \
    --include crate::syntax::ast::Expr --include crate::syntax::ast::ExprKind \
    --include crate::syntax::ast::IterationKind
launch DeclaredProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::parser::parse_declared --opaque crate \
    --include crate::syntax::parser::Parser --include crate::syntax::ast::ParsedTree \
    --include crate::syntax::parser::ParseExtent \
    --include crate::syntax::token::CompileTokens --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::syntax::ast::Op \
    --include crate::diagnostic::Span --include crate::syntax::parser::parse_declared
launch OptionsProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::compile_options::check_source_options --opaque crate \
    --include crate::compile_options::check_source_options --include crate::compile_options::CompileOptions \
    --include crate::compile_options::initial_span --include crate::compile_options::MAX_SOURCE_BYTES \
    --include crate::compile_options::MAX_SOURCE_ID_BYTES --include crate::diagnostic::Span
launch AtomProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::parser::Parser::atom --opaque crate \
    --include crate::syntax::parser::_::atom --include crate::syntax::parser::_::leaf \
    --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::syntax::ast::Expr --include crate::syntax::ast::ExprKind "${row_name_types[@]}" \
    --include crate::diagnostic::Span --include crate::number::literal::TextStyle --include crate::number::literal::LiteralFailure \
    --include crate::number::literal::DecimalDigits \
    --include crate::number::literal::_::diagnostic --include crate::number::literal::DECIMAL_CAUSE \
    --include crate::number::NUMERIC_RANGE_MESSAGE --include crate::diagnostic::Diagnostic
launch WidthProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::token::numeric_width --opaque crate \
    --include crate::syntax::token::numeric_width --include core::num::_::is_ascii_digit
launch ExponentProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::token::exponent_width --opaque crate \
    --include crate::syntax::token::exponent_width
launch LexerProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::syntax::token::Lexer::next --opaque crate \
    --include crate::syntax::token::Lexer --include crate::syntax::token::_::next \
    --include crate::syntax::token::_::span --include crate::syntax::token::Token \
    --include crate::syntax::token::TokenKind --include crate::diagnostic::Span \
    --include crate::diagnostic::Diagnostic \
    --include crate::syntax::names::name_prefix_len --include crate::syntax::names::ascii_name_char \
    --include core::num::_::is_ascii --include core::num::_::is_ascii_digit \
    --include core::num::_::is_ascii_alphabetic --include crate::number::literal::LiteralFailure \
    --include crate::syntax::token::syntax --include crate::syntax::ast::Op
launch CompiledProbe 0 feelite \
    --no-dedup-serialized-ast --start-from crate::environment::Environment::compile \
    --start-from crate::program::Program::source --opaque crate --include crate::environment::Environment \
    --include crate::environment::EvaluationLimits \
    --include crate::environment::EnvironmentIdentity --include crate::environment::_::compile \
    --include crate::environment::_::compile_with_options --include crate::environment::_::parse \
    --include crate::program::parse_input --include crate::program::ParsedExpression \
    --include crate::program::_::compile \
    --include crate::program::_::source --include crate::program::SourceRecord \
    --include crate::program::_::new --include crate::program::Program \
    --include crate::compile_options::CompileOptions --include crate::compile_options::_::default
launch StoreSum 0 feelite-decnum "${mean_finish_args[@]}" \
    --start-from crate::wide::mean::store_sum
launch ComparisonInfixProbe 0 feelite \
    --start-from crate::syntax::parser::Parser::infix_tail \
    --start-from crate::syntax::parser::Parser::tail_action \
    --start-from crate::syntax::parser::Parser::leaf \
    --include crate::syntax::parser::_::at_outer_prefix \
    --opaque crate::host_callbacks::ValidHostFunction \
    --opaque crate::host_shapes::Shape \
    --opaque crate::syntax::parser::_::unexpected_token \
    --opaque crate::syntax::token::_::read
start_all
: >"$work/compared"
: >"$work/aeneas-outputs"
for name in "${names[@]}"; do
    finished "$name" || ret=1
    if [[ -f "$work/$name.compared" ]]; then
        cat "$work/$name.compared" >>"$work/compared"
    fi
    if [[ -f "$work/$name.aeneas" ]]; then
        cat "$work/$name.aeneas" >>"$work/aeneas-outputs"
    fi
    cat "$out/$name.out"
    cat "$out/$name.err" >&2
done
python3 -B "$here/check-trusted-paths.py" records "$work/compared" "$work/aeneas-outputs" || ret=1
if [[ "$ret" == 0 && -n "$update" ]]; then
    python3 "$here/model-sources.py" record || fail 'Cannot record the product sources of the models'
elif [[ "$ret" == 0 ]]; then
    python3 "$here/model-sources.py" check || ret=1
fi
exit "$ret"
