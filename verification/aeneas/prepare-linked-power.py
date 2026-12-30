# SPDX-License-Identifier: Apache-2.0
"""Instantiate the power caller proofs with the extracted stage in a separate namespace."""
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import declarations, statement

root, dest = map(Path, sys.argv[1:])
linked_finish = "feelite.LinkedPower.eval.numeric.finish_integer_power"


def sections(module, first, end):
    text = source_path(root, module + ".lean").read_text()
    start = text.index("\n" + first) + 1
    return text[start:text.index("\n" + end, start)].rstrip()


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"unexpected number of calls to {old}")
    return text.replace(old, new)


core = declarations(source_path(root, "NumberDomainProbe.lean").read_text())
stage = "feelite_decnum.rounded_power.fixed_integer_power_stage"
finish = "eval.numeric.finish_integer_power"
local = stage.removeprefix("feelite_decnum.")
body = declarations(source_path(root, "PowerStageProbe.lean").read_text())[local]
if (not statement(core[stage]).startswith("axiom " + stage + "\n")
        or not statement(body).startswith("def " + local + "\n")
        or core[stage].splitlines()[:2] != body.splitlines()[:2]):
    raise ValueError("power stage declaration and definition do not identify the same Rust item")
caller = replace(statement(core[finish]), stage, "Feelite.PowerStageLink.stage")
kernel = sections("RoundedPowerDriverSpec", "def KernelStage", "/--")
returned = sections("RoundedPowerOperationReturned", "theorem operate_returned_number",
                    "  returned_number_with_finish")
coherence = "\n\n".join((
    sections("RoundedPowerOperationCoherence", "theorem operate_returned_equal", "theorem direct_returned_failure"),
    sections("RoundedPowerOperationCoherence", "theorem operate_allowed_failure", "private theorem returned_narrow_from_fixed"),
))
outcomes = sections("RoundedPowerOperationOutcomes", "private noncomputable def rejected", "#print")
published = sections("RoundedPowerPublication", "theorem operate_number_publication", "private def")
example = sections("RoundedPowerPublication", "theorem operate_precision_witness_if_numeric", "#print")
representation = "RoundedPowerRepresentation"
observed = sections(representation, "private theorem logical_result_of_observed",
                    "def RepresentationAgreement")
agreement = sections(representation, "theorem operate_representation_agreement", "def PublicationEquivalenceTarget")
equivalence = sections(representation, "theorem returned_number_publication_equiv", "end Feelite.PowerOperation")
valid = sections("RoundedPowerOperationCoherence", "theorem operate_preserves_slots",
                 "theorem operate_proved_returned_number")
valid = replace(valid, "operate_with_preserves_slots (fun {_ _ _ _ _ _ _} valid run => drive_preserves_slots valid run)",
                "PowerOperation.operate_with_preserves_slots (fun {_ _ _ _ _ _ _} valid run => drive_valid valid run)")

view = f"""import PowerStageLink
import RoundedPowerRepresentation

namespace feelite.LinkedPower
open Aeneas Aeneas.Std Result ControlFlow Error

noncomputable {caller}

end feelite.LinkedPower

namespace Feelite.LinkedPower

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open feelite.eval.numeric (PowerDomainError)
open PublicClassificationSpec (coefficientValue valueOf)
open feelite.number (WideSlots)
open RestatementView (StoredValue stored ValidSlots IsNarrow WideReads StoreValue)
open RoundedPowerDriver (DriveTargets Ends StageBound CoreUnits PositiveDecimal PowerWorkspace
  Meets exactPower width Rounded Overflows)
open PowerOperation (Ended ended lifted lifted_number rounded_exact_integer operateWith)

abbrev FinishTarget := BoundaryPowerSpec.FinishTarget {linked_finish}
  PowerStageLink.stage
abbrev DriveTarget := DriveTargets {linked_finish} PowerStageLink.stage
abbrev OperationTarget := PowerOperation.OperationTargets {linked_finish}

noncomputable abbrev settle := RoundedPowerDriver.settleWith {linked_finish}
noncomputable abbrev pass := RoundedPowerDriver.passWith {linked_finish}
noncomputable abbrev drive := RoundedPowerDriver.driveWith {linked_finish}
noncomputable abbrev operate := PowerOperation.operateWith {linked_finish}

theorem finish_holds : PublicClassificationPremises.Contracts → FinishTarget :=
  fun domain => RoundedPowerDriver.finish_body_holds domain _ _ (fun _ _ _ _ => rfl)

{replace(kernel, "feelite." + stage, "PowerStageLink.stage")}

theorem drive_holds : KernelStage → StageBound → CoreUnits →
    (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) → DriveTarget :=
  fun kernel bound std domain =>
    RoundedPowerDriver.drive_with_finish _ _ kernel bound std domain (finish_holds domain.1)

private theorem drive_valid {{slots stops span operands remaining result out}}
    (valid : ValidSlots slots) (run : drive slots stops span operands remaining = .ok (result, out)) :
    ValidSlots out :=
  RoundedPowerDriver.drive_with_preserves_slots _
    (RoundedPowerDriver.finish_with_valid_slots PowerStageLink.stage _ (fun _ _ _ _ => rfl)) valid run

{returned}
  PowerOperation.returned_number_with_finish target
    (fun {{_ _ _ _ _ _ _}} valid run => drive_valid valid run) hs hr validSlots ret

open PowerOperation (lifted_failure direct_returned_failure NullInputs DomainRejection ObservedFailure CutoffInputs)

{valid}

{replace(coherence, "RoundedPowerDriver.drive_preserves_slots validSlots driverRun",
         "drive_valid validSlots driverRun")}

{outcomes}

open PublicClassificationSpecIndependent (MagnitudeInRange SignificantExceeds IntegerPartExceeds FractionalExceeds)
open RoundedPowerDriver (rounded_publication_of_allowed classified_allowed_value rounded_unique
  power_publication_precision_witness)
open private exampleBase exampleSquare from RoundedPowerPublication

{replace(published, "PowerOperation.", "", 3)}

{replace(example, "PowerOperation.", "", 3)}

open PowerOperation (Settled RepresentationAgreement RepresentationTarget PublicationEquivalenceTarget)
open private logicalPower logicalResult toLogicalOutcome valueFromNumber logical_null logical_quantity
  logical_rejection rounded_exists agreement_of_logical_outcomes from RoundedPowerRepresentation

{observed}

{agreement}

{equivalence}

def StoredResults : Prop :=
  ∀ slots stops span base exponent scale remaining left n slots',
    scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), slots') →
    ∃ v, RestatementView.stored n = v ∧ DecimalStorage.Fits 76 (value v) ∧ Classified v

def StoredExecutionResults : Prop :=
  ∀ slots stops span base exponent scale remaining left n slots',
    ValidSlots slots → scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), slots') →
    (IsNarrow n ∨ StoreValue) →
    ∃ v, RestatementView.stored n = v ∧ DecimalStorage.Fits 76 (value v) ∧ Classified v ∧ ValidSlots slots'

end Feelite.LinkedPower
"""
(dest / "LinkedPowerCalls.lean").write_text(view)
