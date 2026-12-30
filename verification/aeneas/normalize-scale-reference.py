#!/usr/bin/env python3
"""Prepare the existing scaling proof against a namespaced loading view."""
from proof_sources import source_path
from pathlib import Path
import re
import subprocess
import sys

from aeneas_declarations import declarations, statement, statements
from prepare_bindings import check_comparison_kernel, once

root, dest, repaired = (Path(s).resolve() for s in sys.argv[1:])
models = ('ExactArithmeticProbe DivisionProbe ModuloProbe QuantizeProbe DecnumIntegerProbe NumberProbe').split()
ref = dest / 'NormalizeReference'
ref.mkdir(exist_ok=True)
core = source_path(root, 'NumberDomainProbe.lean')
out = subprocess.check_output([
    sys.executable, str(root / 'core-world.py'), str(root),
    ','.join(str(source_path(root, m + '.lean')) for m in models), str(core), str(ref), 'IntegerProjectionScale'
], text=True).split()
domain = declarations(core.read_text())
check_comparison_kernel(root, domain)
(dest / 'NumberProbe.lean').write_text('module\npublic import NormalizeReference.NumberDomainProbe\n')
ordering = dest / 'NumericOrder'
ordering.mkdir(exist_ok=True)
types = source_path(root, 'NumericOrder/Types.lean').read_text()
span = 'diagnostic.Span'
local_span = declarations(types)[span]
if statement(local_span).split() != statement(domain[span]).split():
    raise ValueError('Numeric ordering and number domain disagree on Span')
(ordering / 'Types.lean').write_text(once(types, local_span + '\n\n', ''))
external = source_path(root, 'NumericOrder/TypesExternal.lean').read_text()
for name, declaration in (
    ('eval.failure.EvaluationFailure', 'inductive eval.failure.EvaluationFailure where'),
    ('outcome.RuntimeFailure', 'axiom outcome.RuntimeFailure : Type'),
):
    block = declarations(external)[name]
    if (statement(block) != f'axiom {name} : Type'
            or statement(domain[name]).splitlines()[0] != declaration):
        raise ValueError(f'Unexpected numeric ordering type: {name}')
    external = once(external, block, f'abbrev {name} := feelite.{name}')
(ordering / 'TypesExternal.lean').write_text(external)

text = repaired.read_text()
core_types = declarations(text)
division_types = statements(source_path(root, "DivisionProbe.lean").read_text())
shared_types = []
for name in ('FixedExactDecimal', 'ExactDecimalRef'):
    declaration = 'fixed_exact.normalized.' + name
    qualified = 'feelite_decnum.' + declaration
    block = core_types[qualified]
    if (text.count(block) != 1 or
            statement(block).replace('feelite_decnum.', '').split() != division_types[declaration].split()):
        raise ValueError(f'different normalization type layouts: {name}')
    alias = f'feelite_decnum.NormalizeReference{name}'
    shared_types.append(f'abbrev {alias} := {qualified}')
    text = once(text, block, f'abbrev {qualified} := {alias}')
text = once(text, 'namespace feelite\n', '\n'.join(shared_types) + '\n\nnamespace feelite\n')
header = 'public import Aeneas\n'
text = once(text, header, header + 'public import DecimalOperandTypes\n')
# Keep the reads of Result and FixedExactOperation, whose registrations are retained.
unqualified = re.compile(r'(?<![.\w])read_discriminant\b')
other_reads = {
    'core.result.Result.is_err': {'self': 'core.result.Result T E'},
    'feelite_decnum.fixed_exact.normalized.FixedExactOperation.Insts.CoreCmpPartialEqFixedExactOperation.eq': {
        arg: 'feelite_decnum.fixed_exact.normalized.FixedExactOperation' for arg in ('self', 'other')
    },
}
result_instance = """instance resultDiscriminant {T E : Type} : Discriminant (core.result.Result T E) Std.Isize where
  read_discriminant
    | .Ok _ => 0#isize
    | .Err _ => 1#isize
"""
remaining = once(text, result_instance, '')
for declaration, arguments in other_reads.items():
    code = statement(core_types[declaration])
    if text.count(code) != 1 or len(unqualified.findall(code)) != len(arguments):
        raise ValueError(f'unexpected unqualified discriminant reads: {declaration}')
    for arg, ty in arguments.items():
        if code.count(f'({arg} : {ty})') != 1 or len(re.findall(
                rf'{unqualified.pattern}[ \t]+{arg}[ \t]*$', code, re.M)) != 1:
            raise ValueError(f'unexpected discriminant operand: {declaration}: {arg}')
    remaining = remaining.replace(code, '', 1)
if unqualified.search(remaining):
    raise ValueError('unexpected unqualified discriminant read')

names = ('LimbOp', 'DecimalFactor', 'CompactDivisionError', 'FixedExactError',
         'QuantumRounding', 'CompactDivisionKind', 'RoundingMode', 'RoundedPower',
         'StoredCoefficient', 'ExactDecimal', 'ComparisonPlan', 'Width')
for name in names:
    if f'.{name}.read_discriminant' in text:
        raise ValueError(f'used discriminant registration: {name}')
    # These unused global instance registrations collide with the division or exact arithmetic probe.
    pattern = r"@\[discriminant isize, (rust_type[^\]]*?)\]\n(?=inductive [\w.]+\." + name + r" where)"
    text, count = re.subn(pattern, r"@[\1]\n", text)
    if count != 1:
        raise ValueError(name)
for name, parameters, tag in (
    ('Repr', ' (Wide : Type _)', '@[discriminant isize]'),
    ('NarrowFlags', '', '@[discriminant u32 [1,2,3,4,5,6,7,8]]'),
):
    decl = f'inductive number.{name}{parameters} where\n'
    tagged = tag + '\n' + decl
    if text.count(tagged) != 1 or f'number.{name}.read_discriminant' in text:
        raise ValueError(f'unexpected Number representation discriminant: {name}')
    text = text.replace(tagged, decl)
# Unlike the unused registrations above, FixedExactOperation is read by
# an extracted comparison. Rename the type only in this loading view so
# Aeneas generates the same discriminator with a distinct global name.
old_name = 'feelite_decnum.fixed_exact.normalized.FixedExactOperation'
new_name = 'feelite_decnum.fixed_exact.normalized.ReferenceFixedExactOperation'
if text.count(old_name) != 16 or new_name in text:
    raise ValueError('Unexpected exact-operation namespace shape')
renamed = text.replace(old_name, new_name)
if renamed.replace(new_name, old_name) != text:
    raise ValueError('Exact-operation rename changed other model bytes')
(ref / 'NumberDomainProbe.lean').write_text(renamed)
(dest / 'NumberDomainProbe.lean').write_text('''import NormalizeReference.NumberDomainProbe

inductive NumberFormatObservation.Error where
  | OutputTooLarge
  | Overflow
  | FractionalPrecision
  | Precision

abbrev feelite.number.NumberFormatError := NumberFormatObservation.Error

namespace feelite.feelite_decnum.fixed_exact.normalized

abbrev FixedExactOperation := ReferenceFixedExactOperation

namespace FixedExactOperation
export ReferenceFixedExactOperation (Add Subtract Multiply read_discriminant)
namespace Insts.CoreCmpPartialEqFixedExactOperation
export ReferenceFixedExactOperation.Insts.CoreCmpPartialEqFixedExactOperation (eq)
end Insts.CoreCmpPartialEqFixedExactOperation
end FixedExactOperation

end feelite.feelite_decnum.fixed_exact.normalized
''')
integer = source_path(root, 'DecnumIntegerProbe.lean')
integer_source = integer.read_text()
ref_type = "fixed_exact.normalized.ExactDecimalRef"
endpoint = ("def fixed_index.bounded_integer_endpoint"
            f" (input : {ref_type}) :"
            " Result (core.result.Result Std.I64 fixed_index.IntegerEndpointError)")
if (" ".join(integer_source.split()).count(endpoint) != 1
        or "structure fixed_exact.normalized.FixedExactDecimal" in integer_source):
    raise ValueError("Unexpected integer probe endpoint type")
integer_decls = declarations(integer_source)
shared = integer_decls.keys() & division_types.keys()
if len(shared) != 36 or not {ref_type, 'div_word.div_word_in_place'} <= shared:
    raise ValueError('Unexpected shared integer declarations')
for name in integer_decls:
    if name not in shared:
        continue
    block = integer_decls[name]
    if statement(block).split() != division_types[name].split():
        raise ValueError(f'Integer and division probes disagree at {name}')
    integer_source = once(integer_source, block + '\n\n', '')
if unqualified.search(integer_source):
    raise ValueError('unexpected integer discriminant read')
for name in ('FixedI64', 'IntegerParity', 'IntegerEndpointError'):
    if f'.{name}.read_discriminant' in integer_source:
        raise ValueError(f'used integer discriminant registration: {name}')
    integer_source = once(integer_source,
                          f'@[discriminant isize]\ninductive fixed_index.{name} where',
                          f'inductive fixed_index.{name} where')
integer_source = once(integer_source, header, header + 'public import DivisionProbe\n')
(dest / integer.name).write_text(integer_source)
for m in out:
    module = ref / 'CoreWorld' / (m + '.lean')
    body = module.read_text()
    body = body.replace('import NumberDomainProbe\n', 'import NormalizeReference.NumberDomainProbe\n')
    body = body.replace('CoreWorld.', 'NormalizeReference.CoreWorld.')
    module.write_text(body)
print(' '.join('NormalizeReference/CoreWorld/' + m for m in out))
