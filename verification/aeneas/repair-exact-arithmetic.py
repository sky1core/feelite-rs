#!/usr/bin/env python3
from proof_sources import source_path
import re
from pathlib import Path
from sys import argv
from textwrap import indent

from exact_arithmetic_repairs import (COMBINE, COMBINED, CONVERTED, EXCHANGE, EXCHANGED, ITERATOR, MULTIPLIED, MULTIPLY,
                                      NEXT_FIELD, PROBES, namespace)
from normalize_try_from import normalize_try_from
from aeneas_declarations import declarations, statement, unrecorded_changes


def link_number_domain(raw, repaired, dest):
    original = raw.read_text()
    source = repaired.read_text()
    before = declarations(original)
    after = declarations(source)
    arc = 'alloc.rcs.arc.Arc'
    place = 'number.NumberStorage.place'
    for name in (arc, place):
        if after[name] != before[name] or source.count(before[name]) != 1:
            raise ValueError(f'Expected unchanged extraction of {name}')

    input_probe = source_path(Path(__file__).resolve().parent, 'PrepareInputProbe.lean').read_text()
    concrete = statement(declarations(input_probe)[arc])
    if (statement(before[arc]) != f'axiom {arc} (T : Type _) : Type'
            or concrete != f'structure {arc} (T : Type) : Type where\n  val : T'):
        raise ValueError('Unexpected prepared input Arc type')
    source = source.replace(before[arc], concrete, 1)

    narrow = '| number.Repr.Narrow number => ok (number.Repr.Narrow number, slots)'
    extracted = statement(before[place])
    if extracted.count(narrow) != 1 or not extracted.startswith(f'def {place}\n'):
        raise ValueError('Unexpected narrow NumberStorage placement')
    linked = extracted.replace(narrow,
        '| number.Repr.Narrow narrow => ok (number.Repr.Narrow narrow, slots)', 1)
    signature, body = extracted.removeprefix(f'def {place}\n').split('\n  := do\n')
    arguments, result = signature.split(' :\n')
    reference = re.sub(r'\bnumber\.', '_root_.feelite.number.', body)
    tie = (f'theorem {place}_eq_extracted : {place} =\n'
           f'    (fun {arguments.strip()} =>\n'
           f'      show {result.strip()} from do\n{indent(reference, "      ")}) := rfl')
    source = source.replace(before[place], before[place].removesuffix(extracted) + linked + '\n\n' + tie, 1)
    dest.write_text(source)


if argv[1] == '--link-number-domain':
    link_number_domain(*map(Path, argv[2:]))
    raise SystemExit(0)

raw, dest = map(Path, argv[1:3])
probe = raw.stem
if probe not in PROBES:
    raise ValueError(f'unsupported arithmetic probe {probe}')
prefix = namespace(probe)
source = orig = raw.read_text()
edits = []

def replace(old, new):
    global source
    if source.count(old) != 1:
        raise ValueError(f'expected exactly one occurrence of {old!r}')
    source = source.replace(old, new, 1)
    edits.append((old, new))

replace('public import Aeneas\n',
        'public import Aeneas\npublic import MutableSliceZip\n')
if probe != 'QuantizeProbe':
    replace(*NEXT_FIELD)
zip_expr = '''core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.U64) (core.iter.traits.iterator.IteratorSliceIter Std.U64) iter'''
if probe == 'QuantizeProbe':
    names = declarations(source)
    if {COMBINE + suffix for suffix in ('', '_loop', '_loop.body')} & names.keys():
        raise ValueError('QuantizeProbe unexpectedly extracts an equal-width combination')

loops = (
    (MULTIPLIED, MULTIPLY + '_loop0_loop0.body', 'Feelite.MutableSliceZip.next', '    let (word, x) := p'),
    (COMBINED, COMBINE + '_loop.body', 'Feelite.MutableSliceZip.next', '    let (word, rhs) := p'),
)
for modules, loop, helper, end_suffix in loops:
    if probe not in modules:
        continue
    start = 'def ' + prefix + loop + '\n'
    end = '\n' + end_suffix
    if source.count(start) != 1:
        raise ValueError(start)
    pre, suffix = source.split(start)
    if suffix.count(end) != 1:
        raise ValueError(end)
    body, _ = suffix.split(end)
    if body.count(zip_expr) != 1:
        raise ValueError(loop)
    pos = body.index(zip_expr)
    context = start + body[:pos]
    replace(context + zip_expr, context + helper + ' iter')
initializers = (
    (MULTIPLIED, 'a', 'Feelite.MutableSliceZip.init', '  '),
    (COMBINED, 'right', 'Feelite.MutableSliceZip.init', ''),
)
for modules, arg, helper, indent in initializers:
    if probe not in modules:
        continue
    replace(
        f'''core.iter.traits.iterator.Iterator.zip.trait_default
      {indent}(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      {indent}Std.U64) (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter
      {indent}Std.U64) im {arg}''',
        f'{helper} im {arg}')
if probe in EXCHANGED:
    for old, new in EXCHANGE:
        replace(old, new)
if len(re.findall(re.escape(ITERATOR) + r'(?![.\w])', source)) != (0 if probe == 'QuantizeProbe' else 2):
    raise ValueError('the mutable slice iterator instance is used outside its own definition')
reversed_source = source
for old, new in reversed(edits):
    if reversed_source.count(new) != 1:
        raise ValueError(f'expected exactly one replacement: {new!r}')
    reversed_source = reversed_source.replace(new, old, 1)
if reversed_source != orig:
    raise ValueError('repair changed bytes outside the listed forms')
if probe in CONVERTED:
    source = normalize_try_from(source)
dest.write_text(unrecorded_changes(orig, source))
