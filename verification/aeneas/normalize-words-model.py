#!/usr/bin/env python3
from pathlib import Path
import re
import sys

from aeneas_declarations import unrecorded_changes

raw, output = map(Path, sys.argv[1:])
text = raw.read_text()
def replace_once(old, new):
    global text
    if text.count(old) != 1:
        raise ValueError(f'expected exactly one occurrence: {old}')
    text = text.replace(old, new, 1)
replace_once('namespace feelite_decnum\n', 'namespace DecimalNormalizeExtract\n')
replace_once('\nend feelite_decnum\n', '\nend DecimalNormalizeExtract\n')
replace_once(
    '          let (words1, scratch2, swap_back) := core.mem.swap words scratch1',
    '          -- forward halves of the mutable swap\n'
    '          let (words1, scratch2) := core.mem.swap words scratch1')
replace_once(
    '               let (s4, s5) := swap_back (s3, s2)',
    '               -- restore the updated values to their original owners\n'
    '               let (s4, s5) := core.mem.swap s3 s2')
if text.count('@[discriminant isize]\n') != 3:
    raise ValueError('unexpected generated discriminant directives')
if re.search(r'(?<![.\w])read_discriminant\b', text):
    raise ValueError('unexpected unqualified discriminant read')
for name in ('FixedExactError', 'StoredCoefficient', 'ExactDecimal'):
    qualified = 'fixed_exact.normalized.' + name
    declaration = 'inductive ' + qualified + ' where\n'
    if qualified + '.read_discriminant' in text:
        raise ValueError(f'generated discriminant is used: {qualified}')
    replace_once('@[discriminant isize]\n' + declaration, declaration)

# Abstract the generated externs as function inputs, not admitted theorems.
keys = {
    'I128.Insts.CoreConvertFromU32.from': 'fromU32',
    'I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from': 'toI64',
    'U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from': 'toU64',
    'core.iter.traits.iterator.Iterator.rposition.default': 'iteratorRPosition',
    'core.num.U64.carrying_mul_add': 'carryingMulAdd',
    'core.num.U64.trailing_zeros': 'trailingZeros',
    'core.option.Option.map_or': 'mapOr',
    'core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition': 'sliceRPosition',
    'core.slice.Slice.first_mut': 'firstMut',
    'alloc.vec.Vec.as_mut_slice': 'vecAsMutSlice',
    'div_word.div_word': 'divideSeparate',
    'div_word.div_word_in_place': 'divideInPlace',
}
mapping={}
def fields(match):
    name=match.group(1)
    sig=match.group(2).strip()
    key=keys[name]
    if sig.startswith(':'):
        ty=sig[1:].strip()
    else:
        lx=re.match(r'^(.*?)\s*:\s*((?:Slice|Std|Self|Option|Result|core\.slice|alloc\.vec)\b.*)$',sig,re.S)
        if not lx: raise ValueError((name,sig))
        ty='∀ '+lx.group(1).strip()+', '+lx.group(2).strip()
    mapping[name]=(key,ty)
    return 'abbrev '+name+' : '+ty+' := @ExternalFunctions.'+key+' _'
# Scope each signature by the next empty line (not the first colon inside binders).
regex=re.compile(r'^axiom\s+([\w.]+)([^\n]*(?:\n[^\n]+)*)\n(?=\n)',re.M)
text=regex.sub(fields,text)
assert mapping.keys()==keys.keys(),mapping.keys()^keys.keys()
class_head='class ExternalFunctions where\n'+''.join(
    '  '+key+' : '+ty.replace('\n','\n    ')+'\n' for key,ty in mapping.values())
anchor='namespace DecimalNormalizeExtract\n'
assert text.count(anchor)==1
text=text.replace(anchor,anchor+'\nset_option linter.concreteInstances false\n'+class_head+'\nvariable [ExternalFunctions]\n')
output.write_text(unrecorded_changes(raw.read_text(), text))
