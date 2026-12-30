# SPDX-License-Identifier: Apache-2.0
import hashlib
import json
from pathlib import Path
import sys

from aeneas_declarations import unrecorded

source, output = map(Path, sys.argv[1:])
crate = json.loads((source / 'NumericOrder.llbc').read_text())['translated']
ordering = [{'Ident': [name, 0]} for name in ('core', 'cmp', 'Ordering')]
enum, = (item['kind']['Enum'] for item in crate['type_decls']
         if item and item['item_meta']['name'] == ordering)
if [(v['name'], v['fields'], v['discriminant']) for v in enum] != [
    ('Less', [], {'Signed': ['I8', '-1']}),
    ('Equal', [], {'Signed': ['I8', '0']}),
    ('Greater', [], {'Signed': ['I8', '1']}),
]:
    sys.exit('Unexpected core::cmp::Ordering discriminants')


def replace(text, before, after):
    if text.count(before) != 1:
        sys.exit(f'Expected exactly one {before!r}')
    return text.replace(before, after)


TEMPLATE_SHA256 = {
    'Types': 'e84615742f4415807756f3c8456df28b8c70e0a6f5a935c1e1f994df06e260a1',
    'Funs': 'ba0a549730ed434779b6aa5401b68db2402a3640573a5ad62e6bd9c3434590a4',
}


def template(module, name, declaration):
    raw = (source / (module + 'External_Template.lean')).read_bytes()
    if hashlib.sha256(raw).hexdigest() != TEMPLATE_SHA256[module]:
        sys.exit(f'Unexpected {module} template')
    _, body = raw.decode().split('module\npublic import Aeneas\n')
    block, = (part for part in body.split('\n\n') if part.startswith('/-- [' + name + ']'))
    if not block.rstrip().endswith('\n' + declaration):
        sys.exit('Unexpected numeric declaration')
    return 'module\npublic import Aeneas\n' + replace(body, block + '\n\n', '')


types = template('Types', 'feelite::number::Number', 'axiom number.Number : Type')
types = replace(types, 'public import Aeneas', 'public import Aeneas\npublic import NumberProbe')
for model, written in [('axiom alloc.rcs.arc.Arc (T : Type _) : Type',
                        'structure alloc.rcs.arc.Arc (T : Type) : Type where\n  val : T'),
                       ('axiom eval.state.Evaluation : Type', 'structure eval.state.Evaluation where\n  token : Nat')]:
    types = replace(unrecorded(types, model), model, written)
funs = template('Funs', 'feelite::number::{feelite::number::Number}::compare',
                'axiom number.Number.compare : number.Number → number.Number → Result Std.I8')
funs = replace(funs, 'open feelite\n', '''open feelite

instance orderingDiscriminant : Discriminant Ordering Std.I8 where
  read_discriminant
    | .lt => (-1)#i8
    | .eq => 0#i8
    | .gt => 1#i8
''')
for name, content in [('Types', types), ('Funs', funs)]:
    (output / (name + 'External.lean')).write_text(content.rstrip() + '\n')

types_path = source / 'Types.lean'
type_source = types_path.read_text()
for field in ('rows : alloc.rcs.arc.Arc (value.CollectionBacking T)',
              '| String : alloc.rcs.arc.Arc Str → value.Value'):
    type_source = replace(type_source, field, field.replace('alloc.', '_root_.alloc.', 1))
types_path.write_text(type_source)

funs_path = source / 'Funs.lean'
function_source = funs_path.read_text()
for expression in ('alloc.rcs.arc.Arc.Insts.CoreCmpOrd.cmp alloc.alloc.Global',
                   'alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a',
                   'alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global b'):
    function_source = replace(function_source, expression, '_root_.' + expression)
funs_path.write_text(function_source)
