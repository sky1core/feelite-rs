# SPDX-License-Identifier: Apache-2.0
import hashlib
from pathlib import Path
import sys

from aeneas_declarations import unrecorded

TEMPLATE_SHA256 = {
    'Types': '315cd7698b8b196c91ae14a60aeafe66ad8294dc594d32026d50b800b20e2cf8',
    'Funs': '0a9f266d02cd9041aa693382c1abab8e1853f49c62bf230153cbb1cf13f5ce2e',
}


def module_from_template(source, name):
    template = source / f'{name}External_Template.lean'
    raw = template.read_bytes()
    if hashlib.sha256(raw).hexdigest() != TEMPLATE_SHA256[name]:
        sys.exit(f'Unexpected {template.name} SHA-256')
    _, body = raw.split(b'\nmodule\n', 1)
    return b'module\n' + body.rstrip(b'\n') + b'\n'


source, output = map(Path, sys.argv[1:])
types = module_from_template(source, 'Types')
funs = module_from_template(source, 'Funs')
arc = b'\naxiom alloc.rcs.arc.Arc (T : Type _) : Type\n'
if types.count(arc) != 1:
    sys.exit('Expected exactly one Arc declaration')
types = unrecorded(types.decode(), arc.decode().strip()).encode().replace(
    arc, b'\nstructure alloc.rcs.arc.Arc (T : Type) : Type where\n  val : T\n')
(output / 'TypesExternal.lean').write_bytes(types)
(output / 'FunsExternal.lean').write_bytes(funs)
