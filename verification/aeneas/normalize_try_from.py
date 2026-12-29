"""Repair the emitted TryFromIntError constructor at the existing Unit boundary."""
import re

PROBES = ('ExactArithmeticProbe', 'DivisionProbe')
DECL = re.compile(
    r'^def ((?:I64|U64)\.Insts\.CoreConvertTryFromI128TryFromIntError\.try_from)\n'
    r'(  \(u : Std\.I128\) :\n  Result \(core\.result\.Result Std\.(?:I64|U64)'
    r' core\.num\.error\.TryFromIntError\)\n)(  := do\n[^\n]*(?:\n[^\n]+)*)',
    re.M,
)
# Aeneas emits a local enum used solely for the four ill-typed payloads.
ENUM = re.compile(r'^/-- \[core::num::error::IntErrorKind\]\n'
                  r'(?:[^\n]+\n){3}'
                  r'@\[discriminant isize, rust_type "core::num::error::IntErrorKind"\]\n'
                  r'inductive core\.num\.error\.IntErrorKind where\n'
                  r'(?:\| \w+ : core\.num\.error\.IntErrorKind\n){6}\n', re.M)

def normalize_try_from(source):
    matched = list(DECL.finditer(source))
    if {m[1].split('.')[0] for m in matched} != {'I64', 'U64'} or len(matched) != 2:
        raise ValueError('expected exactly the two emitted i128 conversions')
    # The pinned Aeneas Std encodes TryFromIntError as Unit. Only the result
    # tag is visible to these callers; the emitted enum is not that type.
    for match in reversed(matched):
        body = match[0]
        repaired = body
        for tag in ('NegOverflow', 'PosOverflow'):
            old = 'core.result.Result.Err core.num.error.IntErrorKind.' + tag
            if repaired.count(old) != 1:
                raise ValueError(f'{match[1]}: expected one error constructor for {tag}')
            repaired = repaired.replace(old, 'core.result.Result.Err ()', 1)
        source = source[:match.start()] + repaired + source[match.end():]
    source, count = ENUM.subn('', source)
    if count != 1 or 'core.num.error.IntErrorKind' in source:
        raise ValueError('expected one now-unused error enum')
    return source
