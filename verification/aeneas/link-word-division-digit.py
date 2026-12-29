"""Keep the transparent digit helper from the otherwise incomplete Aeneas extraction."""
from pathlib import Path
from sys import argv

source, output = map(Path, argv[1:])
text = source.read_text()
start = "/-- [feelite_decnum::div_word::divide_limb]"
end = "/-- [feelite_decnum::div_word::divide_words]: loop body 0:"
if text.count(start) != 1:
    raise ValueError("expected exactly one divide_limb source marker")
before, body = text.split(start, 1)
if "def div_word.divide_limb" in before or body.count(end) != 1:
    raise ValueError("expected one divide_words marker after divide_limb")
body = body.split(end, 1)[0]
if (body.count("\ndef div_word.divide_limb\n") != 1
    or body.count("\ndef ") != 1
    or any(token in body for token in ("\naxiom ", "\nopaque ", "sorry", "admit"))
    or not body.rstrip().endswith("ok (i5, i8)")):
    raise ValueError("expected only the transparent divide_limb body")
output.write_text(
    "-- Extracted with pinned Charon/Aeneas; retained transparent scalar definition only.\n"
    "module\npublic import Aeneas\n@[expose] public section\n\n"
    "namespace WordDivisionDigitExtract\n"
    "open Aeneas Aeneas.Std Result\n\n"
    + start + body + "end WordDivisionDigitExtract\n"
)
