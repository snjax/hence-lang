#!/usr/bin/env python3
"""Rewrite sources of the older engines for Core, if only names change.
Usage: core_migrate.py [--check] OUT FILE.hence ...
Writes OUT/FILE, without a leading examples/, for every source that can be converted, says why the others
cannot, and never changes a source. With --check it compares OUT instead.

A form is converted only if it means the same in Core:
  external pure   external view   exact numbers, only the result has to fit
  formula         function
  Nat             UInt
  implements      extends         the events and errors come from a file
  is FixedToken   extends         the four parameters become constants
  = uint8(x)      : uint8 = x     the type of a result"""
import os, re, sys
from pathlib import Path

LIBRARY = "examples/core/tokens"
PARAMETERS = {"name": "label", "symbol": "ticker", "decimals": "places", "supply": "supply"}
# What is not only a name. The first match is reported.
REFUSED = [
    (r"^\s*(deploy|link|extend)\b", "it describes a deployment or a fragment and not a contract"),
    (r"\bchecked\b", "`checked` fails when an intermediate result exceeds 256 bits, Core computes with exact numbers"),
    (r"\bvia\b(?!\s+u?int)", "`via` forwards to another package, Core states the interface and the call"),
    (r":\s*storage\b", "a `storage` parameter names a field, Core uses a field with an index"),
    (r"\bdeploy\b", "`deploy` creates and sets up in one step, Core uses a constructor"),
    (r"\w\[\w+(,\s*\w+)+\]\s*:", "a field for a list of addresses has no counterpart"),
    (r"^\s*for\b", "it is a part of the old ThreePool and uses functions of its engine"),
    (r"\bexcept\b|\busing\s+\w+ABI\b|\busing\s+PoolOwner\b", "it uses an interface or a contract of the old library"),
]


def convert(text, folder):
    """The new source for this folder, or a reason why there is none."""
    code = re.sub(r"//.*", "", text)
    for pattern, why in REFUSED:
        if re.search(pattern, code, re.M):
            return None, why
    imports = []
    text = re.sub(r"\bexternal pure\b", "external view", text)
    text = re.sub(r"^(\s*)formula\b", r"\1function", text, flags=re.M)
    text = re.sub(r"\bNat\b", "UInt", text)
    text = re.sub(r"\) = uint8\((\w+)\)", r"): uint8 = \1", text)
    if re.search(r"\bimplements TokenABI\b", text):
        text = text.replace("implements TokenABI", "extends TokenABI")
        imports.append("TokenABI")
    if re.search(r"\bis FixedToken\b", text):
        text = text.replace("is FixedToken", "extends FixedToken")
        text = re.sub(r"^(\s*)(\w+)( = )", lambda m: f"{m[1]}const {PARAMETERS[m[2]]}{m[3]}", text, flags=re.M)
        imports.append("FixedToken")
    return "".join(f'import "{os.path.relpath(LIBRARY, folder)}/{x}.hence"\n' for x in imports) + "\n" * bool(imports) + text, None


def main(args):
    check = "--check" in args
    out, *files = [a for a in args if a != "--check"]
    stale = []
    for file in files:
        target = Path(out) / file.removeprefix("examples/")
        text, why = convert(Path(file).read_text(), target.parent)
        if why:
            print(f"no  {file}: {why}")
            continue
        print(f"ok  {file}")
        if not check:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
        elif not target.exists() or target.read_text() != text:
            stale.append(target)
    for target in stale:
        print(f"{target} differs, run without --check")
    return bool(stale)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
