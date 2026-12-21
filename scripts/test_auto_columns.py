"""Prove finite-address products and reject aliased writers and stale layouts."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import lake_build
from auto_tune import sandbox
from test_auto import ROOT, WORK, checked_image, parse, sample, trial
from verify_auto import dependencies

PRIME = b"0x70997970c51812dc3a010c7d01b50e0d17dc79c8"
RESERVE = b"0x3c44cdddb6a900fa2b585dd299e03d12fa4293bc"
DOMAIN = b"limit[prime, reserve]"


def enlarged(raw, size):
    marker = raw.index(b"  entity Borrower")
    banks = range(3, size + 1)
    constants = "".join(f"  const bank{i} = 0x{i:040x}\n" for i in banks).encode()
    fields = b"".join(f", bank{i}".encode() for i in banks)
    return raw[:marker] + constants + raw[marker:].replace(DOMAIN, DOMAIN[:-1] + fields + b"]")


def wrong_bank(image):
    # Mutate only the bank of the first branch of authorize. Regenerate
    # the entire creation suffix and proof, keeping the actual ABI intact.
    segment = image.runtime[image.starts[0]:image.starts[1]]
    key = bytes.fromhex("600160a01b330155")
    assert segment.count(key) == 1
    bank = image.starts[0] + segment.index(key) + 1
    image.runtime = image.runtime[:bank] + b"\x02" + image.runtime[bank+1:]


def syntax(raw):
    # Run all parser rejections in one Lean process. Exercise both front
    # doors used by scripts/Auto.lean and require a specific diagnostic.
    tests = []

    def reject(source, reason):
        tests.append((source, reason))

    reject(raw.replace(PRIME, PRIME[:-1]), "40 hex address digits")
    reject(raw.replace(PRIME, PRIME[:-1] + b"g"), "40 hex address digits")
    reject(raw.replace(RESERVE, b"0x" + PRIME[2:].upper()), "duplicate column address")
    reject(raw.replace(DOMAIN, b"limit[prime, missing]"), "unbound name missing")
    reject(raw.replace(PRIME, b"50"), "columns require address constants")
    reject(raw.replace(b"[lender]", b"[amount]"), "expected address for column")
    reject(raw.replace(b"[lender]", b"[reserve]").replace(DOMAIN, b"limit[prime]"),
           "address outside domain")
    reject(raw.replace(DOMAIN, b"limit[prime]"), "address outside domain")
    reject(raw.replace(b"[prime]", b"[msg.sender]"), "requires a declared address constant")
    reject(raw.replace(DOMAIN, b"limit: UInt " + DOMAIN), "repeated field")
    reject(raw.replace(DOMAIN, DOMAIN + b": UInt limit"), "repeated field")
    reject(enlarged(raw, 9), "more than eight columns")
    dependencies("Hence.IR.Auto.Export")
    program = """import Hence.IR.Auto.Export
open Hence
def why (source : String) : String :=
  let raw := source.toUTF8.data.toList.map UInt8.toNat
  match DSL.Source.parse raw, DSL.Source.Factory.parse raw with
  | .error why, .error _ => why
  | _, _ => "accepted"
"""
    program += "".join(f"#eval why {json.dumps(src.decode('ascii'))}\n" for src, _ in tests)
    check = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=program,
                           text=True, capture_output=True)
    lines = check.stdout.splitlines()
    assert check.returncode == 0 and len(lines) == len(tests), (check.stdout, check.stderr)
    for (_, reason), result in zip(tests, lines):
        assert reason in json.loads(result), (reason, result)
    print("Unknown keys, invalid reads, aliases and malformed domains rejected", flush=True)


def layout(base, raw, banks):
    # A constant's address determines the physical field, even if the
    # declaration order changes or the constant is renamed.
    pinned = auto.previous(base / "good")
    assert pinned.banks == tuple(banks) == tuple(
        "Borrower$limit$" + str(int(key, 16)) for key in (PRIME, RESERVE))
    renamed = raw.replace(DOMAIN, b"limit[reserve, prime]").replace(b"prime", b"north")
    data = parse(renamed)
    next_version = base / "upgrade"
    next_version.mkdir()
    auto.prepare(next_version, renamed, data, pinned=pinned)
    assert checked_image(next_version, data).banks == pinned.banks
    changed = raw.replace(PRIME, PRIME[:-1] + b"9")
    try:
        auto.prepare(next_version, changed, parse(changed), pinned=pinned)
    except ValueError as error:
        assert "earlier entity field is missing" in str(error), error
    else:
        raise AssertionError("a new lender inherited a different address's rights")
    print("Reordering and renaming preserved both banks, replacing a lender was rejected", flush=True)


def main(linked, gas, limit=False):
    raw = sample("CreditLines")
    syntax(raw)
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        small = raw.replace(DOMAIN, b"limit[prime]").split(b"  external view reserveLimit")[0] + b"}\n"
        good = base / "good"
        if linked:
            trial(base / "one", "One admitted lender", small)
            image = trial(good, "Two independent lenders", raw)
            trial(base / "bad", "One lender overwrites another", raw,
                  fault=wrong_bank, reject=True, reason="unsolved goals")
        else:
            data = parse(raw)
            good.mkdir()
            auto.prepare(good, raw, data)
            image = checked_image(good, data)
        layout(base, raw, image.banks)
        if limit:
            trial(base / "eight", "Eight independent lenders", enlarged(raw, 8))
        if gas:
            with sandbox() as (rpc, _, _):
                from auto_columns import check
                check(rpc, good)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="prove code and reject changed bytecode")
    parser.add_argument("--gas", action="store_true", help="check transactions on pinned Anvil")
    parser.add_argument("--limit", action="store_true", help="prove the eight-lender boundary case")
    args = parser.parse_args()
    main(args.linked, args.gas, args.limit)
