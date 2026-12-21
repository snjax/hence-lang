"""Differential and adversarial checks for the explicit snapshot migration."""
import argparse
from dataclasses import replace
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from auto_recode import plan
from auto_upgrade import Artifact, assemble, certify
import lake_build
from test_auto_bank_upgrade import SIZE, layout
from test_auto_packing import stage
from verify_auto import ROOT, WORK, SUPPORT
from verify_fixed import ALLOWED


def model(before, after, label, *, change=None, reject=None):
    # Exercise the real proof generator with the original specifications
    # and physical layouts. The linked cases also check both code images.
    def declarations(a):
        text, marker, _ = a.proof.partition("theorem parsed")
        return replace(a, proof=text + ("end Hence.Generated\n" if marker else ""))

    text = assemble(declarations(before), declarations(after), migrate_layout=True)
    text, marker, _ = text.partition("theorem verified : MigratedVersion")
    assert marker
    text += "end Hence.AutoUpgrade\n#print axioms Hence.AutoUpgrade.compatible\n"
    if change:
        old, new = change
        assert text.count(old) == 1
        text = text.replace(old, new)
    proc = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=text,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    result = proc.stdout.strip()
    if reject:
        start = text[:text.index("theorem compatible")].count("\n") + 1
        first = result.splitlines()[0]
        assert proc.returncode == 1 and int(first.split(":")[1]) >= start, result
        assert reject in first, result
    else:
        assert not proc.returncode, result
        prefix = "'Hence.AutoUpgrade.compatible' depends on axioms: ["
        assert result.startswith(prefix) and result.endswith("]"), result
        assert set(result[len(prefix):-1].split(", ")) <= ALLOWED, result
    print(label, "rejected" if reject else "verified", flush=True)


def banks():
    total = '.sum "balance" (.scalar "supply")'
    new = '.sum "locked" (.scalar "held")'
    first = layout({"balance": SIZE}, ("supply", 0), invariants=(total,))
    second = layout({"balance": SIZE, "locked": 2*SIZE}, ("held", 0), ("supply", 1),
                    invariants=(total, new))
    model(first, second, "move total, keep balances and add a zero bank")
    model(first, layout({"balance": 2*SIZE}, ("supply", 1)),
          "moved address bank", reject="Tactic `decide` proved")
    cap = '.holds (.le (.scalar "supply") (.lit 10))'
    model(first, layout({"balance": SIZE}, ("supply", 1), invariants=(cap,)),
          "stronger target invariant without a bound", reject="omega could not prove")


def words():
    # Sequential writes would destroy the next input in the cycle.
    size = 16
    a = layout({}, *((f"k{i}", i) for i in range(size)))
    b = layout({}, *((f"k{i}", (i+1) % size) for i in range(size)))
    model(a, b, "rotate 16 words")
    single = layout({}, ("x", 0))
    wide = replace(single, wide={"x": 1}, proof=single.proof.replace(".direct 0", ".wide 0 1"))
    model(single, wide, "one to two limbs")
    model(wide, single, "unbounded narrowing", reject="omega could not prove")


def rates(base, linked):
    raw = (ROOT / "examples/auto/curves/Rate.hence").read_bytes()

    def build(tag, pins):
        folder = stage(base, tag, raw, pins)[0]
        return Artifact.read(folder / "source.hence", folder)

    old, new = build("packed", None), build("plain", {})
    assert old.runtime != new.runtime and old.raw == new.raw and old.abi == new.abi
    for a, b in [(old, new), (new, old)]:
        try:
            assemble(a, b)
        except ValueError as exc:
            assert "migration" in str(exc)
        else:
            raise AssertionError("accepted a representation change without --migrate-layout")
    unpack = plan(old, new)
    pack = plan(new, old)
    assert unpack == '[(0, .word "budget"), (1, .word "units")]'
    assert pack == '[(0, .packed "budget" "units" 112 1), (1, .clear)]'
    if not linked:
        model(old, new, "unpack with bias")
        model(new, old, "repack, clear and preserve derived ratio")
    model(old, new, "discard units", change=(unpack, unpack.replace('"units"', '"budget"')),
          reject="omega could not prove")
    model(old, new, "overlap", change=(unpack, unpack.replace("(1,", "(0,")),
          reject="Tactic `decide` proved")
    model(new, old, "leave a retired word uncleared", change=(pack, pack.replace(", (1, .clear)", "")),
          reject="Tactic `decide` proved")
    if not linked:
        return
    for a, b, policy in [(old, new, {}), (new, old, {"keep_behavior": True})]:
        proof = assemble(a, b, migrate_layout=True, **policy)
        certify(a, b, proof, migrate_layout=True, **policy)
        print("Verified linked migration", len(a.runtime), "to", len(b.runtime), policy, flush=True)
    # Reordering parallel writes preserves every value. The independent
    # request must nevertheless reject a certificate for a different plan.
    swapped = '[(1, .clear), (0, .packed "budget" "units" 112 1)]'
    assert proof.count(pack) == 1
    try:
        certify(new, old, proof.replace(pack, swapped), migrate_layout=True, keep_behavior=True)
    except SystemExit as exc:
        assert all(x in str(exc) for x in ("Request.lean:", "AutoUpgrade.verified", "mismatch")), exc
        print("Rejected substitution of an equivalent plan", flush=True)
    else:
        raise AssertionError("unbound migration plan")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also check deployment, runtime and plan binding")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    lake_build.build(*SUPPORT, "Hence.IR.Auto.Export", "Hence.IR.Auto.Recode")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp, lake_build.prebuilt_imports():
        banks()
        words()
        rates(Path(tmp), args.linked)
