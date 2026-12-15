"""Conservative behavioral refinement for upgrades, using generated obligations."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_upgrade as up

EXAMPLES = Path(__file__).resolve().parents[1] / "examples" / "fixed"
COUNT = (EXAMPLES / "Count.lean").read_text()
NEW = (EXAMPLES / "CountV2.lean").read_text()
CACHE = (EXAMPLES / "CountCache.lean").read_text()
ALTERED = NEW.replace("total += n", "total += 1")
REFUSED = "could not preserve the behavior of a published method"


def sample(k, old, new):
    # A fresh pair of DSL modules for each attempt, even when names coincide.
    imports, parts = [], []
    for label, source in zip(("A", "B"), (old, new)):
        parts.append(f"namespace V{k}{label}")
        for line in source.splitlines():
            (imports if line.startswith("import ") else parts).append(line)
        parts.append(f"end V{k}{label}")
    earlier, later = (f"V{k}{label}." + source.split("contract ")[1].split()[0]
                      for label, source in zip(("A", "B"), (old, new)))
    projection, claim, proof, witness = up.behavior(earlier, later)
    parts.append(f"""namespace V{k}
open FormalEVM IR.Auto.Batch
def migrate (a : {earlier}.State) : {later}.State := extend_record a to {later}.State
{projection}
def previous := field_names {earlier}.State
def Earlier.slots := flat_slots {earlier}.State
def Later.slots := flat_slots {later}.State
{proof}
example : {claim}True := ⟨{witness}True.intro⟩
end V{k}
""")
    return imports, parts


def check_variants(pairs):
    imports = ["import FormalEVM.IR.Auto.Batch.Extension", "import FormalEVM.IR.Auto.Batch.Behavior"]
    parts = []
    for k, (old, new) in enumerate(pairs):
        more, body = sample(k, old, new)
        imports.extend(more)
        parts.extend(body)
    program = "\n".join([*dict.fromkeys(imports), *parts])
    up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=program)


def quick():
    getter = "  view count() : uint256 => s.total\n"
    reordered = NEW.replace(getter, "").replace("\n}", "\n" + getter + "}")
    event = COUNT.replace("  view count", "  event Add(indexed uint256)\n  view count").replace(
        "total += n }", "total += n } emit Add(n)")
    more = CACHE.replace("saved, counter :", "saved, counter, extra :")
    check_variants([(COUNT, NEW), (COUNT, reordered), (event, event), (CACHE, more)])
    mutations = [(COUNT, ALTERED), (COUNT, NEW.replace(getter, getter.replace("s.total", "s.checkpoint"))),
                 (event, event.replace("emit Add(n)", "emit Add(s.total)")),
                 (CACHE, more.replace('s.counter "count"', 's.extra "count"'))]
    try:
        check_variants(mutations)
    except RuntimeError as e:
        if str(e).count("error: " + REFUSED) != len(mutations) or str(e).count("error: ") != len(mutations):
            raise
    else:
        raise AssertionError("unexpectedly proved incompatible upgrades")
    print("Fixed behavior retained across reordering and extensions, rejected changed updates, views, logs and calls")


def linked(folder):
    def build(name, source):
        path = folder / (name + ".lean")
        path.write_text(source)
        return source, name, up.views.run("build", path, folder / name, None)

    old = build("Count", COUNT)
    build("CountV2", NEW)
    good = folder / "Preserved.lean"
    up.upgrade(folder / "Count.lean", folder / "Count", folder / "CountV2.lean", folder / "CountV2",
               good, keep_behavior=True)
    assert up.ABI_CLAIM in good.read_text() and "Timed.KeepsBehavior projectState" in good.read_text()
    up.views.fixed._lake("env", "lean", "--trust=0", str(good))

    altered = build("Altered", ALTERED.replace("contract CountV2", "contract Altered"))
    abi = folder / "PreservedABI.lean"
    up.certify([old, altered], None, abi, keep_abi=True)
    assert up.ABI_CLAIM in abi.read_text() and "Timed.KeepsBehavior" not in abi.read_text()
    bad = folder / "Refused.lean"
    try:
        up.certify([old, altered], None, bad, keep_behavior=True)
    except SystemExit as e:
        if REFUSED not in str(e):
            raise
    else:
        raise AssertionError("accepted a changed update with an identical ABI")
    assert not bad.exists()
    print("Checked both bytecode certificates and migration, rejected a behavior change with identical ABI")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--linked", action="store_true", help="also compile and verify linked packages")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    up.views.fixed._lake("build", *("FormalEVM." + m for m in (
        *up.MODULES, *up.BEHAVIOR, "DSL.Fixed.Contract", "DSL.Fixed.Read")))
    quick()
    if args.linked:
        with TemporaryDirectory() as tmp:
            linked(Path(tmp))
