"""Conservative behavioral refinement for upgrades, using generated obligations."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_upgrade as up

EXAMPLES = Path(__file__).resolve().parents[1] / "examples" / "fixed"
COUNT = (EXAMPLES / "Count.lean").read_text()
NEW = (EXAMPLES / "CountV2.lean").read_text()
CACHE = (EXAMPLES / "CountCache.lean").read_text()
POOL = (EXAMPLES / "SharePool.lean").read_text()
PAIR_MODULES = ("IR.Auto.Batch.PairExtension", "IR.Auto.Batch.AddressTail",
                "DSL.Fixed.CheckedMax", "DSL.Fixed.Balances", "DSL.Fixed.Peer")
ALTERED = NEW.replace("total += n", "total += 1")
REFUSED = "could not preserve the behavior of a published method"


def sample(k, old, new, checks="", *, layout_only=False):
    # A fresh pair of DSL modules for each attempt, even when names coincide.
    imports, parts = [], []
    for label, source in zip(("A", "B"), (old, new)):
        parts.append(f"namespace V{k}{label}")
        for line in source.splitlines():
            (imports if line.startswith("import ") else parts).append(line)
        parts.append(f"end V{k}{label}")
    earlier, later = (f"V{k}{label}." + source.split("contract ")[1].split()[0]
                      for label, source in zip(("A", "B"), (old, new)))
    paired = up.views.pair_layout(old)
    projection, claim, proof, witness = up.behavior(earlier, later, address=paired, pairs=paired)
    for version, ns in zip(up.VERSIONS, (earlier, later)):
        layout = up.views.declarations(ns, address=paired, pairs=paired)
        parts.append(layout.replace("FormalEVM.FixedRequest", f"FormalEVM.V{k}.{version}"))
    extend, columns = ("extend_pair_record", "pair_names") if paired else ("extend_record", "field_names")
    # A refused layout cannot supply the projection required by the behavior proof.
    behavior = "" if layout_only else f"""{proof}
example : {claim}True := ⟨{witness}True.intro⟩"""
    parts.append(f"""namespace FormalEVM.V{k}
open IR.Auto.Batch
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
def migrate (a : {earlier}.State) : {later}.State := {extend} a to {later}.State
{projection}
def previous := {columns} {earlier}.State
{checks}
{up.ABI_PROOF}
{behavior}
end FormalEVM.V{k}
""")
    return imports, parts


def check_variants(pairs, *, layout_only=False):
    imports = ["import FormalEVM.IR.Auto.Batch.Extension", "import FormalEVM.IR.Auto.Batch.Behavior"]
    imports.extend("import FormalEVM." + module for module in PAIR_MODULES)
    parts = []
    for k, variant in enumerate(pairs):
        more, body = sample(k, *variant, layout_only=layout_only)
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
    address = CACHE.replace("  state saved, counter : Nat\n  invariant s.counter < 2^160",
                            "  state saved : Nat\n  state counter : address")
    appended = address.replace("  constructor", "  state extra : Nat\n  constructor")
    assert address != CACHE and appended != address
    # A boolean acknowledgement wraps a checked update, even on a flat record.
    def ack(source):
        entry = "external increase(n : uint256)"
        assert source.count(entry) == 1
        return source.replace(entry, entry + " : bool")

    shares = "  view totalShares() : uint256 => s.supply\n"
    assert POOL.count(shares) == POOL.count(" unless max") == POOL.count("emit Transfer(owner, dst, n)") == 1
    with_supply = POOL.replace(shares, shares + shares.replace("totalShares", "totalSupply"))
    implicit = (POOL.replace("shares[dst] += n", "shares[dst] = ?")
                .replace("supply += ax", "supply = ?")
                .replace("supply += minted", "supply = ?")
                .replace("supply -= burned", "supply = ?"))
    assert implicit.count("= ?") == 5
    # Check the interfaces elaborated from the DSL. A mutation must pass
    # exact ABI equality before it can fail the behavior check.
    extended = "#guard Earlier.abi.methods.length == 13\n#guard Later.abi.methods.length == 14"
    same = "#guard Earlier.abi = Later.abi"
    check_variants([(COUNT, NEW), (COUNT, reordered), (event, event), (CACHE, more),
                    (address, appended, same), (ack(COUNT), ack(NEW)), (POOL, with_supply, extended),
                    (POOL, implicit, same)])
    # Even with identical ABI and bounds, an address cannot become a Nat.
    try:
        check_variants([(address, CACHE, same)], layout_only=True)
    except RuntimeError as e:
        reason = "error: slot 1 must retain the type of field counter"
        if str(e).count(reason) != 2 or str(e).count("error: ") != 2:
            raise
    else:
        raise AssertionError("accepted changed storage type in migration or projection")
    mutations = [(COUNT, ALTERED), (COUNT, NEW.replace(getter, getter.replace("s.total", "s.checkpoint"))),
                 (event, event.replace("emit Add(n)", "emit Add(s.total)")),
                 (CACHE, more.replace('s.counter "count"', 's.extra "count"')),
                 (ack(NEW), ack(ALTERED), same),
                 (POOL, POOL.replace(" unless max", ""), same),
                 (POOL, POOL.replace("emit Transfer(owner, dst, n)", "emit Transfer(owner, msg.sender, n)"), same)]
    try:
        check_variants(mutations)
    except RuntimeError as e:
        if str(e).count("error: " + REFUSED) != len(mutations) or str(e).count("error: ") != len(mutations):
            raise
    else:
        raise AssertionError("unexpectedly proved incompatible upgrades")
    print("SharePool 13 to 14 methods passed. Changed unlimited approvals and Transfer logs were rejected.")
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
        *up.MODULES, *up.BEHAVIOR, *PAIR_MODULES, "DSL.Fixed.Contract", "DSL.Fixed.Read")))
    quick()
    if args.linked:
        with TemporaryDirectory() as tmp:
            linked(Path(tmp))
