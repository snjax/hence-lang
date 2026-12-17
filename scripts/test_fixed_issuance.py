"""Local issuance to the caller or an address argument, checked against deployed storage."""
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as views
from allowance_fixture import ROOT, chain, create, encode, hexfile, word
from scenario import MAX
from test_fixed_views import priced

SOURCE = ROOT / "examples/fixed/Shares.lean"
METHODS = {"totalSupply()", "balanceOf(address)", "joinPool(uint256)", "leavePool(uint256)", "send(address,uint256)"}


MANAGED = """import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Managed (s, msg) {
  state manager : address
  state units : Nat[address]
  state supply : Nat
  invariant sumsTo s.units s.supply
  event Granted(indexed address, indexed address, uint256)
  constructor() => return {manager := msg.sender}
  view totalSupply() : uint256 => s.supply
  view balanceOf(owner : address) : uint256 => s.units owner
  external grant(sponsor : address, n : uint256, dst : address) : bool => do
    require (msg.sender = s.manager)
    update s { units[dst] += n, supply = ? }
    emit Granted(sponsor, dst, n)
  external revoke(owner : address, n : uint256) => do
    require (msg.sender = s.manager)
    update s { units[owner] = ?, supply -= n }
}
"""


def variant():
    return (SOURCE.read_text().replace("contract Shares", "contract Issuance")
            .replace("state total : Nat", "state base, total : Nat")
            .replace("invariant sumsTo s.balance s.total",
                     "invariant sumsTo s.balance (s.base + s.total)\n  event Minted(indexed address, uint256)")
            .replace("joinPool(n : uint256) =>", "grant(n : uint256) : bool =>")
            .replace("leavePool(n : uint256) =>", "take(n : uint256) : bool =>")
            .replace("total += n }", "total = ? }\n    emit Minted(msg.sender, n)")
            .replace("balance[msg.sender] -= n, total", "balance[msg.sender] = ?, total")
            .replace("balance[dst] += n", "balance[dst] = ?"))


def exercise(rpc, package, typed):
    alice, bob = rpc.call("eth_accounts")[:2]
    runtime, creation = (hexfile(package / f"{name}.hex") for name in ("runtime", "creation"))
    addr = create(rpc, alice, runtime, creation)
    mint, burn = ("grant", "take") if typed else ("joinPool", "leavePool")
    topic = rpc.keccak(b"Minted(address,uint256)")

    def tx(sender, sig, *args):
        return {"to": addr, "from": sender, "gas": hex(500_000),
                "data": rpc.keccak(sig.encode())[:10] + encode(args)}

    def step(sender, name, args, a, b, success=True):
        sig = name + ("(address,uint256)" if name == "send" else "(uint256)")
        call = tx(sender, sig, *args)
        result = word(1) if success and typed and name != "send" else ""
        assert rpc.query(call) == (success, "0x" + result)
        receipt = rpc.send(call)
        assert receipt["status"] == hex(int(success))
        expected = []
        if success and typed and name == mint:
            expected = [(addr, [topic, "0x" + word(sender)], "0x" + word(args[0]))]
        assert [(e["address"], e["topics"], e["data"]) for e in receipt["logs"]] == expected
        for read, n in [(tx(alice, "totalSupply()"), a + b), (tx(bob, "balanceOf(address)", alice), a),
                        (tx(alice, "balanceOf(address)", bob), b)]:
            assert rpc.query(read) == (True, "0x" + word(n)), (name, args, read, n)

    step(alice, mint, (MAX,), MAX, 0)
    step(bob, mint, (1,), MAX, 0, False)  # Individual balance fits, supply would overflow.
    step(alice, "send", (bob, 5), MAX - 5, 5)
    step(bob, burn, (6,), MAX - 5, 5, False)
    step(bob, "send", (bob, 5), MAX - 5, 5)
    step(bob, "send", (bob, 6), MAX - 5, 5, False)
    step(bob, burn, (5,), MAX - 5, 0)
    step(alice, burn, (MAX - 5,), 0, 0)
    step(bob, mint, (0,), 0, 0)
    step(bob, mint, (2,), 0, 2)


def exercise_managed(rpc, package):
    admin, bob, sponsor = rpc.call("eth_accounts")[:3]
    addr = create(rpc, admin, hexfile(package / "runtime.hex"), hexfile(package / "creation.hex"))
    topic = rpc.keccak(b"Granted(address,address,uint256)")
    last = 2**160 - 1
    balances = {admin: 0, bob: 0, sponsor: 0, last: 0}

    def tx(sender, sig, *args):
        return {"to": addr, "from": sender, "gas": hex(500_000),
                "data": rpc.keccak(sig.encode())[:10] + encode(args)}

    def step(sender, owner, delta, success=True):
        call = (tx(sender, "grant(address,uint256,address)", sponsor, delta, owner) if delta > 0
                else tx(sender, "revoke(address,uint256)", owner, -delta))
        result = word(1) if success and delta > 0 else ""
        assert rpc.query(call) == (success, "0x" + result)
        trace = rpc.call("debug_traceCall", call, "latest", {"disableStorage": True})["structLogs"]
        keys = {int(s["stack"][-1], 16) for s in trace if s["op"] == "SSTORE"}
        if int(word(owner), 16) > last:  # Reject dirty high bits before evaluating business rules.
            assert trace[-1]["op"] == "REVERT" and not any(s["op"] in ("SLOAD", "SSTORE") for s in trace)
        expected = []
        if success:
            assert keys == {1, 2 + int(word(owner), 16)}
            balances[owner] += delta
            if delta > 0:
                expected = [([topic, "0x" + word(sponsor), "0x" + word(owner)], "0x" + word(delta))]
        receipt = rpc.send(call)
        assert receipt["status"] == hex(int(success))
        assert [(e["topics"], e["data"]) for e in receipt["logs"]] == expected
        assert rpc.query(tx(bob, "totalSupply()")) == (True, "0x" + word(sum(balances.values())))
        for who, balance in balances.items():
            assert rpc.query(tx(admin, "balanceOf(address)", who)) == (True, "0x" + word(balance))

    dirty = int(bob, 16) + 2**160
    step(bob, bob, 3, False)
    step(admin, bob, 3)
    step(admin, admin, 2)
    step(admin, dirty, 1, False)
    step(admin, dirty, -1, False)
    step(admin, last, 5)
    step(bob, bob, -1, False)
    step(admin, bob, -4, False)
    step(admin, bob, -3)
    step(admin, last, -5)


def reject_shifted(source, package, method, before, after):
    # Change only the mint destination. Rebuild code and all candidate witnesses
    # consistently so that replay against the DSL must detect the discrepancy.
    proposal = views.propose(views.prelude(source), source.stem)
    writes = proposal[2].rows[method]["writes"]
    write, = (w for w in writes if w[0] == before)
    write[0] = after
    with patch.object(views, "propose", return_value=proposal):
        wrong = views.generate_package("build", source, None, "native", source.read_text())
    assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
    assert wrong["abi.json"] == (package / "abi.json").read_text()
    try:
        views.replay(wrong, "native")
    except SystemExit as exc:
        lines = wrong["Certificate.lean"].splitlines()
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error:", str(exc))
        if not errors or any(file != "Certificate.lean" or
                             "replay_address_updates" not in lines[int(n)-1] for file, n in errors):
            raise
    else:
        raise AssertionError("accepted a misplaced mint")


def check(root):
    shares = root / "shares"
    priced("build", SOURCE, shares, METHODS, "native")
    other, issued = root / "Issuance.lean", root / "issued"
    other.write_text(variant())
    views.run("build", other, issued, "native", optimize=True)
    managed, grants = root / "Managed.lean", root / "managed"
    managed.write_text(MANAGED)
    views.run("build", managed, grants, "native")
    with chain.anvil() as rpc:
        for path in (shares, issued, grants):
            assert "Timed.Total " in (path / "Expected.lean").read_text()
            assert "Batch.Local.certify " in (path / "Certificate.lean").read_text()
        for path in (shares, issued):
            exercise(rpc, path, path == issued)
        exercise_managed(rpc, grants)
    slot = views.fixed_updates.BookSlot
    reject_shifted(SOURCE, shares, "joinPool", slot(1), slot(2))
    reject_shifted(managed, grants, "grant", slot(2, 2), slot(2, 0))  # sponsor instead of dst
    source = views.prelude(managed)
    try:
        views.propose(source.replace("revoke(owner : address", "revoke(owner : uint256"), "Managed")
    except RuntimeError as exc:
        if "unsupported update source" not in str(exc) or ".units" not in str(exc):
            raise
    else:
        raise AssertionError("accepted a uint256 as an address key")
    try:
        views.propose(source.replace("    update s { units[dst]",
                                     "    require (s.units sponsor ≤ n)\n    update s { units[dst]"), "Managed")
    except ValueError as exc:
        if "multiple dynamic balance keys" not in str(exc):
            raise
    else:
        raise AssertionError("scheduled potentially aliased keys as independent")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
    print("Caller and managed issuance verified, misplaced and mistyped stores rejected")
