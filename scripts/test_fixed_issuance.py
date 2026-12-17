"""Local caller balances, compound issuance and independent rejection of a misplaced store."""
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


def reject_shifted(package):
    # Change only the mint destination. Rebuild code and all candidate witnesses
    # consistently so that replay against the DSL must detect the discrepancy.
    proposal = views.propose(views.prelude(SOURCE), SOURCE.stem)
    writes = proposal[2].rows["joinPool"]["writes"]
    write, = (w for w in writes if isinstance(w[0], views.fixed_updates.CallerSlot))
    assert write[0].base == 1
    write[0] = views.fixed_updates.CallerSlot(2)
    with patch.object(views, "propose", return_value=proposal):
        wrong = views.generate_package("build", SOURCE, None, "native", SOURCE.read_text())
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
    with chain.anvil() as rpc:
        for path in (shares, issued):
            assert "Timed.Total " in (path / "Expected.lean").read_text()
            assert "Batch.Local.certify " in (path / "Certificate.lean").read_text()
            exercise(rpc, path, path == issued)
    reject_shifted(shares)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
    print("Caller issuance and redemption verified, shifted store rejected")
