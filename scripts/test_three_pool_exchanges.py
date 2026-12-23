"""Add a separate strict swap in the DSL and check both sets of emitted paths."""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_three_pool_rebuild import ROOT, SOURCE, check_linked_trust, images, stage


def add_exchange(root):
    path = root / SOURCE / "Public.hence"
    text = path.read_text()
    first = text[text.index("  external exchange("):text.index("  external remove_liquidity(")]
    second = (first.replace("exchange(", "exchange_strict(")
              .replace("dx: UInt, minimum: UInt", "minimum: UInt, dx: UInt")
              .replace("dy >= minimum", "dy > minimum")
              .replace("Exchange resulted in fewer coins than expected", "Strict output limit"))
    marker = "  external apply_new_fee("
    assert text.count(marker) == 1 and "Strict output limit" in second
    path.write_text(text.replace(marker, second + marker))


def simulate(root):
    """Deploy the client and both kinds of peers from the verified implementation."""
    from test_three_pool_views import curve, deployed

    package = root / "Anvil"
    package.mkdir(exist_ok=True)
    for name, image in images(root).items():
        (package / name).write_text("0x" + image.hex())
    for peer in ("token", "curve_lp"):
        name = peer + ".runtime.hex"
        (package / name).write_bytes((root / "backend" / name).read_bytes())
    with deployed(package) as (node, pool, lp):
        coins = [f"0x{node.read(pool, 'coins(uint256)', i):040x}" for i in range(3)]
        node.tx(lp, curve.data("set_minter(address)", pool))
        for coin in coins:
            node.tx(coin, curve.data("approve(address,uint256)", pool, curve.MAX))
        node.tx(pool, curve.data("add_liquidity(uint256[3],uint256)", *[500_000 * u for u in curve.UNIT], 0))
        topic = "0x" + curve.keccak256(b"TokenExchange(address,int128,uint256,int128,uint256)").hex()
        for i, j in permutations(range(3), 2):
            for strict in (True, False):
                name = "exchange_strict" if strict else "exchange"
                sig = name + "(int128,int128,uint256,uint256)"
                before = curve.observe(node, pool, coins, lp)
                dx = 1000 * curve.UNIT[i] + 11
                price = curve.quote(before["reserves"], curve.A, curve.FEE, curve.ADMIN_FEE, i, j, dx)
                dy = price["exchange"]

                def swap(bound):
                    return curve.data(sig, i, j, *([bound, dx] if strict else [dx, bound]))

                # At equality, strict must fail and inclusive must pay out.
                rejected = swap(dy if strict else dy + 1)
                message = b"Strict output limit" if strict else b"Exchange resulted in fewer coins than expected"
                payload = message.ljust((len(message) + 31) // 32 * 32, b"\0")
                error = "0x08c379a0" + curve.words(32, len(message)) + payload.hex()
                assert node.call(pool, rejected) == node.call(pool, swap(curve.MAX)) == {"revert": error}
                assert not node.tx(pool, rejected, success=False)["logs"]
                assert curve.observe(node, pool, coins, lp) == before
                event = node.tx(pool, swap(dy - 1 if strict else dy))["logs"][-1]
                assert event["address"] == pool and event["topics"] == [topic, "0x" + curve.words(node.sender)]
                assert event["data"] == "0x" + curve.words(i, dx, j, dy)
                after = curve.observe(node, pool, coins, lp)
                expected = before["reserves"].copy()
                expected[i] += dx
                expected[j] -= dy + price["admin"]
                assert after["reserves"] == expected
                assert after["wallet"][i] == before["wallet"][i] - dx
                assert after["wallet"][j] == before["wallet"][j] + dy
    print("Both exchanges matched all six pairs, arguments, limits, rollback, events and reserves.")


REPLAY = """
import Hence.ThreePool.Exchange
namespace Hence.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof IR.Auto.FrameProof.Remote.Sequence DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
#guard methods.length == 39
#guard (pick methods tradeRows).map (·.header.name) == ["exchange", "exchange_strict"]
#guard tradeBodies.length == 2
example : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods tradeRows) (pick tags tradeRows) (tradeBodies.take 1) = false := by
  rw [destinations]
  verify_sequence_paths
example : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods tradeRows) (pick tags tradeRows) tradeBodies.reverse = false := by
  rw [destinations]
  verify_sequence_paths
end Hence.ThreePool
"""


def check_paths(root):
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"],
                   text=True, input=REPLAY, cwd=root, check=True)
    print("Both exchange paths verified. A missing row and reversed traces were rejected.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also certify the complete pool and all peers")
    parser.add_argument("--anvil", action="store_true", help="run both methods against the integer oracle")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="three-pool-exchanges-", dir=ROOT.parent) as tmp:
        root = Path(tmp)
        stage(root)
        add_exchange(root)
        if args.linked:
            proof = root / "Linked.lean"
            subprocess.run([sys.executable, "-Bu", "scripts/verify_three_pool.py", SOURCE, "Pool",
                            "--rebuild", "--link-peers", proof, "--native-images"], cwd=root, check=True)
            check_linked_trust(proof, True)
        else:
            subprocess.run([sys.executable, "-Bu", "backend/three_pool.py", "--write"], cwd=root, check=True)
            subprocess.run(["lake", "build", "Hence.ThreePool.Exchange"], cwd=root, check=True)
        check_paths(root)
        if args.anvil:
            simulate(root)


if __name__ == "__main__":
    main()
