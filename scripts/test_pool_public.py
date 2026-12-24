"""Drive the public pool module from a directory of DSL files outside the compiler."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_three_pool_rebuild import ROOT, SOURCE, mutate, check_change, images


def check_minima(package):
    """Exercise the exact linked client and peers on both sides of each minimum."""
    from itertools import permutations
    from test_three_pool_views import curve, deployed

    with deployed(package) as (node, pool, lp):
        coins = [f"0x{node.read(pool, 'coins(uint256)', i):040x}" for i in range(3)]
        node.tx(lp, curve.data("set_minter(address)", pool))
        for coin in coins:
            node.tx(coin, curve.data("approve(address,uint256)", pool, curve.MAX))
        amounts = [500_000 * unit for unit in curve.UNIT]
        # The public-module regression renames add_liquidity to contribute.
        node.tx(pool, curve.data("contribute(uint256[3],uint256)", *amounts, 0))

        def check(request, asset, amount, strict, reason):
            before = curve.observe(node, pool, coins, lp)
            assert amount > 0
            reason = reason.encode()
            payload = reason.ljust((len(reason) + 31) // 32 * 32, b"\0")
            error = "0x08c379a0" + curve.words(32, len(reason)) + payload.hex()
            for minimum in (amount + 1, amount, amount - 1, curve.MAX):
                rejected = minimum >= amount if strict else minimum > amount
                result = node.call(pool, request(minimum))
                assert result == ({"revert": error} if rejected else "0x")
                if rejected:
                    receipt = node.tx(pool, request(minimum), success=False)
                    assert not receipt["logs"] and curve.observe(node, pool, coins, lp) == before
            node.tx(pool, request(amount - int(strict)))
            after = curve.observe(node, pool, coins, lp)
            assert after["wallet"][asset] - before["wallet"][asset] == amount

        for i, j in permutations(range(3), 2):
            dx = 1000 * curve.UNIT[i] + 11
            reserves = curve.observe(node, pool, coins, lp)["reserves"]
            dy = curve.quote(reserves, curve.A, curve.FEE, curve.ADMIN_FEE, i, j, dx)["exchange"]
            check(lambda m: curve.data("exchange(int128,int128,uint256,uint256)", i, j, dx, m),
                  j, dy, True, "Exchange resulted in fewer coins than expected")
        for j in range(3):
            out = node.read(pool, "calc_withdraw_one_coin(uint256,int128)", 10**18, j)
            check(lambda m: curve.data("remove_liquidity_one_coin(uint256,int128,uint256)", 10**18, j, m),
                  j, out, False, "Not enough coins removed")


def run(root, linked, anvil=False):
    source = root / SOURCE
    source.mkdir(parents=True)
    public = source / "Public.hence"
    rate = source / "ThreePool.hence"
    original = (ROOT / SOURCE / public.name).read_bytes()
    defaults = (ROOT / SOURCE / rate.name).read_bytes()
    package = root / "delivery"

    def cli(command, *, reject=None):
        args = [sys.executable, "-B", ROOT / "scripts/hence_alpha.py", command, source]
        if command != "explain":
            args.extend([package, "--trust", "native"])
        result = subprocess.run([*args, "--engine", "three-pool-linked"], cwd=root, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject:
            assert result.returncode and reject in result.stdout, result.stdout[-2000:]
            return
        assert result.returncode == 0, result.stdout[-3000:]
        if command == "explain":
            return result.stdout.split("Methods  ")[1].strip().split(", ")
        return json.loads(result.stdout.splitlines()[-1])

    # A directory with just Public.hence selects the default economics.
    public.write_bytes(original.replace(b"view fee()", b"view fee40()"))
    names = cli("explain")
    assert len(names) == 38 and "fee40" in names and "fee" not in names
    # Reuse the old name in the extension. Checking the extension against
    # the stock 38 methods would incorrectly report a duplicate selector.
    rate.write_bytes(defaults.replace(b"}", b"external view fee() = fee }"))
    assert cli("explain") == names + ["fee"]
    public.write_bytes(original)
    cli("explain", reject="duplicate")
    module = source / "Contract.lean"
    module.write_text("invalid")
    cli("explain", reject="local certified modules")
    module.unlink()
    rate.write_bytes(defaults)
    order = mutate(root, rename=True, reorder=True, extend=True)
    # Change only the exchange boundary. Exact single-coin exits must still work.
    inclusive = public.read_bytes()
    strict = inclusive.replace(b'dy >= minimum else "Exchange', b'dy > minimum else "Exchange')
    assert strict != inclusive and strict.count(b"dy >= minimum") == 1
    public.write_bytes(strict)
    assert cli("explain") == order and len(order) == 40
    assert {p.name for p in source.iterdir()} == {public.name, rate.name}
    print("Checked a public module, a split ABI, duplicate rejection and an edited 40-method pool", flush=True)
    if not linked:
        return

    selected = {path: path.read_bytes() for path in (public, rate)}
    built = cli("build")
    assert built == cli("verify")
    for path, frozen in selected.items():
        assert (package / path.name).read_bytes() == path.read_bytes() == frozen
    abi = json.loads((package / "abi.json").read_bytes())
    assert [r["name"] for r in abi if r["type"] == "function"] == order
    assert len([r for r in abi if r["type"] == "event"]) == 12
    check_change(images(ROOT), {k: bytes.fromhex((package / k).read_text()[2:])
                                for k in ("creation.hex", "runtime.hex")}, True, True)
    assert built["scope"] == "ThreePool.Linked+Lifetime+TotalWithChecks"
    if anvil:
        check_minima(package)

    # Change only the rejection predicate, retaining all branch destinations.
    # GT ISZERO -> LT ISZERO. The constructor deploys the stale runtime exactly.
    paths = [package / name for name in ("creation.hex", "runtime.hex")]
    saved = [path.read_bytes() for path in paths]
    guard = bytes.fromhex("51111561")  # MLOAD GT ISZERO PUSH2
    for path, data in zip(paths, saved, strict=True):
        code = bytes.fromhex(data.decode()[2:])
        assert code.count(guard) == 1
        changed = code.replace(guard, bytes.fromhex("51101561"))
        path.write_bytes(b"0x" + changed.hex().encode() + b"\n")
    cli("verify", reject="Tactic `native_decide` evaluated")
    for path, data in zip(paths, saved, strict=True):
        path.write_bytes(data)
    assert public.read_bytes() == strict

    # Same ABI, different economics. Replaying the prior package must fail.
    changed = strict.replace(b"delay > 0", b"delay > 1")
    assert changed != strict
    for edit in (inclusive, changed):
        public.write_bytes(edit)
        cli("verify", reject="Packaged DSL differs")
    print("Replayed the edited public module and rejected a stale delivery", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        anvil = "--anvil" in sys.argv
        run(Path(tmp), "--linked" in sys.argv or anvil, anvil)
