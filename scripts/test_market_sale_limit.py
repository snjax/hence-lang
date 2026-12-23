"""Compile independent lower and upper price bounds through the full Market link."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

import market_fee
import verify_market as package
from test_hence_market import hence
from test_market_floor import FLAGS, SOURCE, original
from test_market_trade import live_market, market

NAME = "ExchangeActions.hence"
BASE = package.read(SOURCE, package.SOURCES)
BOUNDS = ((b"eth >= minEth", b"eth > minEth"), (b"sold <= maxTokens", b"sold < maxTokens"))


def edit(mask):
    source = BASE[NAME]
    for index, (a, b) in enumerate(BOUNDS):
        if mask & (1 << index):
            assert b"require " + a + b"\n" in source
            source = source.replace(b"require " + a + b"\n", b"require " + b + b"\n", 1)
    return source


def exercise():
    plans = market.trade_plans([edit(i).decode() for i in range(4)])
    reference = original("runtime.hex")
    outputs = []
    for i, plan in enumerate(plans):
        code, labels, _ = market.link_runtime(plan, fixed_seed=True)
        if not i:
            assert code == reference
        assert len(code) == len(reference) + i.bit_count(), (i, len(code))
        for path, pc, loose, tight in (("tokenInput", "tiPrice", "11", "1015"),
                                        ("tokenOutput", "toPrice", "10", "1115")):
            strict = bool(i & (1 if path == "tokenInput" else 2))
            assert [x["strict"] for x in plan["direct"] if x["path"] == path] == [strict] * 2
            assert code[labels[pc]:].startswith(bytes.fromhex("5b80602435" + (tight if strict else loose) + "603f57"))
        outputs.append(code)
    return outputs


def specialize():
    # A local rename must not affect price inference. Check that the compiler
    # changes only the two direct transitions, leaving the route policy alone.
    selected = edit(3).replace(b"minEth", b"minimumWei").replace(b"maxTokens", b"maximumInput")
    files = BASE | {NAME: selected}
    wanted, local = market_fee.operands(files, model=True)
    assert wanted == (*local[:5], 1, 1) and local[5:] == (0, 0)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        folder = root / market_fee.TEMPLATE.parent
        package.write(BASE, folder)
        market_fee.configure(root, wanted, local)
        assert package.read(folder, package.SOURCES) == BASE | {NAME: edit(3)}
    malformed = edit(3).replace(b"require sold < maxTokens", b"require sold < eth")
    with TestCase().assertRaisesRegex(ValueError, "shared token sale bound"):
        market_fee.operands(BASE | {NAME: malformed}, model=True)
    return files


def boundary(code, mask):
    gas = []
    with live_market(code) as (v1, rpc, m):
        user, token, pool = m.users[0], m.t[0], m.p[0]

        def tx(target, name, args, value=0):
            return {"from": v1.address(user), "to": v1.address(target), "data": v1.calldata(m.s, name, args),
                    "value": hex(value), "gas": hex(1_000_000)}

        cash = 10**9
        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                      tx(pool, "addLiquidity", [0, cash, v1.FUTURE], cash)):
            assert rpc.send(setup)["status"] == "0x1"
        sold, paid = 3, 2
        for output in (False, True):
            strict = mask & (2 if output else 1)
            amount, quote = (paid, sold) if output else (sold, paid)
            assert v1.quote(output, cash, cash, amount) == quote
            for variant in ("Swap", "Transfer"):
                name = "tokenToEth" + variant + ("Output" if output else "Input")
                for delta in (-1, 0, 1):
                    args = [amount, quote + delta, v1.FUTURE]
                    if variant == "Transfer":
                        args.append(m.users[1])
                    ok = (delta > 0 if output else delta < 0) or (delta == 0 and not strict)
                    with v1.isolated(rpc):
                        request = tx(pool, name, args)
                        assert rpc.query(request) == (v1.result(quote) if ok else v1.REVERT)
                        receipt = rpc.send(request)
                        assert int(receipt["status"], 16) == bool(receipt["logs"]) == ok
                        eth = int(rpc.call("eth_getBalance", v1.address(pool), "latest"), 16)
                        assert eth == cash - (paid if ok else 0)
                        tokens = rpc.query(tx(token, "balanceOf", [pool]))
                        assert tokens == v1.result(cash + (sold if ok else 0))
                        if delta:
                            gas.append(int(receipt["gasUsed"], 16))
    return gas


def certify(work, files, expected):
    source, out = work / "edited", work / "package"
    package.write(files, source)
    assert "Token sales  eth > minEth, sold < maxTokens" in hence(work, "explain", source, *FLAGS)
    checked = None
    for op in ("build", "verify"):
        report = json.loads(hence(work, op, source, out, *FLAGS).splitlines()[-1])
        assert report["scope"] == "Market.ModelDelivery" and report["trust"]["policy"] == "native"
        assert report["tokenSaleBounds"] == {"minEth": ">", "maxTokens": "<"}
        assert checked is None or checked == report
        checked = report
    delivered = package.read(out, package.FILES)
    assert {name: delivered[name] for name in package.SOURCES} == files
    assert checked["sha256"] == {name: hashlib.sha256(data).hexdigest() for name, data in delivered.items()}
    assert tuple(package.images(delivered))[1] == expected
    for name in package.IMAGES:
        (out / name).write_text("0x" + original(name).hex() + "\n")
    stale = hence(work, "verify", source, out, *FLAGS, reject=True)
    assert "type mismatch" in stale.lower(), stale
    print("Replayed Market.ModelDelivery with both strict sale bounds and rejected the original images.")
    print("Certificate SHA256", checked["trust"]["sourceProofSHA256"])
    print("Package SHA256", json.dumps(checked["sha256"], sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--model", action="store_true")
    args = parser.parse_args()
    images = exercise()
    files = specialize()
    if args.anvil:
        baseline = boundary(images[0], 0)
        for i, image in enumerate(images[1:], 1):
            assert boundary(image, i) == [g + (3 if i & (1 if j < 4 else 2) else 0)
                                          for j, g in enumerate(baseline)]
    if args.model:
        with TemporaryDirectory() as tmp:
            certify(Path(tmp), files, images[3])
    print("Checked shared minimum and maximum sale comparisons")
