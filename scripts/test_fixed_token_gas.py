"""Check conditional --gas estimates against --funded and real Cancun calls."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_funding
import fixed_token_link
from allowance_fixture import ROOT, chain, encode, hexfile, word
from fixed_token_fixture import TokenFixture
from test_fixed_funding import bound_transaction, budgets, check_trace
from test_fixed_views import compiler, priced

CLIENT = ROOT / "examples/fixed/Collection.lean"
ABI = {"stored()": ("view", ["uint256"]), "balance()": ("view", ["uint256"]),
       "collect(uint256)": ("nonpayable", [])}


def plans(src, folder, gas):
    token = hexfile(ROOT / "backend/token.runtime.hex")
    assert gas["token"]["runtime"] == {"bytes": len(token), "sha256": sha256(token).hexdigest()}
    assert gas["token"]["effects"] == "FormalEVM.FixedGas.tokenEffects"
    plan = {m["signature"]: m["frame"] for m in gas["methods"] if "prediction" in m}
    files = {p.name: p.read_text() for p in folder.iterdir()}
    funded = fixed_funding.proposal(src.read_text(), src.stem, files)
    assert plan == {n: c for names, costs in funded for n, c in zip(names, costs, strict=True)}
    return plan


def collection(rpc, folder, plan):
    f = TokenFixture(rpc, folder, ABI)
    payer = rpc.call("eth_accounts")[1]
    client = f.install(f.deployer, f.token)
    f.fund(payer, 200)
    f.approve(payer, client, 100)
    for method, args, reply in (("balance()", [], "0x"+word(0)), ("collect(uint256)", [11], "0x"),
                                ("balance()", [], "0x"+word(11))):
        data = f.tags[method.partition("(")[0]] + encode(args)
        tx = bound_transaction(payer, client, data, plan[method])
        assert rpc.query(tx) == (True, reply)
        assert check_trace(rpc, method, tx, plan[method], 1) == int(bool(args))
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1"
        assert chain.logs(receipt) == ([f.event("Transfer", payer, client, 11)] if args else [])
    assert rpc.query({"to": client, "data": f.tags["stored"]}) == (True, "0x"+word(11))


def reject_staticcall(folder):
    # Change both images so the constructor is still consistent with runtime.
    code = hexfile(folder / "runtime.hex")
    bad = code.replace(bytes.fromhex("5afa"), bytes.fromhex("5af1"), 1)
    assert bad != code
    for name in ("creation.hex", "runtime.hex"):
        image = hexfile(folder / name)
        assert image.endswith(code)
        (folder / name).write_text((image[:-len(code)]+bad).hex()+"\n")
    out = StringIO()
    try:
        with redirect_stdout(out):
            compiler.run("verify", CLIENT, folder, None, gas=True)
    except ValueError as exc:
        assert "runtime.hex differs from local compilation" in str(exc), exc
        assert '"gas":' not in out.getvalue()
    else:
        raise AssertionError("an altered STATICCALL received a frame bound")


def mixed(work):
    # ABI shapes match totalSupply and transfer. Different names must still be unknown.
    src = work / CLIENT.name
    src.write_text(CLIENT.read_text().replace("interface Asset {", """interface Asset {
  view count() : uint256
  external settle(address, uint256) : bool""").replace("  view stored()", """  view index() : uint256 => readFrom s.token Asset.count()
  external record(n : uint256) => do
    requireTrue s.token Asset.settle(msg.sender, n)
    update s { last = n }
  external sync() => do
    let amount ← readFrom s.token Asset.balanceOf(msg.self)
    update s { last = amount }
  view stored()"""))
    gas = priced("build", src, work / "Mixed", set(ABI) | {"sync()"}, "native")
    methods = {m["signature"]: m for m in gas["methods"]}
    for name in ("index()", "record(uint256)"):
        assert "prediction" not in methods[name] and methods[name]["status"] == "unknown"
    sync = methods["sync()"]
    assert sync["prediction"] == "PredictedReads" and not sync["view"]
    assert sync["requests"] == ["balanceOf(address)"]


def multiread(work):
    # The second ABI uses both a method argument and the client's address.
    # A flat list of headers would misprice this method and the next one.
    src = work / CLIENT.name
    src.write_text(CLIENT.read_text().replace("interface Asset {", """interface Asset {
  view allowance(address, address) : uint256""").replace("  view balance()", """  view unapproved(owner : address) : uint256 => do
    let amount ← readFrom s.token Asset.balanceOf(owner)
    let approved ← readFrom s.token Asset.allowance(owner, msg.self)
    let remaining ← checked (amount - approved)
    return remaining
  view balance()"""))
    folder = work / "Multi"
    method = "unapproved(address)"
    abi = ABI | {method: ("view", ["uint256"])}
    gas = priced("build", src, folder, set(abi), "native")
    reads = {m["signature"]: m["requests"] for m in gas["methods"]
             if m.get("prediction") == "PredictedReads"}
    assert reads == {method: ["balanceOf(address)", "allowance(address,address)"],
                     "balance()": ["balanceOf(address)"]}
    plan = plans(src, folder, gas)
    proof = work / "Multi.lean"
    fixed_token_link.link(src, folder, proof, trust="native", funded=True)
    assert budgets(proof.read_text()) == plan
    with chain.anvil() as rpc:
        f = TokenFixture(rpc, folder, abi)
        owner = rpc.call("eth_accounts")[1]
        client = f.install(f.deployer, f.token)
        f.fund(owner, 200)
        f.approve(owner, client, 70)
        data = f.tags["unapproved"] + word(owner)
        tx = bound_transaction(f.deployer, client, data, plan[method])
        assert rpc.query(tx) == (True, "0x"+word(130))
        assert check_trace(rpc, method, tx, plan[method], 2) == 0


def swaps(work):
    from test_fixed_role_funding import METHODS, exercise
    src = CLIENT.with_name("DistinctMarket.lean")
    folder = work / "Market"
    gas = priced("build", src, folder, set(METHODS), "native")
    for m in gas["methods"]:
        assert m["prediction"] == "PredictedMoves"
        assert m["requests"] == ["balanceOf(address)", "balanceOf(address)",
                                 "transferFrom(address,address,uint256)",
                                 "balanceOf(address)", "transfer(address,uint256)"]
    plan = plans(src, folder, gas)
    with chain.anvil() as rpc:
        exercise(rpc, folder, plan)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--swaps", action="store_true", help="also check mixed calls to two tokens")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        folder = work / "Client"
        gas = priced("build", CLIENT, folder, set(ABI))
        assert gas == priced("verify", CLIENT, folder, set(ABI))
        assert [(m["signature"], m["prediction"], m["requests"]) for m in gas["methods"]
                if "prediction" in m] == [
            ("balance()", "PredictedReads", ["balanceOf(address)"]),
            ("collect(uint256)", "PredictedMoves", ["transferFrom(address,address,uint256)"])]
        plan = plans(CLIENT, folder, gas)
        with chain.anvil() as rpc:
            collection(rpc, folder, plan)
        reject_staticcall(folder)
        mixed(work)
        multiread(work)
        if args.swaps:
            swaps(work)


if __name__ == "__main__":
    main()
