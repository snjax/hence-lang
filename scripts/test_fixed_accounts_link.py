"""Re-check three Accounts getters at real Fixed STATICCALL sites, including sync."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import account_package
import fixed_accounts_link as joint
import fixed_views as views

ROOT = views.fixed.ROOT


def client_source():
    example = (ROOT / "examples/fixed/AllowanceQuery.lean").read_text()
    return example.replace("AllowanceQuery", "Units").replace("  view stored()", """
  view issued() : uint256 => readWord s.token "totalSupply" []
  view mine() : uint256 => readWord s.token "balanceOf" [msg.sender]
  view stored()""")


def provider(path):
    source = account_package.model(path)
    accounts = account_package.accounts
    files = accounts.emit(*accounts.infer(source), deploy=True, conserve=True)
    files.update(accounts.statements(source, files, deploy=True, conserve=True, condition=True))
    return files


def exercise(client, book):
    sys.path.insert(0, str(ROOT / "bench"))
    from run import chain, toolchain, word
    from static_forward import create
    toolchain.activate()
    with chain.anvil() as rpc:
        owner, delegate = rpc.call("eth_accounts")[:2]

        def deploy(peer, args=b""):
            code, init = (bytes.fromhex(peer[k + ".hex"]) for k in ("runtime", "creation"))
            return create(rpc, owner, code, init + args)

        token = deploy(book)
        reader = deploy(client, word(int(token, 16)))

        def data(method, *args):
            return rpc.keccak(method.encode())[:10] + b"".join(
                word(int(x, 16) if isinstance(x, str) else x) for x in args).hex()

        def call(target, method, *args):
            tx = {"from": owner, "to": target, "data": data(method, *args), "gas": hex(300000)}
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1"
            return rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})

        def read(method, args, getter, keys, value):
            frame = call(reader, method, *args)
            child, = frame["calls"]
            assert (child["type"], child["from"], child["to"]) == ("STATICCALL", reader, token)
            assert child["input"] == data(getter, *keys)
            assert child["output"] == "0x" + word(value).hex()
            assert frame.get("output", "0x") == ("0x" if method == "sync(address)" else child["output"])

        call(token, "joinPool(uint256)", 71)
        call(token, "send(address,uint256)", delegate, 16)
        call(token, "approve(address,uint256)", reader, 44)
        read("issued()", [], "totalSupply()", [], 71)
        read("mine()", [], "balanceOf(address)", [owner], 55)
        for keys, n in (([owner, reader], 44), ([reader, owner], 0)):
            read("live(address,address)", keys, "allowance(address,address)", keys, n)
        read("sync(address)", [owner], "allowance(address,address)", [owner, reader], 44)
        assert rpc.query({"from": owner, "to": reader, "data": data("stored()")}) == (True, "0x" + word(44).hex())
        print("Checked five STATICCALL traces and the cached external allowance")


def wrong_arity(folder, item):
    wrong = folder / "Different.lean"
    wrong.write_text("""import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Different (s, msg) {
  state issued : Nat
  state credits : Nat[address]
  invariant sumsTo s.credits s.issued
  view totalSupply() : uint256 => s.issued
  view balanceOf(who : address) : uint256 => s.credits who
  view allowance(who : address) : uint256 => s.credits who
}
""")
    other = provider(wrong)
    try:
        joint.replay(item, other, "native")
    except SystemExit as exc:
        if "requests ⊆" not in str(exc) or "is false" not in str(exc):
            raise
    else:
        raise AssertionError("accepted a same-name getter missing the second address")
    print("Rejected same-name account getter with a different ABI")


def run(folder, prebuilt, live):
    if not prebuilt:
        views.build_modules(*views.MIXED, *joint.MODULES)
    client = folder / "Units.lean"
    source = client_source()
    client.write_text(source)
    files = views.generate_package("build", client, folder / "client", "native", source, mixed_built=True)
    item = source, client.stem, files
    book = provider(ROOT / "examples/fixed/Permissions.lean")
    proof, audit = joint.replay(item, book, "native")
    statement = proof.split("def Joint : Prop", 1)[1].split("#eval", 1)[0]
    for clause in ("Checked", "AccountPeer.Values", "Remote.Local.Serves", "Timed.TotalWithCatalog",
                   "FixedPeers", "Interfaces"):
        assert clause in statement, clause
    assert audit["policy"] == "native"
    assert {a["name"].split(".")[1] for a in audit["additional"]} == {"Client", "AccountLink"}
    print("Verified Fixed client and Accounts provider including supply, balances and allowances")
    if live:
        exercise(files, book)
    wrong_arity(folder, item)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    options = parser.parse_args()
    with TemporaryDirectory() as temp:
        run(Path(temp), options.prebuilt, options.anvil)
