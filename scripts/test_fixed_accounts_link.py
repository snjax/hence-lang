"""Check linked Accounts getters and delegated actions through real Fixed clients."""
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


def exercise(client, book, *, spend=None):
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

        def call(target, method, *args, ok=True):
            tx = {"from": owner, "to": target, "data": data(method, *args), "gas": hex(300000)}
            receipt = rpc.send(tx)
            assert receipt["status"] == hex(int(ok))
            if not ok:
                assert receipt["logs"] == []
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
        if spend:
            method, getter, unlimited = spend
            maximum = (1 << 256) - 1

            def check(target, method, expected, *args):
                tx = {"from": owner, "to": target, "data": data(method, *args)}
                assert rpc.query(tx) == (True, "0x" + word(expected).hex()), (method, expected)

            def take(n, *, paid, limit, cached, ok=True):
                frame = call(reader, method, n, ok=ok)
                child, = frame["calls"]
                assert (child["type"], child["from"], child["to"]) == ("CALL", reader, token)
                assert child["input"] == data("transferFrom(address,address,uint256)", owner, reader, n)
                assert child.get("output", "0x") == ("0x" + word(1).hex() if ok else "0x")
                check(token, "totalSupply()", 71)
                check(token, "balanceOf(address)", 55 - paid, owner)
                check(token, "balanceOf(address)", paid, reader)
                check(token, "allowance(address,address)", limit, owner, reader)
                check(token, "allowance(address,address)", 0, reader, owner)
                check(token, "allowance(address,address)", 99, owner, delegate)
                check(reader, getter, cached)

            call(token, "approve(address,uint256)", delegate, 99)
            take(1, paid=0, limit=0, cached=0, ok=False)
            call(token, "approve(address,uint256)", reader, 10)
            take(7, paid=7, limit=3, cached=7)
            take(4, paid=7, limit=3, cached=7, ok=False)
            call(token, "approve(address,uint256)", reader, maximum)
            take(49, paid=7, limit=maximum, cached=7, ok=False)
            take(48, paid=55, limit=maximum if unlimited else maximum-48,
                 cached=48 if getter == "stored()" else 55)
            if getter == "stored()":
                check(reader, "balance()", 55)
            print(f"Checked five delegated CALL traces via {method} with unlimited={unlimited}")
            return
        call(token, "approve(address,uint256)", reader, 44)
        read("issued()", [], "totalSupply()", [], 71)
        read("mine()", [], "balanceOf(address)", [owner], 55)
        for keys, n in (([owner, reader], 44), ([reader, owner], 0)):
            read("live(address,address)", keys, "allowance(address,address)", keys, n)
        read("sync(address)", [owner], "allowance(address,address)", [owner, reader], 44)
        assert rpc.query({"from": owner, "to": reader, "data": data("stored()")}) == (True, "0x" + word(44).hex())
        print("Checked five STATICCALL traces and the cached external allowance")


def reject(item, other, group):
    try:
        joint.replay(item, other, "native")
    except SystemExit as exc:
        if f"{group} ⊆" not in str(exc) or "is false" not in str(exc):
            raise
    else:
        raise AssertionError(f"accepted an incompatible account ABI in {group}")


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
    reject(item, provider(wrong), "queries")
    print("Rejected same-name account getter with a different ABI")


def check_joint(folder, client, book, live, spend=None):
    source = client.read_text()
    files = views.generate_package("build", client, folder / "client", "native", source, mixed_built=True)
    item = source, client.stem, files
    proof, audit = joint.replay(item, book, "native")
    assert "Remote.TotalImage.scanned" in proof
    statement = proof.split("def Joint : Prop", 1)[1].split("#eval", 1)[0]
    for clause in ("Checked", "AccountPeer.Values", "AccountPeer.Effects", "Remote.Local.Serves",
                   "Timed.TotalWithCatalog", "FixedPeers", "Interfaces"):
        assert clause in statement, clause
    assert audit["policy"] == "native"
    assert {a["name"].split(".")[1] for a in audit["additional"]} == {"Client", "AccountLink"}
    print(f"Verified {client.stem} with the certified Accounts provider")
    if live:
        exercise(files, book, spend=spend)
    return item


def check_scan():
    # Serves only establishes that execution is modeled. In particular, the loop
    # can exhaust gas. Correct values and updates still require independent proofs.
    views.fixed._lake("env", "lean", "--trust=0", "--stdin", source="""
import FormalEVM.IR.Auto.Remote.Scanned
import FormalEVM.IR.Auto.Remote.Local.Selectors
open FormalEVM FormalEVM.IR.Auto.FrameProof
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def longPath : EVM.Bytes := List.replicate 385 0x5b ++ [0]
def cycle : EVM.Bytes := [0x5b,0x5f,0x56]
example : Remote.Local.check longPath 384 = false := by native_decide
example : Remote.Local.check cycle 384 = false := by native_decide
example (hs : List DSL.Fixed.Header) : Remote.Local.Serves hs longPath :=
  Remote.Local.servesAll (Remote.TotalImage.scanned (by decide +kernel))
example (hs : List DSL.Fixed.Header) : Remote.Local.Serves hs cycle :=
  Remote.Local.servesAll (Remote.TotalImage.scanned (by decide +kernel))
""")


def run(folder, prebuilt, live):
    if not prebuilt:
        views.build_modules(*views.MIXED, *joint.MODULES)
    check_scan()
    client = folder / "Units.lean"
    client.write_text(client_source())
    examples = ROOT / "examples/fixed"
    permissions = examples / "Permissions.lean"
    book = provider(permissions)
    item = check_joint(folder, client, book, live)
    check_joint(folder, examples / "Collection.lean", book, live, ("collect(uint256)", "stored()", True))
    finite = folder / "Finite.lean"
    finite.write_text(permissions.read_text().replace("Permissions", "Finite").replace(" unless max", ""))
    depositor = check_joint(folder, examples / "Deposits.lean", provider(finite), live,
                            ("deposit(uint256)", "deposited()", False))
    silent = folder / "Silent.lean"
    silent.write_text(finite.read_text().replace("Finite", "Silent").replace(" : bool =>", " =>"))
    reject(depositor, provider(silent), "calls")
    print("Rejected the right selector with no bool return")
    wrong_arity(folder, item)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    options = parser.parse_args()
    with TemporaryDirectory() as temp:
        run(Path(temp), options.prebuilt, options.anvil)
