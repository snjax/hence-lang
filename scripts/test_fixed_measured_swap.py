"""Guard a payment with arithmetic over two previous STATICCALL return values."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_roles
import fixed_views
from backend.fixed_sends import Send
from test_fixed_sends import BASE, reject
from test_market import rejected

SOURCE = BASE / "MeasuredSwap.lean"


def launch(rpc, package, *, book=None, deploy_gas=500_000, token_package=None):
    from allowance_fixture import ROOT, create, encode, hexfile, word
    from fixed_token_fixture import TokenChain
    f = TokenChain(rpc)
    owner = f.deployer
    if token_package is None:
        mint = "0x"+hexfile(ROOT / "backend/token.creation.hex").hex()
    else:
        from backend.generate import SUPPLY
        assert book is None
        init = hexfile(token_package / "creation.hex") + bytes.fromhex(word(SUPPLY))
        runtime = hexfile(token_package / "runtime.hex")

    def token():
        if token_package is not None:
            return create(rpc, owner, runtime, init, gas=1_000_000)
        address = rpc.send(dict(f.base, data=mint))["contractAddress"]
        assert rpc.call("eth_getCode", address, "latest") == "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex()
        return address

    a = token() if book is None else create(
        rpc, owner, hexfile(book / "runtime.hex"), hexfile(book / "creation.hex"))
    b = token()
    assert a != b
    pool = create(rpc, owner, hexfile(package / "runtime.hex"),
                  hexfile(package / "creation.hex")+bytes.fromhex(encode((a, b))), gas=deploy_gas)

    def data(sig, *args):
        return rpc.keccak(sig.encode())[:10]+encode(args)

    def log(token, name, src, dst, n):
        return dict(address=token, topics=[rpc.keccak(f"{name}(address,address,uint256)".encode()),
                                           "0x"+word(src), "0x"+word(dst)], data="0x"+word(n))

    return f, (a, b), pool, data, log


def exercise(rpc, package, *, book=None):
    from allowance_fixture import word
    from fixed_token_fixture import TRUE, check_call
    f, (a, b), pool, data, log = launch(rpc, package, book=book)
    owner = f.deployer
    assert not f.send(owner, a, data("approve(address,uint256)", pool, 30), reply=TRUE,
                      logs=[log(a, "Approval", owner, pool, 30)])
    # Fund output and give the pool a nonzero opening balance. Using the last
    # reply directly as the exchange amount would already fail on the first call.
    if book is not None:
        assert not f.send(owner, a, data("joinPool(uint256)", 40))
        assert not f.send(owner, a, data("send(address,uint256)", pool, 4), reply=TRUE)
    else:
        assert not f.send(owner, a, data("transfer(address,uint256)", pool, 4), reply=TRUE,
                          logs=[log(a, "Transfer", owner, pool, 4)])
    assert not f.send(owner, b, data("transfer(address,uint256)", pool, 15), reply=TRUE,
                      logs=[log(b, "Transfer", owner, pool, 15)])
    read = data("balanceOf(address)", pool)
    amount = 0
    for n, minimum in [(3, 2), (4, 5), (13, 10), (12, 12), (0, 0)]:
        pays = minimum <= n
        ok = pays and amount+n <= 15
        logs = [log(a, "Transfer", owner, pool, n), log(b, "Transfer", pool, owner, n)] if ok else []
        calls = f.send(owner, pool, data("exchange(uint256,uint256)", n, minimum), ok=ok, logs=logs)
        assert len(calls) == (4 if pays else 3)
        assert not check_call(calls[0], "STATICCALL", pool, a, read, "0x"+word(4+amount))
        assert not check_call(calls[1], "CALL", pool, a,
                              data("transferFrom(address,address,uint256)", owner, pool, n), TRUE)
        assert not check_call(calls[2], "STATICCALL", pool, a, read, "0x"+word(4+amount+n))
        if pays:
            error = data("ERC20InsufficientBalance(address,uint256,uint256)", pool, 15-amount, n)
            assert not check_call(calls[3], "CALL", pool, b,
                                  data("transfer(address,uint256)", owner, n), TRUE if ok else error, ok)
        if ok:
            amount += n
        rpc.check([("eth_call", [{"to": target, "data": method}, "latest"], "0x"+word(value))
                   for target, method, value in [(pool, data("current()"), amount),
                       (a, read, 4+amount), (b, read, 15-amount),
                       (a, data("allowance(address,address)", owner, pool), 30-amount)]],
                  "settled deltas after the local guard and token refusals")
    print("Five exchanges including both rollback paths and a nonzero opening balance")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        package = args.package or root / "package"
        if not args.package:
            fixed_views.run("build", SOURCE, package, "native")
        row, = json.loads((package / "assumptions.json").read_text())["calls"]
        for step in (row, *row["following"]):
            del step["signature"]
        plan = Send.parse(row)
        assert plan.reads == (0, 2)
        last = row["following"][-1]
        assert last["before"] == [["sub", ["temp", 1], ["temp", 0]], ["le", ["arg", 1], ["temp", 2]]]
        assert last["args"] == ["sender", "temp2"]
        if args.anvil:
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, package)
        proof = root / "Linked.lean"
        fixed_roles.link(SOURCE, package, [], ["asset", "output"], proof, trust="native")
        delivery = proof.read_text().split("def Delivery : Prop :=")[-1].split("#eval", 1)[0]
        assert delivery.count("Timed.TokenHistory ") == delivery.count("Timed.DialogueHistory ") == 1
        # A forward dependency is ill-formed. A different valid computation
        # reaches the bytecode checker, where the DSL must reject it.
        last["before"][0][1] = ["temp", 2]
        rejected(lambda: Send.parse(row), "invalid intermediate tests")
        last["before"][0][1] = ["temp", 1]
        last["before"].pop()
        reject(SOURCE, root / "missing-guard", "exchange", following=row["following"])


if __name__ == "__main__":
    main()
