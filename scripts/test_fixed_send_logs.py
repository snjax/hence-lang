"""Replay event topics and data after an acknowledged CALL and a checked update.

Add --funded to certify the frame budgets and --anvil to test them on Cancun.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler
from fixed_fixture import fixed_builds


def reject(src, dest, good_code, field):
    compile_runtime = compiler.fixed_update_image.compile_runtime

    def wrong(*args, **kwargs):
        # Only the emitter is changed. Regenerate all proof hints for the resulting bytes.
        kwargs["sends"] = deepcopy(kwargs["sends"])
        log, = kwargs["sends"][0]["effect"]["logs"]
        if field == "topic":
            log["tag"] ^= 1
        else:
            log["args"][1][1] = ["lit", 7]
        out = compile_runtime(*args, **kwargs)
        assert out.code != good_code
        return out

    with patch.object(compiler.fixed_update_image, "compile_runtime", wrong):
        try:
            compiler.run("build", src, dest, "native")
        except SystemExit as error:
            if "Certificate.lean:" not in str(error):
                raise
            assert not dest.exists()
            print(f"Lean rejected modified event {field}")
            return
    raise AssertionError(f"certified incorrect event {field}")


def exercise(rpc, package, method, bound):
    from allowance_fixture import ROOT, chain, create, encode, hexfile, word
    from fixed_token_fixture import TRUE, check_call
    from test_fixed_funding import bound_transaction

    def data(signature, *args):
        return rpc.keccak(signature.encode())[:10] + encode(args)

    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    owner, dst = rpc.call("eth_accounts")[:2]
    mint = hexfile(ROOT / "backend/token.creation.hex")
    receipt = rpc.send({"from": owner, "data": "0x" + mint.hex(), "gas": hex(500_000)})
    token = receipt["contractAddress"]
    assert receipt["status"] == "0x1"
    assert rpc.call("eth_getCode", token, "latest") == "0x" + hexfile(ROOT / "backend/token.runtime.hex").hex()
    client = create(rpc, owner, hexfile(package / "runtime.hex"),
                    hexfile(package / "creation.hex") + bytes.fromhex(word(token)))
    amount = 17
    indexed = method == "deposit(address,uint256)"
    receiver = dst if indexed else client
    args = (dst, amount) if indexed else (amount,)
    grant = data("approve(address,uint256)", client, amount + 1)
    assert rpc.send({"from": owner, "to": token, "data": grant, "gas": hex(100_000)})["status"] == "0x1"

    payer = data("balanceOf(address)", owner)
    initial = int(rpc.call("eth_call", {"to": token, "data": payer}, "latest"), 16)

    def state(total):
        rpc.check([("eth_call", [{"to": target, "data": query}, "latest"], "0x" + word(expected))
                   for target, query, expected in (
                       (client, data("deposited()"), total),
                       (token, payer, initial - total),
                       (token, data("balanceOf(address)", receiver), total),
                       (token, data("allowance(address,address)", owner, client), amount + 1 - total))], method)

    tx = bound_transaction(owner, client, data(method, *args), bound)
    steps = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})["structLogs"]
    assert int(str(steps[0]["gas"]), 0) == bound
    assert steps[-1]["op"] in ("RETURN", "STOP")
    emit, = [s for s in steps if s["depth"] == 1 and s["op"].startswith("LOG")]
    topics = [rpc.keccak(b"Credited(address,uint256)"), "0x" + word(dst if indexed else owner)]
    value = "0x" + word(amount)
    if indexed:
        topics.append(value)
    size = 0 if indexed else 32
    operands = [0, size, *(int(t, 16) for t in topics)]
    assert [int(x, 16) for x in emit["stack"][-len(operands):][::-1]] == operands
    price = 375 * (1 + len(topics)) + 8 * size
    assert emit["op"] == f"LOG{len(topics)}" and int(str(emit["gasCost"]), 0) == price

    # The proved budget need not be minimal. Cut gas at the actual parent LOG
    # after the successful child and SSTORE, leaving one less than the LOG costs.
    low = int(tx["gas"], 16) - int(str(emit["gas"]), 0) + price - 1
    short = dict(tx, gas=hex(low))
    cut = rpc.call("debug_traceCall", short, "latest", {"disableStorage": True})["structLogs"][-1]
    assert cut["pc"] == emit["pc"] and cut["depth"] == 1 and int(str(cut["gas"]), 0) == price - 1
    failed = rpc.send(short)
    assert failed["status"] == "0x0" and not failed["logs"] and int(failed["gasUsed"], 16) == low
    failed_frame = rpc.call("debug_traceTransaction", failed["transactionHash"], {"tracer": "callTracer"})
    transfer = data("transferFrom(address,address,uint256)", owner, receiver, amount)
    child, = failed_frame["calls"]
    assert not check_call(child, "CALL", client, token, transfer, TRUE)
    state(0)

    receipt = rpc.send(tx)
    assert receipt["status"] == "0x1"
    assert chain.logs(receipt) == [
        dict(address=token, topics=[rpc.keccak(b"Transfer(address,address,uint256)"),
                                    "0x" + word(owner), "0x" + word(receiver)], data=value),
        dict(address=client, topics=topics, data="0x" if indexed else value)]
    frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    assert int(str(frame["gas"]), 0) == bound
    child, = check_call(frame, "CALL", owner, client, tx["data"])
    assert not check_call(child, "CALL", client, token, transfer, TRUE)
    state(amount)
    print(method, "frame bound", bound, emit["op"], "gas", price, "including rollback check")


def build(src, dest, method, args):
    if not args.funded:
        return compiler.run("build", src, dest, "native")
    from fixed_certify import certify
    from test_fixed_funding import budgets

    certify(src, dest, None, trust="native", link_token=True, funded=True)
    package = dest / "package"
    proof = (dest / "TokenLink.lean").read_text()
    delivery = proof.split("def TokenDelivery : Prop :=", 1)[1].split("#eval IO.println", 1)[0]
    code = list(bytes.fromhex((package / "runtime.hex").read_text()))
    assert f"funded {code} router inv" in delivery and "Timed.Calls.moveSchedule" in proof
    plan = budgets(proof)
    assert plan.keys() == {method} and plan[method] > 0
    if args.anvil:
        from allowance_fixture import chain
        with chain.anvil() as rpc:
            exercise(rpc, package, method, plan[method])
    names = ("Certificate.lean", "assumptions.json", "runtime.hex")
    return {name: (package / name).read_text() for name in names}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--funded", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    if args.anvil and not args.funded:
        parser.error("--anvil requires --funded")
    base = compiler.fixed.ROOT / "examples/fixed/Deposits.lean"
    modules = ()
    if args.funded:
        import fixed_funding
        import fixed_token_link
        modules = fixed_token_link.MODULES + fixed_funding.MODULES
    with fixed_builds(*modules), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src = folder / base.name
        src.write_text(base.read_text().replace(
            "  constructor(", "  event Credited(indexed address, uint256)\n  constructor("
        ).replace("total += amount }", "total += amount } emit Credited(msg.sender, amount)"))
        files = build(src, folder / "credited", "deposit(uint256)", args)
        call, = json.loads(files["assumptions.json"])["calls"]
        log, = call["effect"]["logs"]
        assert log["name"] == "Credited"
        assert log["args"] == [[True, ["caller", 0]], [False, ["arg", 0]]]
        assert ".log 2 " in files["Certificate.lean"]
        code = bytes.fromhex(files["runtime.hex"])
        for field in ("topic", "amount"):
            reject(src, folder / field, code, field)

        # Dirty ABI addresses must still be rejected. An all-indexed event has
        # no payload, even though the preceding external call returned data.
        indexed = folder / "Receipts.lean"
        indexed.write_text(src.read_text().replace(
            "contract Deposits", "contract Receipts"
        ).replace("indexed address, uint256", "indexed address, indexed uint256").replace(
            "deposit(amount :", "deposit(dst : address, amount :"
        ).replace("msg.self, amount", "dst, amount").replace(
            "emit Credited(msg.sender, amount)", "emit Credited(dst, amount)"))
        files = build(indexed, folder / "receipts", "deposit(address,uint256)", args)
        assert ".log 3 " in files["Certificate.lean"]


if __name__ == "__main__":
    main()
