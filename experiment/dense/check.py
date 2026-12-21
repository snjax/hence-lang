"""Run the optional dense layout experiment from the root of a Hence checkout."""

from pathlib import Path

import fixed_views as compiler
from allowance_fixture import chain, encode, word
from layout import CAPACITY, COUNTER, U, compile_book
from replay import Counterexample, replay, verify_fragments, verify_layout

from backend import constructor

MAX = 2**256 - 1


def propose(source):
    ns = compiler.fixed_source.NAMESPACE
    decl = compiler.fixed_source.declarations(source.encode())
    return compiler.propose(compiler._prelude(ns, decl), ns)


def exercise(rpc, mode, proposal, runtime):
    plan, _, _, methods, *_ = proposal
    options = dict(plan)
    options.pop("width")
    create = constructor.creation(runtime, **options) + bytes.fromhex(word(100))
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    a, b, c, d, e, f = rpc.call("eth_accounts")[:6]
    rc = rpc.send(dict(data="0x" + create.hex(), gas=hex(800000), **{"from": a}))
    assert rc["status"] == "0x1"
    addr = rc["contractAddress"]
    assert rpc.call("eth_getCode", addr, "latest") == "0x" + runtime.hex()
    costs = {"runtime": len(runtime), "deploy": int(rc["gasUsed"], 16)}

    def tx(sender, method, *args):
        return {
            "from": sender,
            "to": addr,
            "gas": hex(500000),
            "data": f"0x{methods[method][0]:08x}" + encode(args),
        }

    def check(sender, method, *args, value=1, label=None):
        t = tx(sender, method, *args)
        ok, valuehex = rpc.query(t)
        assert (ok, valuehex) == (value is not None, "0x" + (word(value) if value is not None else "")), (
            mode,
            label,
            method,
            args,
            value,
            ok,
            valuehex,
        )
        if label:
            rc = rpc.send(t)
            assert (rc["status"] == "0x1") == ok
            if ok and not methods[method][2]:
                (log,) = rc["logs"]
                who, target, amount = args if len(args) == 3 else (sender, *args)
                event = "Approval" if method == "approve" else "Transfer"
                assert log["topics"] == [
                    rpc.keccak(f"{event}(address,address,uint256)".encode()),
                    "0x" + word(who),
                    "0x" + word(target),
                ]
                assert log["data"] == "0x" + word(amount)
            else:
                assert not rc["logs"]
            costs[label] = int(rc["gasUsed"], 16)

    def limit(x, y, amount, **kw):
        check(c, "allowance", x, y, value=amount, **kw)

    def grant(x, y, amount, label, **kw):
        check(x, "approve", y, amount, label=label, **kw)

    def spend(x, y, z, amount, label, **kw):
        check(y, "transferFrom", x, z, amount, label=label, **kw)

    def slot(k):
        return int(rpc.call("eth_getStorageAt", addr, hex(k), "latest"), 16)

    limit(a, b, 0, label="absent")
    grant(a, b, 0, "zero")
    spend(a, b, c, 0, "absent spend=0")
    spend(a, b, c, 1, "absent spend fails", value=None)
    if mode != "hash":
        assert slot(COUNTER) == 0
    grant(a, b, 10, "first")
    limit(a, b, 10, label="present")
    grant(a, b, 10, "repeat")
    grant(a, b, 15, "change")
    grant(c, b, 20, "extra owner")
    grant(a, c, 30, "extra spender")
    grant(a, a, 1, "self-approval")
    grant(a, 0, 3, "spender zero")
    grant(a, U - 1, 55, "last address")
    check(a, "transfer", a, 100, label="transfer self")
    spend(a, b, a, 4, "spend self")
    limit(a, b, 11)
    check(a, "balanceOf", a, value=100)
    spend(a, b, c, 0, "registered spend=0")
    spend(a, b, c, 11, "spend finite")
    grant(a, b, MAX, "unlimited")
    spend(a, b, c, 23, "spend unlimited")
    spend(a, b, c, 67, "balance rejection", value=None)
    check(a, "balanceOf", a, value=66)
    check(a, "balanceOf", c, value=34)
    check(a, "totalSupply", value=100)
    limit(a, b, MAX)
    limit(a, c, 30)
    limit(c, b, 20)
    limit(b, a, 0)
    limit(a, a, 1)
    limit(a, U - 1, 55)
    limit(a, 0, 3)
    grant(a, b, 0, "revoke")
    limit(a, b, 0)
    grant(c, b, 100, "finite without enough balance")
    spend(c, b, a, 35, "rollback", value=None)
    limit(c, b, 100)
    grant(c, b, 20, "restore")
    check(a, "approve", U, 1, value=None)
    check(a, "allowance", U, b, value=None)
    spend(U, b, c, 1, "dirty owner", value=None)
    if mode != "hash":
        assert slot(COUNTER) == (2 if mode == "owner" else 5)
        rpc.call("anvil_setStorageAt", addr, hex(COUNTER), "0x" + word(CAPACITY - 1))
        x, y = (d, U - 1) if mode == "owner" else (d, e)
        grant(x, y, MAX, "last row")
        assert slot(COUNTER) == CAPACITY
        assert slot((U - 1 if mode == "owner" else int(d, 16)) + ((1 << 96) - 1) * U) == MAX
        limit(x, y, MAX)
        grant(e, f, 1, "capacity rejection", value=None)
        grant(e, f, 0, "zero at capacity")
        limit(e, f, 0)
        assert slot(COUNTER) == CAPACITY
        grant(x, y, 7, "reuse at capacity")
        limit(x, y, 7)
        limit(a, U - 1, 55)
        limit(a, 0, 3)
        limit(c, b, 20)
        check(a, "balanceOf", a, value=66)
    return costs


def check_mutants(code, labels, axis):
    # Each mutation preserves instruction lengths and all jump destinations.
    # Wrong bank, a too-wide counter and a credit instead of a debit must fail.
    for name, kind, old, new in (
        ("allowance", "read", "60a11b", "60a01b"),
        ("approve", "set", "60601c", "60611c"),
        ("transferFrom", "subFinite", "8091900380", "8091900180"),
    ):
        start, end = labels[name + ".start"], labels[name + ".end"]
        needle = bytes.fromhex(old)
        block = code[start:end]
        assert block.count(needle) == 1 and len(old) == len(new)
        mutated = code[:start] + block.replace(needle, bytes.fromhex(new)) + code[end:]
        try:
            replay(mutated, labels, axis, name, kind)
        except Counterexample:
            continue
        raise AssertionError(f"accepted altered {axis} {name}")


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    source = Path("examples/fixed/Token.hence").read_text()
    proposal = propose(source)
    verify_layout()
    print("Storage invariant, fresh rows and arbitrary pair frame checked", flush=True)
    costs = {}
    with chain.anvil() as rpc:
        for mode in ("hash", "owner", "spender"):
            code, labels = compile_book(proposal, mode)
            if mode != "hash":
                print(mode, verify_fragments(proposal, code, labels, mode), flush=True)
                check_mutants(code, labels, mode)
            costs[mode] = exercise(rpc, mode, proposal, code)

    # Change the method name and policy through the source, then repeat
    # inference. Full-word approvals are now finite, including at MAX.
    finite = source.replace("external transferFrom(", "external useLimit(").replace(
        "if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }",
        "limit(owner, spender) -= amount",
    )
    alternate = propose(finite)
    assert alternate[2].rows["useLimit"]["tests"][0][0] == "sub"
    for axis in ("owner", "spender"):
        code, labels = compile_book(alternate, axis)
        print(axis, verify_fragments(alternate, code, labels, axis), flush=True)
    print("| Operation | Hash | Owner | Spender |")
    print("| --- | ---: | ---: | ---: |")
    for op in costs["owner"]:
        print("|", op, "|", " | ".join(str(column.get(op, "—")) for column in costs.values()), "|")


if __name__ == "__main__":
    main()
