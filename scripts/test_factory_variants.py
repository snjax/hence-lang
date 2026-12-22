"""Exercise a renamed Factory.hence with equivalent Exchange sources on Cancun Anvil."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence_factory import ARTIFACTS, AUDIT, ENGINE, SOURCE
from test_hence_market import hence
from verify_atomic_factory import SOURCES
from verify_market import IMAGES, images
from test_atomic_factory import child_address, raw
from run import chain, check_gas_schedule, execute, word


def variant(source):
    source.mkdir()
    for name in SOURCES:
        original = (SOURCE / name).read_bytes()
        data = original
        if name == "Factory.hence":
            # The public state key and the new method argument have independent scopes.
            header, body = original.split(b"external createExchange", 1)
            data = header + b"external openMarket" + body.replace(b"token", b"asset").replace(b"pool", b"exchange")
        elif name == "Exchange.hence":
            data = original.replace(b"numerator", b"dividend")
        elif name == "ExchangeActions.hence":
            data = original.replace(b"registered", b"registeredPool")
        assert data != original or name == "LiquidityToken.hence", name
        (source / name).write_bytes(data)


def explain(work, source):
    args = ("explain", source, *ENGINE)
    output = hence(work, *args)
    assert "Factory  getExchange, openMarket" in output.splitlines(), output
    assert "Trust    native" in output.splitlines(), output

    factory = source / "Factory.hence"
    original = factory.read_bytes()
    invalid = "Invalid Factory.hence or Exchange setup ABI"
    for old, new, reason in (
        (b"getExchange", b"findExchange", "Exchange requires getExchange(address)"),
        (b"atomic deploy", b"deploy", invalid),
        (b"Exchange.setup", b"Exchange.factoryAddress", invalid),
    ):
        assert old in original
        factory.write_bytes(original.replace(old, new))
        error = hence(work, *args, reject=True)
        assert reason in error, error
    factory.write_bytes(original)
    return output.split("Methods  ")[1].strip().split(", ")


def signatures(abi):
    def types(row, field):
        return tuple(a["type"] for a in row[field])

    methods = [row for row in abi if row["type"] == "function"]
    table = {m["name"]: (types(m, "inputs"), types(m, "outputs"), m["stateMutability"]) for m in methods}
    assert len(table) == len(methods)
    return table


def package(work, source, names):
    folder = work / "linked exchange"
    args = (source, folder, *ENGINE)
    built = json.loads(hence(work, "build", *args).splitlines()[-1])
    assert built["scope"] == "Market.ModelDelivery+AtomicFactory.AllCreates+FactoryHistory.Supports"
    files = {p.name: p.read_bytes() for p in folder.iterdir()}
    assert files.keys() == ARTIFACTS
    assert built["trust"] == json.loads(files[AUDIT]) and built["trust"]["policy"] == "native"
    assert built["sha256"] == {k: sha256(v).hexdigest() for k, v in files.items()}
    assert all(files[name] == (source / name).read_bytes() for name in SOURCES)
    assert built == json.loads(hence(work, "verify", *args).splitlines()[-1])

    factory = json.loads(files["abi.json"])
    address = ("address",)
    assert len(factory) == 2 and signatures(factory) == {
        "getExchange": (address, address, "view"),
        "openMarket": (address, address, "nonpayable"),
    }
    abi = json.loads(files["exchange.abi.json"])
    methods = signatures(abi)
    assert len(methods) == 34 and [*methods, "receive()"] == names
    assert [e["stateMutability"] for e in abi if e["type"] == "receive"] == ["payable"]
    assert methods["setup"] == (address, (), "nonpayable")
    assert methods["factoryAddress"] == methods["tokenAddress"] == ((), address, "view")
    return files


def exercise(rpc, files):
    check_gas_schedule(rpc)
    boot, code = images(files)
    init, runtime = images({name: files["exchange." + name] for name in IMAGES})
    sender, asset = rpc.call("eth_accounts")[:2]
    base = {"from": sender, "gas": hex(1_000_000)}
    factory = execute(rpc, dict(base, data=raw(boot)), (True, raw(code)))["contractAddress"]
    assert rpc.call("eth_getCode", factory, "latest") == raw(code)

    def call(target, signature, arg=None):
        selector = rpc.keccak(signature.encode())[:10]
        return dict(base, to=target, data=selector + (word(int(arg, 16)).hex() if arg else ""))

    lookup = call(factory, "getExchange(address)", asset)
    create = call(factory, "openMarket(address)", asset)
    # The old selector must fail even before an entry exists.
    execute(rpc, call(factory, "createExchange(address)", asset), (False, "0x"))
    execute(rpc, lookup, (True, raw(word(0))))
    child = child_address(rpc, factory, 1)
    receipt = rpc.send(create)
    assert receipt["status"] == "0x1" and not receipt["logs"], receipt
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    result = raw(word(int(child, 16)))
    assert trace["input"] == create["data"] and trace["output"] == result
    deployed, setup = trace["calls"]
    assert deployed["type"] == "CREATE" and deployed["input"] == raw(init) and deployed["output"] == raw(runtime)
    assert setup["type"] == "CALL" and setup["input"] == call(child, "setup(address)", asset)["data"]
    assert all(c["from"] == factory and c["to"] == child and not c.get("error") and not c.get("calls")
               for c in trace["calls"])
    assert rpc.call("eth_getCode", child, "latest") == raw(runtime)
    execute(rpc, create, (False, "0x"))
    execute(rpc, lookup, (True, result))
    for signature, address in (("tokenAddress()", asset), ("factoryAddress()", factory)):
        execute(rpc, call(child, signature), (True, raw(word(int(address, 16)))))
    print(f"Verified openMarket(address) {create['data'][:10]} on Cancun, CREATE and setup, "
          f"{int(receipt['gasUsed'], 16)} gas")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        source = work / "variant"
        variant(source)
        names = explain(work, source)
        files = package(work, source, names)
        with chain.anvil() as node:
            exercise(node, files)
