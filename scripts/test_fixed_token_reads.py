"""Certify all ERC-20 reads and replay the emitted client on Cancun.

    python3 -B scripts/test_fixed_token_reads.py
"""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, create, encode, hexfile
from test_fixed_token_link import check_delivery


def build(folder):
    source = folder / "TokenReads.lean"
    example = (ROOT / "examples/fixed/AllowanceQuery.lean").read_text()
    source.write_text(example.replace("AllowanceQuery", source.stem).replace("  view stored()", """
  view issued() : uint256 => readWord s.token "totalSupply" []
  view mine() : uint256 => readWord s.token "balanceOf" [msg.sender]
  view stored()"""))
    bundle = folder / "verified"
    subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", "certify", source, bundle,
                    "--engine", "fixed", "--link-token", "--trust", "native"], cwd=ROOT, check=True)
    check_delivery((bundle / "TokenLink.lean").read_text(), "TokenDelivery", "FixedRequest")
    return bundle / "package"


def exercise(rpc, package):
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    owner, alice, bob = rpc.call("eth_accounts")[:3]
    supply = 10**24
    init = hexfile(ROOT / "backend/token.creation.hex")
    receipt = rpc.send({"from": owner, "data": "0x" + init.hex(), "gas": hex(1_000_000)})
    assert receipt["status"] == "0x1"
    mint, = receipt["logs"]
    assert mint["data"] == "0x" + encode([supply])
    token = receipt["contractAddress"]
    assert rpc.call("eth_getCode", token, "latest") == "0x" + hexfile(ROOT / "backend/token.runtime.hex").hex()
    client = create(rpc, owner, hexfile(package / "runtime.hex"),
                    hexfile(package / "creation.hex") + bytes.fromhex(encode([token])))

    def data(method, args):
        return rpc.keccak(method.encode())[:10] + encode(args)

    def send(sender, target, method, args):
        rc = rpc.send({"from": sender, "to": target, "data": data(method, args), "gas": hex(1_000_000)})
        assert rc["status"] == "0x1"
        return rc["transactionHash"]

    def observe(sender, entry, args, method, keys, n):
        tx = send(sender, client, entry, args)
        top = rpc.call("debug_traceTransaction", tx, {"tracer": "callTracer"})
        child, = top["calls"]
        assert (child["from"], child["to"], child["type"]) == (client, token, "STATICCALL")
        assert (child["input"], child["output"]) == (data(method, keys), "0x" + encode([n]))
        assert top.get("output", "0x") == ("0x" if entry == "sync(address)" else child["output"])

    observe(bob, "issued()", [], "totalSupply()", [], supply)
    observe(owner, "mine()", [], "balanceOf(address)", [owner], supply)
    send(owner, token, "transfer(address,uint256)", [alice, 101])
    observe(alice, "mine()", [], "balanceOf(address)", [alice], 101)
    observe(owner, "mine()", [], "balanceOf(address)", [owner], supply - 101)
    send(owner, token, "approve(address,uint256)", [alice, 88])
    for pair, n in (([owner, alice], 88), ([alice, owner], 0)):
        observe(bob, "live(address,address)", pair, "allowance(address,address)", pair, n)
    send(owner, token, "approve(address,uint256)", [client, 123])
    observe(bob, "sync(address)", [owner], "allowance(address,address)", [owner, client], 123)
    saved = rpc.query({"from": bob, "to": client, "data": data("stored()", [])})
    assert saved == (True, "0x" + encode([123]))
    print("Verified seven ERC-20 read traces and the saved allowance on Cancun")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    with TemporaryDirectory() as tmp:
        package = build(Path(tmp))
        with chain.anvil() as rpc:
            exercise(rpc, package)
