"""Local Cancun integration checks for fresh proof packages. No public RPC."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiment/erc20"))
import chain

OBSERVER = """
pragma solidity ^0.8.24;
interface Pair {
    function left() external view returns (uint256);
    function right() external view returns (uint256);
    function reverse(uint256, uint256) external;
}
contract Observer {
    bool private inside;
    uint public visits;
    function accept(uint256 a, uint256 b) external returns (bool) {
        Pair pair = Pair(msg.sender);
        require(pair.left() == a && pair.right() == b);
        ++visits;
        if (inside) return true;
        inside = true;
        pair.reverse(7, 9);
        inside = false;
        require(pair.left() == 9 && pair.right() == 7);
        if (a == 2) revert();
        if (a == 3) assembly { return(0, 0) }
        if (a == 4) assembly { mstore(0, 2) return(0, 32) }
        return a != 1;
    }
}
"""


def compile_observer():
    solc = os.environ.get("SOLC") or shutil.which("solc") or Path.home()/".svm/0.8.36/solc-0.8.36"
    cmd = [solc, "--evm-version", "cancun", "--combined-json", "bin", "-"]
    result = json.loads(subprocess.check_output(cmd, text=True, input=OBSERVER, stderr=subprocess.PIPE))
    return result["contracts"]["<stdin>:Observer"]["bin"]


def image(folder, name):
    return (folder / f"{name}.hex").read_text().strip()


def opcodes(raw):
    code = bytes.fromhex(raw)
    i = 0
    while i < len(code):
        op = code[i]
        yield op
        i += 1 + (op-95 if 96 <= op <= 127 else 0)


def exercise(pair, publication, guarded, batch):
    with chain.anvil() as rpc:
        alice = rpc.call("eth_accounts")[0]
        base = {"from": alice, "gas": hex(900000)}

        def deploy(code):
            receipt = rpc.send(base | {"data": "0x"+code})
            assert receipt["status"] == "0x1"
            return receipt["contractAddress"], int(receipt["gasUsed"], 16)

        def args(*values):
            return "".join(f"{v:064x}" for v in values)

        def invoke(target, method, *values):
            return {"to": target, "data": rpc.keccak(method.encode())[:10] + args(*values)}

        def read(target, method):
            success, reply = rpc.query(invoke(target, method+"()"))
            assert success and len(reply) == 66
            return int(reply, 16)

        def install(folder, peer, lock):
            runtime = image(folder, "runtime")
            assert set(opcodes(runtime)).intersection({0x5c, 0x5d}) == ({0x5c, 0x5d} if lock else set())
            address, cost = deploy(image(folder, "creation") + args(int(peer, 16)))
            assert rpc.call("eth_getCode", address, "latest") == "0x"+runtime
            return address, cost

        catalog = json.loads((batch / "assumptions.json").read_text())
        peer = f"0x{1024:040x}"
        rpc.call("anvil_setCode", peer, "0x"+catalog["code"]["1024"])
        batch_at, _ = deploy(image(batch, "creation"))
        assert not set(opcodes(image(batch, "runtime"))).intersection({0x5c, 0x5d})
        assert rpc.call("eth_getCode", batch_at, "latest") == "0x"+image(batch, "runtime")
        for a, b in [(5, 11), (9, 0), (0, 8)]:
            receipt = rpc.send(base | invoke(batch_at, "recordBoth(uint256,uint256)", a, b))
            assert receipt["status"] == hex(int(bool(a and b)))
            assert int(rpc.call("eth_getStorageAt", peer, "0x0", "latest"), 16) == 0x050b
            assert read(batch_at, "settled") == 11 and read(batch_at, "serviceAddress") == 1024
        print("Closed peer recorded 5 then 11. Both rejection paths preserved both states.")

        observer, _ = deploy(compile_observer())
        at, _ = install(pair, observer, False)
        for a in (5, 1, 2, 3, 4):
            tx = invoke(at, "publish(uint256,uint256)", a, 11)
            tx["data"] += "deadbeef"
            receipt = rpc.send(base | tx)
            assert receipt["status"] == hex(int(a == 5))
            assert [read(at, v) for v in ("left", "right")] == [9, 7]
            assert read(observer, "visits") == 2
        print("Callback observed one pair. Nested change persisted. Four rejected replies rolled back.")
        target = rpc.call("eth_accounts")[5]
        # The same strict true reply for both gas measurements.
        rpc.call("anvil_setCode", target, "0x60015f5260205ff3")
        for folder, lock in ((guarded, True), (publication, False)):
            address, deployment = install(folder, target, lock)
            record = invoke(address, "record(uint256)", 8)
            costs = []
            for msg in (record, invoke(address, "settled()")):
                receipt = rpc.send(base | msg)
                assert receipt["status"] == "0x1"
                costs.append(int(receipt["gasUsed"], 16))
            assert read(address, "settled") == 8
            print(folder.name, "deploy, record, settled", deployment, *costs)


if __name__ == "__main__":
    exercise(*(Path(name) for name in sys.argv[1:]))
