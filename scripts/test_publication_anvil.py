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
    function publish(uint256, uint256) external;
    function reverse(uint256, uint256) external;
}
contract Relay {
    function check(address client, bool split) external view {
        (bool ok, bytes memory data) = client.staticcall(
            bytes.concat(abi.encodeWithSignature("asset()"), hex"deadbeef"));
        require(ok && data.length == 32 && abi.decode(data, (address)) == msg.sender);
        (ok, data) = client.staticcall(abi.encodeWithSignature("stored()"));
        require(!ok && data.length == 0);
        (ok, data) = client.staticcall(hex"deadbeef");
        require(!ok && data.length == 0);
        if (!split) {
            (ok, data) = client.staticcall{gas: 30000}(abi.encodeWithSignature("live()"));
            require(!ok && data.length == 0);
        }
    }
}
contract Observer {
    Relay private immutable relay = new Relay();
    uint public accepted;
    function balanceOf(address) external view returns (uint256) {
        relay.check(msg.sender, false);
        return 73;
    }
    function transferFrom(address from, address to, uint n) external returns (bool) {
        relay.check(msg.sender, true);
        (bool ok, bytes memory ret) = msg.sender.call{gas: 50000}(
            abi.encodeWithSignature("split(address,address,uint256,uint256)", from, to, 2, 3));
        require(!ok && ret.length == 0);
        ++accepted;
        return n != 0;
    }
    bool private inside;
    uint public visits;
    uint public outcomes;
    bool public matrix;
    bool public reverse;
    function configure(bool order) external {
        matrix = true;
        reverse = order;
        outcomes = 0;
    }
    function probe(uint256 a, uint256 b) private returns (bool) {
        if (inside) return true;
        (bool l, bytes memory x) = msg.sender.staticcall(abi.encodeWithSelector(Pair.left.selector));
        (bool r, bytes memory y) = msg.sender.staticcall(abi.encodeWithSelector(Pair.right.selector));
        require(l == r);
        if (l) require(abi.decode(x, (uint256)) == a && abi.decode(y, (uint256)) == b);
        else require(x.length == 0 && y.length == 0);
        inside = true;
        bytes4 sel = reverse ? Pair.reverse.selector : Pair.publish.selector;
        (bool wrote, bytes memory ret) = msg.sender.call(abi.encodeWithSelector(sel, 41, 43));
        inside = false;
        require(ret.length == 0);
        outcomes = 4 + (l ? 1 : 0) + (wrote ? 2 : 0);
        return true;
    }
    function settle(address, uint256 n) external returns (bool) {
        (bool seen, bytes memory word) = msg.sender.staticcall(abi.encodeWithSignature("settled()"));
        if (seen) require(word.length == 32 && abi.decode(word, (uint256)) == n);
        else require(word.length == 0);
        if (inside) return seen;
        inside = true;
        (bool changed, bytes memory data) = msg.sender.call(abi.encodeWithSignature("record(uint256)", n + 1));
        inside = false;
        require(data.length == 0);
        outcomes = 4 + (seen ? 1 : 0) + (changed ? 2 : 0);
        return true;
    }
    function zeroTransfer(address token) external {
        (bool ok, bytes memory word) = token.call(abi.encodeWithSignature("transfer(address,uint256)", address(this), 0));
        require(ok && abi.decode(word, (bool)));
    }
    function staticToken(address token) external view returns (uint256) {
        (bool read, bytes memory word) = token.staticcall(abi.encodeWithSignature("totalSupply()"));
        require(read && word.length == 32);
        (bool wrote,) = token.staticcall(abi.encodeWithSignature("transfer(address,uint256)", address(this), 0));
        require(!wrote);
        return abi.decode(word, (uint256));
    }
    function accept(uint256 a, uint256 b) external returns (bool) {
        if (matrix) return probe(a, b);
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


def exercise(pair, publication, guarded, batch, token=None, guarded_pair=None,
             cache=None, pay=None, guard_cache=None):
    with chain.anvil() as rpc:
        alice = rpc.call("eth_accounts")[0]
        base = {"from": alice, "gas": hex(2000000)}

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
        if cache is not None:
            costs = []
            for folder in (guard_cache, cache):
                client, deployment = install(folder, observer, True)
                receipt = rpc.send(base | invoke(client, "asset()"))
                assert receipt["status"] == "0x1"
                costs.append(int(receipt["gasUsed"], 16))
                assert read(client, "asset") == int(observer, 16)
                receipt = rpc.send(base | invoke(client, "sync()"))
                assert receipt["status"] == hex(int(folder == cache))
                assert read(client, "stored") == (73 if folder == cache else 0)
                print(folder.name, "deploy, asset", deployment, costs[-1])
            assert costs[0] > costs[1]
            client, _ = install(pay, observer, True)
            for b in (7, 0, 9):
                tx = invoke(client, "split(address,address,uint256,uint256)", 47, 59, 2, b)
                receipt = rpc.send(base | tx)
                assert receipt["status"] == hex(int(bool(b)))
                assert read(client, "stored") == (b or 7)
                assert read(observer, "accepted") == (4 if b == 9 else 2)
            print("Indirect callbacks read asset only. Second CALL rejection rolled back both contracts.")
        at, _ = install(pair, observer, False)
        for a in (5, 1, 2, 3, 4):
            tx = invoke(at, "publish(uint256,uint256)", a, 11)
            tx["data"] += "deadbeef"
            receipt = rpc.send(base | tx)
            assert receipt["status"] == hex(int(a == 5))
            assert [read(at, v) for v in ("left", "right")] == [9, 7]
            assert read(observer, "visits") == 2
        print("Callback observed one pair. Nested change persisted. Four rejected replies rolled back.")
        if guarded_pair is not None:
            for folder, lock in ((guarded_pair, True), (pair, False)):
                address, _ = install(folder, observer, lock)
                for outer in ("publish", "reverse"):
                    for reverse in (0, 1):
                        configured = rpc.send(base | invoke(observer, "configure(bool)", reverse))
                        assert configured["status"] == "0x1"
                        method = outer + "(uint256,uint256)"
                        receipt = rpc.send(base | invoke(address, method, 17, 19))
                        assert receipt["status"] == "0x1"
                        assert read(observer, "outcomes") == (4 if lock else 7)
                        values = [17, 19] if lock else [41, 43]
                        reversed_order = outer == "reverse" if lock else bool(reverse)
                        if reversed_order:
                            values.reverse()
                        assert [read(address, v) for v in ("left", "right")] == values
            print("Checked all four ordered pairs of writers and both getters under each entry policy.")
        for folder, lock in ((guarded, True), (publication, False)):
            address, _ = install(folder, observer, lock)
            receipt = rpc.send(base | invoke(address, "record(uint256)", 8))
            assert receipt["status"] == "0x1"
            assert read(observer, "outcomes") == (4 if lock else 7)
            assert read(address, "settled") == (8 if lock else 9)
        print("Guard blocked both nested reads and writes. CEI exposed 8 and retained 9.")
        if token is not None:
            address, _ = deploy(image(token, "creation") + args(37))
            assert rpc.call("eth_getCode", address, "latest") == "0x" + image(token, "runtime")
            assert 0x5c not in opcodes(image(token, "runtime"))
            ok, result = rpc.query(invoke(observer, "staticToken(address)", int(address, 16)))
            assert ok and int(result, 16) == 37
            receipt = rpc.send(base | invoke(observer, "zeroTransfer(address)", int(address, 16)))
            assert receipt["status"] == "0x1"
            print("Static totalSupply returned 37. Only the static zero transfer failed.")
        target = rpc.call("eth_accounts")[5]
        # The same strict true reply for both gas measurements.
        rpc.call("anvil_setCode", target, "0x60015f5260205ff3")
        if guarded_pair is not None:
            for folder, lock in ((guarded_pair, True), (pair, False)):
                address, deployment = install(folder, target, lock)
                receipt = rpc.send(base | invoke(address, "publish(uint256,uint256)", 17, 19))
                assert receipt["status"] == "0x1"
                assert [read(address, v) for v in ("left", "right")] == [17, 19]
                print(folder.name, "deploy, publish", deployment, int(receipt["gasUsed"], 16))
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
