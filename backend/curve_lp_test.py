"""Differential constructor and method checks against the recorded Vyper deployment."""
import sys
import curve_lp as c

sys.path.insert(0, str(c.ROOT / "experiment/erc20"))
import chain


def words(*xs):
    return b"".join((int(x, 16) if isinstance(x, str) else x).to_bytes(32, "big") for x in xs)


def raw(x):
    return words(len(x)) + x + bytes(-len(x) % 32)


def fields(x, y, *tail):
    offset = 32 * (2 + len(tail))
    return words(offset, offset + len(raw(x)), *tail) + raw(x) + raw(y)


def logs(receipt):
    return [(log["topics"], log["data"]) for log in chain.logs(receipt)]


def compare(rpc, profile, full=False):
    a, b, d = rpc.call("eth_accounts")[:3]
    rt = c.runtime()[0]
    ref = (c.ROOT / "experiment/curve/token.init.hex").read_text().strip()
    contracts = []
    costs = []
    def tx(sender, data, **kw):
        return {"from": sender, "gas": hex(3000000), "data": "0x" + data.hex(), **kw}
    for init in (bytes.fromhex(ref.removeprefix("0x")) + fields(*profile), c.creation(rt, *profile)):
        receipt = rpc.send(tx(a, init))
        assert int(receipt["status"], 16) == 1
        assert logs(receipt) == [([rpc.keccak(b"Transfer(address,address,uint256)"),
                                   "0x" + words(0).hex(), "0x" + words(a).hex()],
                                  "0x" + words(profile[3] * 10**profile[2]).hex())]
        contracts.append(receipt["contractAddress"])
        costs.append(int(receipt["gasUsed"], 16))
    assert rpc.call("eth_getCode", contracts[-1], "latest") == "0x" + rt.hex()
    def tag(sig):
        return bytes.fromhex(rpc.keccak(sig.encode())[2:10])
    gas = [("deploy", *costs)]
    def check(sender, sig, args=b"", success=True):
        payload = tag(sig) + args
        replies = []
        used = []
        for address in contracts:
            call = tx(sender, payload, to=address)
            q = rpc.query(call)
            receipt = rpc.send(call)
            assert int(receipt["status"], 16) == int(q[0])
            replies.append((q, logs(receipt)))
            used.append(int(receipt["gasUsed"], 16))
        assert replies[0] == replies[1] and replies[0][0][0] == success, (sig, replies)
        gas.append((sig, *used))
        return bytes.fromhex(replies[0][0][1][2:])
    def texts(x, y):
        assert check(a, "name()") == words(32) + raw(x)
        assert check(a, "symbol()") == words(32) + raw(y)
    texts(*profile[:2])
    assert check(a, "decimals()") == words(profile[2])
    assert check(a, "minter()") == words(a)
    issued = profile[3] * 10**profile[2]
    assert check(a, "totalSupply()") == words(issued)
    assert check(a, "balanceOf(address)", words(a)) == words(issued)
    if not full:
        return
    mint = "mint(address,uint256)"
    burn = "burnFrom(address,uint256)"
    transfer = "transfer(address,uint256)"
    spend = "transferFrom(address,address,uint256)"
    approve = "approve(address,uint256)"
    allowance = "allowance(address,address)"
    appoint = "set_minter(address)"
    rename = "set_name(string,string)"
    max_word = 2**256 - 1
    for sig in (mint, burn):
        check(b, sig, words(b, 0), False)
        check(a, sig, words(0, 0), False)
    check(a, mint, words(b, 100))
    check(a, mint, words(d, max_word), False)
    check(a, burn, words(b, 15))
    check(a, burn, words(b, 86), False)
    check(b, transfer, words(b, 85))
    check(b, transfer, words(0, 1))
    check(b, transfer, words(d, 2))
    check(b, transfer, words(d, 83), False)
    check(a, spend, words(b, a, 2))
    check(b, approve, words(d, 5))
    check(b, approve, words(d, 5), False)
    check(d, spend, words(b, b, 2))
    check(d, spend, words(b, a, 4), False)
    assert check(a, allowance, words(b, d)) == words(3)
    check(b, approve, words(d, 0))
    check(b, approve, words(d, max_word))
    check(d, spend, words(b, a, 8))
    assert check(a, allowance, words(b, d)) == words(max_word)
    for who, n in ((a, 10), (b, 72), (d, 2), (0, 1)):
        assert check(d, "balanceOf(address)", words(who)) == words(n)
    assert check(d, "totalSupply()") == words(85)
    check(a, rename, fields(b"New", b"N"), False)
    owner = "0x" + "fed".zfill(40)
    rpc.call("anvil_setCode", owner, "0x73" + a[2:] + "5f5260205ff3")
    check(b, appoint, words(owner), False)
    check(a, appoint, words(owner))
    check(a, mint, words(b, 1), False)
    check(d, rename, fields(b"New", b"N"), False)
    for n in (64, 63, 32, 33, 31, 1, 0):
        x = b"x" * n
        y = b"y" * min(n, 32)
        check(a, rename, fields(x, y))
        texts(x, y)
    # The new decoder has explicit bounds and masks nonzero unused padding.
    for body in (fields(bytes(65), b""), fields(b"", bytes(33)), words(0, max_word),
                 fields(b"n", b"s")[:-32], words(2**64, 0), words(0, 0)[:-1]):
        assert rpc.query(tx(a, tag(rename) + body, to=contracts[1])) == (False, "0x")
    body = words(65, 65) + b"\xff" + words(1) + b"x" + b"y" * 31
    assert rpc.send(tx(a, tag(rename) + body, to=contracts[1]))["status"] == "0x1"
    for sig in ("name()", "symbol()"):
        assert rpc.query(tx(a, tag(sig), to=contracts[1])) == (True, "0x" + (words(32) + raw(b"x")).hex())
    print(f"CurveLP matched {len(gas)} receipts including gas at deployment {costs}")
    print(f"Calls cheaper {sum(new < old for _, old, new in gas[1:])}/{len(gas)-1}")


def main():
    for args in ((b"", b"", 78, 0), (b"", b"", 77, 2), (bytes(65), b"", 1, 1),
                 (b"", bytes(33), 1, 1), (b"", b"", 0, -1)):
        try:
            c.creation(b"\x00", *args)
        except ValueError:
            continue
        raise AssertionError(args)
    with chain.anvil() as rpc:
        compare(rpc, c.PROFILE, True)
        compare(rpc, (b"x" * 64, b"y" * 32, 6, 1234))
        compare(rpc, (b"", b"", 0, 2**256 - 1))
        compare(rpc, (b"\x00" * 33, b"\x00", 77, 1))


if __name__ == "__main__":
    main()
