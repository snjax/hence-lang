"""Check the three dependent VaultPreview reads on a private Cancun Anvil.

    python3 -B scripts/test_vault_preview_evm.py .work/VaultPreview
"""
from dataclasses import replace
import json

from allowance_fixture import encode, standalone
from backend.generate import Image
from fixed_token_fixture import TokenChain, check_call
from run import MAX, execute, hexfile
from scenario import signature, word
from static_forward import create
from test_reserve_quotes_evm import Reply


def vault_code(tags):
    """A setter loads three independent (value, length, success) triples."""
    image = Image()
    image.emit("SIZE 288 EQ @set JUMPI 0 LOAD 224 SHR")
    for i, tag in enumerate(tags):
        image.emit(f"DUP1 {tag} EQ @read{i} JUMPI")
    image.emit("0 0 REVERT")
    for i in range(3):
        k = 3*i
        image.emit(f"read{i}: DEST {k} SLOAD 0 STORE {k+1} SLOAD 0 {k+2} SLOAD @return JUMPI REVERT")
    image.emit("return: DEST RETURN set: DEST")
    for i in range(9):
        image.emit(f"{32*i} LOAD {i} SSTORE")
    image.emit("STOP")
    return image.link()


def exercise(rpc, package):
    evm = TokenChain(rpc)
    caller, owner = rpc.call("eth_accounts")[1:3]
    abi = json.loads((package / "abi.json").read_bytes())
    ctor, = (e for e in abi if e["type"] == "constructor")
    method, = (e for e in abi if e["type"] == "function")
    assert len(abi) == 2 and ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address"]
    assert signature(method) == "remainingAssets(address,uint256)" and method["stateMutability"] == "view"
    assert [p["type"] for p in method["outputs"]] == ["uint256"]
    tag, balance, convert, total = [rpc.keccak(s.encode())[:10] for s in (
        signature(method), "balanceOf(address)", "convertToAssets(uint256)", "totalAssets()")]
    vault = create(rpc, evm.deployer, vault_code((balance, convert, total)))
    init, runtime = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
    client = create(rpc, evm.deployer, runtime, init + bytes.fromhex(word(vault)))

    def check(redeemed, replies, steps, expected=None, *, account=owner, tail=""):
        words = (v for r in replies for v in (r.value, r.size, int(r.ok)))
        execute(rpc, dict(evm.base, to=vault, data="0x"+encode(words)), (True, "0x"))
        result = "0x" if expected is None else "0x"+word(expected)
        data = tag + encode((account, redeemed)) + tail
        calls = evm.send(caller, client, data, ok=expected is not None, reply=result)
        inputs = [balance + word(account)]
        if steps >= 2:
            inputs.append(convert + word(replies[0].value - redeemed))
        if steps == 3:
            inputs.append(total)
        for child, request, reply in zip(calls, inputs, replies[:steps], strict=True):
            assert not check_call(child, "STATICCALL", client, vault, request, reply.data(), ok=reply.ok)

    # Distinguish the return value from shares, remaining shares and total assets.
    normal = (Reply(1009), Reply(57), Reply(901))
    check(237, normal, 3, 57)
    check(1009, normal, 3, 57, account=0, tail="ffaa")
    check(1010, normal, 1)  # Underflow must stop before convertToAssets.
    check(MAX, normal, 1)
    check(0, (Reply(0), Reply(0), Reply(0)), 3, 0)
    check(1 << 240, (Reply(MAX), Reply(MAX), Reply(MAX)), 3, MAX, account=(1 << 160)-1)
    check(1, (Reply(MAX), Reply(902), Reply(901)), 3)  # assets > total

    # Even if an invalid reply were decoded as zero, no later guard
    # would reject it. This isolates each failure from arithmetic checks.
    valid = (Reply(1009), Reply(0), Reply(901))
    check(0, valid, 3, 0)
    for i in range(3):
        for ok in (False, True):
            for size in (0, 1, 31, 32, 33, 64, 257):
                if ok and size == 32:
                    continue
                replies = list(valid)
                replies[i] = replace(replies[i], size=size, ok=ok)
                check(0, replies, i+1)

    # Reject malformed external arguments before the vault can observe a read.
    data = tag + encode((owner, 257))
    tx = dict(evm.base, to=client, data=data)
    execute(rpc, dict(tx, value="0x1"), (False, "0x"))
    for end in range(2, len(data), 2):
        execute(rpc, dict(tx, data=data[:end]), (False, "0x"))
    for bit in (160, 255):
        dirty = tag + encode((int(owner, 16) | (1 << bit), 257))
        execute(rpc, dict(tx, data=dirty), (False, "0x"))
    execute(rpc, dict(tx, data="0xffffffff"+data[10:]), (False, "0x"))
    print("VaultPreview passed on Cancun with three ordered reads and controlled replies.")


if __name__ == "__main__":
    standalone(exercise, __doc__)
