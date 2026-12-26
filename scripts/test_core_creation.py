"""Creations with any bytes behind the creation code. The theorem speaks about all of them.

    python3 -B scripts/test_core_creation.py

If the bytes do not encode arguments of the right types, the creation has to fail. So a package whose
constructor lacks one of its checks must not verify, although it does the right thing for every encoding
that a compiler would write. On Anvil the packages that verify refuse the malformed creations, and accept
those that only look unusual: surplus bytes, and a string that stands somewhere else. A transaction creates
each of them, and so does a foreign contract by CREATE.

The child of a verified contract is checked in the same way. Its constructor is altered in its own package
and in the code of its creator, which alone would never send malformed bytes. A constructor whose loop never
ends gets an answer as well.
"""
from functools import partial
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT)]
from backend.core import chain
from backend.core.evm import selector
from core_suite import DRIVER, ENOUGH, FAST, NEVER, accept, need, parallel, read_hex, reject, write_image

SENDER, FACTORY = 0xa11ce001, 0xa11ce002
# Creates a contract from its input by CREATE and returns the address, or zero.
CREATE = bytes.fromhex("365f5f37365f5ff05f5260205ff3")
MAKER, BOX, RAISED = (ROOT / f"tests/core/small/{name}.hence" for name in ("Maker", "Box", "Raised"))
FEED = 0xfeed
TEXT = b"a title"


def words(*values):
    return b"".join(n.to_bytes(32) for n in values)


def string(at, text=TEXT, length=None):
    """The head names the place AT. The string stands there, behind zeros."""
    return words(at).ljust(at, b"\0") + words(len(text) if length is None else length) + text.ljust((len(text) + 31) // 32 * 32, b"\0")


def feed(node, a, hints):
    """The address that the constructor kept, in the storage or at each of its places in the code."""
    place = hints["places"]["feed"]
    if "code" in place:
        code = bytes.fromhex(node.rpc("eth_getCode", chain.address(a), "latest")[2:])
        values = {int.from_bytes(code[at:at + n]) for at, n, *_ in place["code"]}
        return values.pop() if len(values) == 1 else None
    slot, = hints["layout"]["entries"][place["entry"]]["scalar"]
    return int(node.rpc("eth_getStorageAt", chain.address(a), hex(slot), "latest"), 16)


def title(node, a, _):
    said = bytes.fromhex(node.rpc("eth_call", {"to": chain.address(a), "data": f"0x{selector('get()'):08x}"}, "latest")[2:])
    return said[64:64 + int.from_bytes(said[32:64])]


# For each source: how to read what the constructor stored, creations with this value, malformed ones, and
# checks of the constructor that an altered image lacks. SIZE is that of the creation code without arguments.
# Caption does not need the check of the least size: its only argument is a string, and a string that lies
# inside of the bytes takes 32 of them. An image without it verifies.
# Nor does it matter whether the place of the string has a limit of 2^64 or of 2^255: behind each of these places
# there is no byte, since a creation code has at most 49152 (EIP-3860), and the check of the end refuses it. SAME has
# this image, which has to verify. An image without any limit is no wrong one either, although the prover refuses it: where
# the end wraps around 2^256, the length begins with the last bytes of the code itself and is far above 40.
CASES = {
    "examples/core/external/OpenShop.hence": (
        feed, FEED,
        {"the usual argument": words(FEED), "surplus bytes": words(FEED) + b"\xff" * 45},
        {"no argument": b"", "one byte too few": words(FEED)[:-1], "more than an address": words(2**160 + FEED)},
        # PUSH1 160, SHR.
        {"any length": lambda size: (ENOUGH, NEVER),
         "any word as an address": lambda size: (b"\x60\xa0\x1c", b"\x60\xff\x1c")}),
    "tests/core/small/Caption.hence": (
        title, TEXT,
        {"the usual argument": string(32), "surplus bytes": string(32) + b"\xff" * 45, "a string somewhere else": string(101),
         "a string without the zeros at its end": string(32)[:64 + len(TEXT)]},
        {"no argument": b"", "one byte too few": words(32)[:-1], "no string": words(32), "a string that ends behind the last byte": string(32, length=33),
         "a string that begins behind the last byte": words(4096), "a string at 2^64": words(2**64, 7) + TEXT,
         "a string at 2^256 - 32": words(2**256 - 32, 7) + TEXT, "a string that is too long for its type": string(32, b"x" * 41)},
        # PUSH2 SIZE, CODESIZE, SUB. PUSH1 40, DUP3, GT.
        {"a string that ends one byte behind the last byte": lambda size: (
             b"\x61" + size + b"\x38\x03", b"\x61" + (int.from_bytes(size) - 1).to_bytes(2) + b"\x38\x03"),
         "a string that ends behind the last byte": lambda size: (b"\x61" + size + b"\x38\x03", b"\x61\0\0\x38\x03"),
         "a string that is too long for its type": lambda size: (b"\x60\x28\x82\x11", b"\x60\x29\x82\x11")}),
    "tests/core/small/Titles.hence": (
        lambda node, a, _: node.rpc("eth_call", {"to": chain.address(a), "data": f"0x{selector('both()'):08x}"}, "latest"),
        "0x" + (words(64, 128, len(TEXT)) + TEXT.ljust(32, b"\0") + words(0)).hex(),
        {"the usual arguments": words(64, 128, len(TEXT)) + TEXT.ljust(32, b"\0") + words(0),
         "the strings in the other order": words(96, 64, 0, len(TEXT)) + TEXT},
        {"no argument": b"", "32 zeros, which would be two empty strings at 0": words(0)},
        {"any length": lambda size: (ENOUGH, NEVER)}),
}

# Another check that refuses the same bytes. Such an image is no wrong one, so it has to verify, and on Anvil it does the same.
SAME = {"tests/core/small/Caption.hence": {"a limit of 2^255 for the place of the string": lambda size: (b"\x60\x40\x1c", b"\x60\xff\x1c")}}


def altered(package, folder, change):
    """The same package without one check of the constructor."""
    shutil.copytree(package, folder)
    creation, runtime = (read_hex(package / f"{k}.hex") for k in ("creation", "runtime"))
    start, size = json.loads((package / "hints.json").read_text())["creation"]["runtimeOffset"], len(creation)
    old, new = change(size.to_bytes(2))
    need(creation[:start].count(old) == 1 and len(old) == len(new), f"{folder.name}: the constructor does not have this check exactly once")
    write_image(folder, creation=creation[:start].replace(old, new) + creation[start:], runtime=runtime)


def create(node, creation, data):
    """The new contracts, None where there is none: one by a transaction, one by the factory."""
    tx = {"from": chain.address(SENDER), "data": "0x" + (creation + data).hex(), "gas": hex(5_000_000), "gasPrice": "0x0"}
    got = node.receipt(node.rpc("eth_sendTransaction", tx))
    yield int(got["contractAddress"], 16) if int(got["status"], 16) == 1 else None
    tx["to"] = chain.address(FACTORY)
    child = int(node.rpc("eth_call", tx, "latest"), 16)
    need(int(node.receipt(node.rpc("eth_sendTransaction", tx))["status"], 16) == 1, "the factory fails itself")
    yield child or None


def child(tmp):
    """A contract whose child takes any number of bytes."""
    box, maker, folder, bad = (tmp / name for name in ("box", "maker", "any-box", "any-maker"))
    accept(DRIVER, "build", BOX, box)
    accept(DRIVER, "build", MAKER, maker, "--callee", str(BOX), str(box))
    altered(box, folder, lambda size: (ENOUGH, NEVER))
    old, new = (read_hex(x / "creation.hex") for x in (box, folder))
    shutil.copytree(maker, bad)
    images = {name: read_hex(maker / f"{name}.hex") for name in ("creation", "runtime")}
    need(all(code.count(old) == 1 for code in images.values()), "the creator does not contain its child exactly once")
    write_image(bad, **{name: code.replace(old, new) for name, code in images.items()})
    return partial(reject, DRIVER, "the child of Maker takes any length", "verify", MAKER, bad, "--callee", str(BOX), str(folder), *FAST,
                   reasons={"callee"}, methods=["constructor"], goal="size")


def endless(tmp):
    """A constructor whose loop never ends, because the number of rounds left alternates between 2 and 3."""
    package, folder = tmp / "raised", tmp / "endless"
    accept(DRIVER, "build", RAISED, package)
    altered(package, folder, lambda _: (b"\x60\x01\x90\x91\x03", b"\x60\x01\x90\x91\x18"))      # SUB becomes XOR
    return partial(reject, DRIVER, "a constructor that never ends", "verify", RAISED, folder, *FAST,
                   reasons={"unsupported"}, methods=["constructor"], goal="takes more than 10000 steps")


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="creation-") as tmp:
        tasks, right, made = [child(Path(tmp))], [], 0
        for k, (name, (read, value, good, bad, checks)) in enumerate(CASES.items()):
            package = Path(tmp) / f"good{k}"
            accept(DRIVER, "build", ROOT / name, package)
            creation, hints = read_hex(package / "creation.hex"), json.loads((package / "hints.json").read_text())
            same, wrong = {}, {}
            for j, (what, change) in enumerate(SAME.get(name, {}).items()):
                folder = Path(tmp) / f"same{k}-{j}"
                altered(package, folder, change)
                same[what] = read_hex(folder / "creation.hex")
                right.append(partial(accept, DRIVER, "verify", ROOT / name, folder, *FAST))
            for j, (what, change) in enumerate(checks.items()):
                folder = Path(tmp) / f"bad{k}-{j}"
                altered(package, folder, change)
                wrong[what] = read_hex(folder / "creation.hex")
                tasks.append(partial(reject, DRIVER, f"{Path(name).stem} takes {what}", "verify", ROOT / name, folder, *FAST,
                                     reasons={"condition"}, methods=["constructor"]))
            with chain.anvil() as node:
                node.many([("anvil_setBalance", chain.address(SENDER), hex(10**20)), ("anvil_impersonateAccount", chain.address(SENDER)),
                           ("anvil_setCode", chain.address(FACTORY), "0x" + CREATE.hex())])
                for image, code in {"": creation, **{f" and {x}": c for x, c in same.items()}}.items():
                    for what, data in good.items():
                        need(all(a is not None and read(node, a, hints) == value for a in create(node, code, data)),
                             f"{name}: a creation with {what}{image} does not store its argument")
                    for what, data in bad.items():
                        need(list(create(node, code, data)) == [None, None], f"{name}: a creation with {what}{image} succeeds")
                for what, code in wrong.items():      # a wrong image creates the contract with malformed bytes, by a transaction and in the factory
                    need(any(None not in tuple(create(node, code, data)) for data in bad.values()), f"{name}: the image that takes {what} is not wrong on Anvil")
            made += 2 * (1 + len(same)) * (len(good) + len(bad))
        tasks.append(endless(Path(tmp)))
        parallel(tasks + right, 2)
    print(f"creation: {len(CASES)} packages verified, {made} creations as specified, {len(tasks)} altered images rejected, "
          f"{len(right)} that does the same verified")


if __name__ == "__main__":
    main()
