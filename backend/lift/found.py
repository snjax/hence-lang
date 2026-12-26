"""What an ABI and the two codes of a contract say when nobody has the output of its compiler."""
import json
import urllib.parse
import urllib.request

from ..core.evm import selector
from . import families

ZEROS = bytes(32)


def abi(text):
    """The ABI in a file: the list itself, an artifact with the key `abi`, or the answer of an explorer, which has the list as a text."""
    x = json.loads(text)
    while not isinstance(x, list):
        if isinstance(x, str):
            x = json.loads(x)
        elif isinstance(x, dict) and ("abi" in x or "result" in x):
            x = x["abi"] if "abi" in x else x["result"]
        else:
            raise ValueError("this is no ABI")
    if not all(isinstance(e, dict) for e in x):
        raise ValueError("this is no ABI")
    # Solidity before 0.4.16 and Vyper before 0.2 write `constant` and `payable`.
    return [{"type": "function", "inputs": [], **({"outputs": []} if e.get("type", "function") == "function" else {}), **e} for e in x]


def methods(abi):
    """Signature -> selector, as compilers write it."""
    return {n: f"{selector(n):08x}" for n in (families.spelt(e) for e in abi if e["type"] == "function")}


def pushes(code):
    """Where a PUSH32 of zeros has its 32 bytes. The compilers leave room for an immutable like that and never write a zero so long."""
    out, pc = [], 0
    while pc < len(code):
        n = code[pc]-0x5f if 0x5f < code[pc] < 0x80 else 0
        if n == 32 and code[pc+1:pc+33] == ZEROS:
            out.append(pc+1)
        pc += 1+n
    return out


def compiled(chain, creation):
    """The code on the chain inside of the creation code. Gives the code as the compiler has made it, where it stands, the
    places that the constructor has filled, and the number of words that it has put behind the code, as Vyper does. Places with
    one value on the chain count as one immutable. None if the creation code does not have this code."""
    here = creation.find(chain[:32])
    while here >= 0:
        plain = creation[here:here+len(chain)]
        if len(plain) == len(chain):
            holes = pushes(plain)
            filled = bytearray(plain)
            for at in holes:
                filled[at:at+32] = chain[at:at+32]
            if filled == chain:
                groups = {}
                for at in holes:
                    groups.setdefault(chain[at:at+32], []).append({"start": at, "length": 32})
                return plain, here, {str(i+1): ps for i, ps in enumerate(groups.values())}, 0
        here = creation.find(chain[:32], here+1)
    for n in range(1, len(chain)//32):
        if (here := creation.find(chain[:-32*n])) >= 0:
            return chain[:-32*n], here, {}, n
    return None


def ends(creation, end):
    """Where the code of the compiler can end and the arguments of the constructor begin, the longest first. The constructor reads
    them from there, so the place stands in it as a number. END is where the code of the contract ends in the creation code."""
    numbers, pc = set(), 0
    while pc < len(creation):
        n = creation[pc]-0x5f if 0x5f < creation[pc] < 0x80 else 0
        if 0 < n < 5:
            numbers.add(int.from_bytes(creation[pc+1:pc+1+n], "big"))
        pc += 1+n
    return sorted((x for x in numbers if end <= x <= len(creation)), reverse=True)


def fetched(url, transaction):
    """The runtime code, the creation code with the arguments behind it, and where they are from. URL is a node, TRANSACTION the
    one that created the contract."""
    def ask(method, *params):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
        head = {"Content-Type": "application/json", "User-Agent": "curl/8"}
        try:
            with urllib.request.urlopen(urllib.request.Request(url, body, head), timeout=30) as answer:
                out = json.loads(answer.read())
        except (OSError, ValueError) as e:      # the rest of the address can have a key in it
            at = urllib.parse.urlsplit(url)
            raise ValueError(f"the node at {at.hostname}{f':{at.port}' if at.port else ''} does not answer {method}: {getattr(e, 'reason', None) or e}") from None
        if "error" in out or out.get("result") is None:
            raise ValueError(f"the node does not answer {method}: {out.get('error', {}).get('message', 'it knows nothing about this transaction')}")
        return out["result"]
    made = ask("eth_getTransactionByHash", transaction)
    if made.get("to"):
        raise ValueError("this transaction calls a contract. If that one has created yours, its creation code stands in no transaction. "
                         "Take it from a trace or an explorer, and give a folder with runtime.hex, creation.hex and abi.json")
    receipt = ask("eth_getTransactionReceipt", transaction)
    code = ask("eth_getCode", receipt["contractAddress"], "latest")
    if len(code) < 4:
        raise ValueError(f"no code stands at {receipt['contractAddress']}")
    return code, made["input"], {"chain": int(ask("eth_chainId"), 16), "address": receipt["contractAddress"], "transaction": transaction,
                                 "block": int(receipt["blockNumber"], 16)}
