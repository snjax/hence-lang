"""Render Market replay inputs inside FormalEVM.Request. Lean derives all outcomes."""
import json
import re

from bundle import fields, nat
import verify


def _bytes(value):
    if type(value) is not str or not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", value):
        raise ValueError("Expected byte-aligned hex with a 0x prefix")
    return list(bytes.fromhex(value[2:]))


def _flag(value):
    if type(value) is not bool:
        raise ValueError("Expected a boolean")
    return "true" if value else "false"


def _array(items):
    if type(items) is not list:
        raise ValueError("Expected an array")
    return items


def _pairs(items, width):
    seen = set()
    for pair in _array(items):
        if type(pair) is not list or len(pair) != 2:
            raise ValueError("Expected a pair")
        key = nat(pair[0], width)
        if key in seen:
            raise ValueError("Duplicate address or storage key")
        seen.add(key)
        yield key, pair[1]


def _access(items):
    access = []
    for address, keys in _pairs(items, 160):
        slots = [nat(k, 256) for k in _array(keys)]
        if len(set(slots)) != len(slots):
            raise ValueError("Duplicate access slot")
        access.append((address, slots))
    return access


def _request(item):
    fields(item, ("sender", "gas", "data"), ("value", "readOnly", "keep", "timestamp", "access"))
    opening = "none"
    if "access" in item and "timestamp" not in item:
        raise ValueError("A request access list requires a transaction opening with timestamp")
    if "timestamp" in item:
        timestamp = nat(item["timestamp"], 256)
        access = _access(item.get("access", []))
        opening = f"some {{timestamp := {timestamp}}}"
        if access:
            opening = (f"some (let acl : EVM.Deployment.AccessList := {access}\n"
                       f"        {{ timestamp := {timestamp}, warm := fun a => (acl.lookup a.val).isSome, "
                       "warmSlot := fun a k => ((acl.lookup a.val).getD []).contains k })")
    return (f"{{ frame := {{ owner := owner, codeAt := owner, sender := {nat(item['sender'], 160)}, "
            f"value := {nat(item.get('value', 0), 256)}, data := {_bytes(item['data'])}, "
            f"gas := {nat(item['gas'], 64)}, readOnly := {_flag(item.get('readOnly', False))} }}, "
            f"opening := {opening}, keep := {_flag(item.get('keep', True))} }}")


def _allocations(items, parties):
    rows = []
    for item in _array(items):
        fields(item, (*parties, "amount"))
        addresses = tuple(nat(item[k], 160) for k in parties)
        rows.append((*addresses, nat(item["amount"], 256)))
    return rows


def _seeds(items):
    seeds = {}
    for item in _array(items):
        fields(item, ("address", "creator"), ("transfers", "approvals", "materialize"))
        address, creator = nat(item["address"], 160), nat(item["creator"], 160)
        if address in seeds:
            raise ValueError("Duplicate certified token address")
        if "materialize" in item:
            _flag(item["materialize"])
        transfers = _allocations(item.get("transfers", []), ("to",))
        approvals = _allocations(item.get("approvals", []), ("owner", "spender"))
        seeds[address] = (f"{{ address := {address}, creator := {creator}, "
                          f"transfers := {transfers}, approvals := {approvals} }}")
    if not seeds:
        raise ValueError("Expected at least one certified token")
    return seeds


def materialized(batch: dict) -> list[int]:
    """Addresses simulated from seeds in a JSON object already validated by render."""
    return [t["address"] for t in batch.get("certifiedTokens", []) if t.get("materialize") is True]


def _install(addresses):
    # Use the certified model itself for the final state, including aliases,
    # repeated transfers and overwritten allowances. An invalid initial state
    # is rejected by Replay.acceptsToken, even when its slot list is empty.
    return f"""  let models := replayTokens.filter fun t => ({addresses} : List Nat).contains t.address.val
  let codes := codes ++ models.map fun t => (t.address.val, Token.code)
  let slots := slots ++ models.flatMap fun t =>
    match t.initial with
    | none => []
    | some s => (Token.cells t.creator.val [] t.extra).map fun c => ((t.address.val, c.slot), s c.key)
"""


def render(data: bytes) -> str:
    """Emit only definitions containing validated literal inputs and fixed expressions."""
    batch = json.loads(data.decode("utf-8"), object_pairs_hook=verify.unique)
    fields(batch, ("sender", "nonce", "gas", "fuel", "requests"), ("accounts", "access", "certifiedTokens"))
    sender, nonce = nat(batch["sender"], 160), nat(batch["nonce"], 64)
    if nonce == 2**64 - 1:
        raise ValueError("CREATE must be able to increment the nonce")
    gas, fuel = nat(batch["gas"], 64), nat(batch["fuel"], 64)
    tokens = _seeds(batch["certifiedTokens"]) if "certifiedTokens" in batch else {}
    models = materialized(batch)
    simulated = set(models)
    balances, nonces, codes, storage = {}, [], [], []
    for account in _array(batch.get("accounts", [])):
        fields(account, ("address",), ("balance", "nonce", "code", "storage"))
        address = nat(account["address"], 160)
        if address in balances:
            raise ValueError("Duplicate account address")
        balances[address] = nat(account.get("balance", 0), 256)
        if address in simulated:
            if "code" in account or "storage" in account:
                raise ValueError("Materialized tokens cannot specify account code or storage")
            nonces.append((address, nat(account.get("nonce", 1), 64)))
            continue
        nonces.append((address, nat(account.get("nonce", 0), 64)))
        codes.append((address, _bytes(account.get("code", "0x"))))
        for key, value in _pairs(account.get("storage", []), 256):
            storage.append(((address, key), nat(value, 256)))
    nonces.extend((address, 1) for address in models if address not in balances)
    installed = {address for address, code in codes if code}
    if tokens.keys() - simulated - installed:
        raise ValueError("Certified token requires an account with nonempty code")
    access = _access(batch.get("access", []))
    requests = ",\n      ".join(_request(r) for r in _array(batch["requests"]))
    owner = "  let owner := EVM.Create.address sender nonce\n" if requests else ""
    before = after = install = ""
    if tokens:
        seeds = "def replayTokens : List IR.Auto.TokenSeed.Seed := [" + ",\n  ".join(tokens.values()) + "]\n"
        if models:
            before, install = seeds + "\n", _install(models)
        else:
            after = "\n" + seeds
    return f"""{before}def replayBatch : Market.Replay.Batch :=
  let sender : World.Address := {sender}
  let nonce : Nat := {nonce}
{owner}  let balances : List (Nat × Nat) := {list(balances.items())}
  let nonces : List (Nat × Nat) := {nonces}
  let codes : List (Nat × EVM.Bytes) := {codes}
  let slots : List ((Nat × Nat) × Nat) := {storage}
{install}  let readSlot := fun (a : World.Address) (k : Nat) => (slots.lookup (a.val, k)).getD 0
  {{ before := {{
      state := {{ original := readSlot, current := readSlot }}
      balance := fun a => (balances.lookup a.val).getD 0
      nonce := fun a => (nonces.lookup a.val).getD 0
      code := fun a => (codes.lookup a.val).getD [] }}
    sender := sender, nonce := nonce, gas := {gas}, access := {access}
    inputs := [{requests}] }}

def replayFuel : Nat := {fuel}
{after}"""
