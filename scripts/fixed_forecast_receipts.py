"""Check the JSON rendering of Forecast.Priced against the certified token schedule."""
from bundle import fields, nat
from gas_meter import intrinsic
from market_history import _array, _bytes


# Forecast.predict accepts these queries and two transfer operations only.
# Each action ends in one uint256 amount after its address arguments.
# signature: selector, address arguments, static, entries in the exported footprint
_TOKEN = {
    "totalSupply()": (0x18160ddd, 0, True, 0),
    "balanceOf(address)": (0x70a08231, 1, True, 1),
    "allowance(address,address)": (0xdd62ed3e, 2, True, 1),
    "transfer(address,uint256)": (0xa9059cbb, 1, False, 2),
    "transferFrom(address,address,uint256)": (0x23b872dd, 2, False, 3),
}
_TRANSFER = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef


def _octets(values):
    return bytes(nat(x, 8) for x in _array(values))


def _child(child, signature, client, remaining):
    fields(child, ("sender", "target", "data", "output", "static", "gas", "used"))
    if type(signature) is not str or signature not in _TOKEN:
        raise ValueError("Unsupported Fixed forecast token method")
    selector, addresses, static, footprint = _TOKEN[signature]
    target = nat(child["target"], 160)
    if nat(child["sender"], 160) != client or target <= 10 or target == client:
        raise ValueError("Invalid Fixed forecast token frame")
    if not 0 < nat(child["used"], 64) <= nat(child["gas"], 64) <= remaining:
        raise ValueError("Invalid Fixed forecast child gas")
    data, output = _octets(child["data"]), _octets(child["output"])
    if (child["static"] is not static or data[:4] != selector.to_bytes(4, "big") or
            len(data) != 4 + 32 * (addresses + int(not static)) or len(output) != 32):
        raise ValueError("Fixed forecast child differs from token ABI")
    parties = [nat(int.from_bytes(data[i:i + 32], "big"), 160) for i in range(4, 4 + 32 * addresses, 32)]
    event = None
    if not static:
        if 0 in parties or int.from_bytes(output, "big") != 1:
            raise ValueError("Invalid Fixed forecast transfer")
        src, dst = parties if addresses == 2 else (client, parties[0])
        event = (target, [_TRANSFER, src, dst], data[-32:])
    return [target] * footprint, event


def validate(request, call, client):
    """Check consistency, leaving proof of state, gas and storage slots to Lean.

    The enclosing forecast report checks the client's ABI and token allowlist.
    totalSupply has no storage cells, so its target also needs that allowlist.
    """
    fields(call, ("signature", "frame", "cells", "requests", "returns", "intrinsic",
                  "gross", "refund", "used", "children", "logs"))
    if nat(client, 160) <= 10 or type(call["signature"]) is not str:
        raise ValueError("Invalid Fixed forecast client")
    for word in _array(call["returns"]):
        nat(word, 256)
    base, frame, gross, refund, used = (
        nat(call[k], 64) for k in ("intrinsic", "frame", "gross", "refund", "used"))
    if (base != intrinsic(bytes(_bytes(request["data"]))) or not base < gross <= base + frame or
            refund > gross // 5 or used != gross - refund):
        raise ValueError("Invalid Fixed forecast transaction gas")

    targets, events = [], []
    spent = 0
    for child, method in zip(_array(call["children"]), _array(call["requests"]), strict=True):
        cells, event = _child(child, method, client, frame - spent)
        spent += child["used"]
        targets.extend(cells)
        if event is not None:
            events.append(event)
    if spent > gross - base:
        raise ValueError("Fixed forecast child costs exceed execution cost")
    recorded = []
    for cell in _array(call["cells"]):
        fields(cell, ("token", "slot"))
        nat(cell["slot"], 256)
        recorded.append(nat(cell["token"], 160))
    if targets != recorded:
        raise ValueError("Fixed forecast children differ from token footprint")

    # The client can emit its own events. Each successful transfer in Token.code
    # emits exactly one Transfer, including zero amounts and self-transfers.
    observed = []
    for log in _array(call["logs"]):
        fields(log, ("address", "topics", "data"))
        address = nat(log["address"], 160)
        topics = [nat(topic, 256) for topic in _array(log["topics"])]
        data = _octets(log["data"])
        if len(topics) > 4:
            raise ValueError("Too many Fixed forecast log topics")
        if address != client:
            observed.append((address, topics, data))
    if observed != events:
        raise ValueError("Fixed forecast logs differ from token transfers")
