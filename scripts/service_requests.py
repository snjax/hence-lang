"""Input-only service histories shared by the two linked pool verifiers."""
import hashlib
import json

import verify
from verify_market import bounded


def read_requests(path):
    """Fresh frame inputs only. Never accept a claimed exit or a child transcript."""
    raw = bounded(path, 4 * 1024 * 1024)
    rows = json.loads(raw, object_pairs_hook=verify.unique)
    return frame_inputs(rows, raw)


def frame_inputs(rows, raw, *, allow_empty=False):
    from fixed_project_replay import _bytes, _hex
    if not isinstance(rows, list) or (not rows and not allow_empty):
        raise ValueError("--requests requires a nonempty JSON array")
    import gas_meter
    terms = []
    for row in rows:
        required = {"from", "to", "input", "frameGas", "timestamp", "keep"}
        if not isinstance(row, dict) or row.keys() - {"gasPrice", "value", "accessList"} != required:
            raise ValueError("--requests expects only from, to, input, frameGas, timestamp, keep and optional payment")
        sender, target = _hex(row["from"], 20), _hex(row["to"], 20)
        data, gas, now, keep = _bytes(row["input"]), row["frameGas"], row["timestamp"], row["keep"]
        if (type(gas) is not int or not 0 <= gas < 2**64 or type(now) is not int or
                not 0 <= now < 2**256 or type(keep) is not bool):
            raise ValueError("expected uint64 frameGas, uint256 timestamp and boolean keep")
        if "gasPrice" in row:
            price, value = row["gasPrice"], row.get("value", 0)
            if not keep or any(type(v) is not int or not 0 <= v < 2**256 for v in (value, price)):
                raise ValueError("priced calls require keep=true, uint256 gasPrice and uint256 value")
            access = gas_meter.access_list(row.get("accessList", []))
            limit = gas + gas_meter.intrinsic(bytes.fromhex(row["input"][2:])) + gas_meter.access_fee(access)
            if limit >= 2**64:
                raise ValueError("transaction gas limit exceeds uint64")
            terms.append(f"ServiceReplay.Request.funded {sender} {target} {value} {data} "
                         f"({gas} + Access.intrinsic {data} + EVM.Deployment.accessFee {access}) "
                         f"{price} {now} {access}")
        else:
            if "value" in row or "accessList" in row:
                raise ValueError("value and accessList require gasPrice")
            terms.append(f"some (JournalReplay.call {sender} {target} {data} {gas} {now} {str(keep).lower()})")
    selectors = [(row["to"].lower(), row["input"][:10].lower()) for row in rows if not row.get("value", 0)]
    return terms, hashlib.sha256(raw).hexdigest(), selectors
