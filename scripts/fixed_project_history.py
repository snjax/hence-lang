"""Read a workload as data. Only explicit replays check receipt outcomes."""
from collections import Counter
from dataclasses import dataclass, field
from hashlib import sha256
import json
import re

import fixed_pair_scope
import gas_meter
from verify import unique


@dataclass
class Workload:
    digest: str
    addresses: dict
    requests: list
    counts: Counter
    nested: int
    rows: int
    trace: list
    roles: dict
    replays: list = field(default_factory=list)
    targets: list = field(default_factory=list)

    def summary(self):
        return dict(sha256=self.digest, addresses=self.addresses, transactions=self.rows,
                    nested=self.nested, callsByRole=dict(self.counts))

    def report(self):
        report = self.summary()
        if self.replays:
            report["replays"] = [r.report() for r in self.replays]
        return report

    def scope(self, client):
        """Leave key decoding to the actual DSL endpoints and pair metadata in Lean."""
        sources = [r.workload for r in self.replays] or [self]
        return list(dict.fromkeys(q for source in sources
                                  for i, requests in enumerate(source.requests) if (i == 0) == client
                                  for q in requests))


def transaction_access(row, *, child=False):
    """Only the transaction envelope pays for (and seeds) an access list."""
    if "accessList" not in row:
        return []
    if child:
        raise ValueError("accessList is forbidden on child frames")
    return gas_meter.access_list(row["accessList"])


def read(path, client, fields, indices, *, static_from=()):
    if not isinstance(client, str) or not client or client in fields:
        raise ValueError("history.clientRole must be distinct from provider roles")
    roles = dict(zip(fields, indices, strict=True))
    if not set(static_from) <= roles.keys():
        raise ValueError("static query must originate from a provider")
    roles[client] = 0
    dest, addresses, counts = {}, {}, Counter()
    requests = [[] for _ in range(1 + max(indices, default=0))]
    targets = [[] for _ in requests]
    data = path.read_bytes()
    nested = rows = 0
    trace = []

    def frame(row, parent=None):
        if not isinstance(row, dict) or not {"type", "from", "to", "input", "value"} <= row.keys():
            raise ValueError("missing history frame fields")
        transaction_access(row, child=parent is not None)
        target = row["to"]
        if not isinstance(target, str) or not re.fullmatch(r"0x[0-9a-fA-F]{40}", target):
            raise ValueError("expected 20-byte history destination")
        target = target.lower()
        (request,) = fixed_pair_scope._requests([{"data": row["input"], "value": row["value"],
                                                 "from": row["from"]}])
        if row.get("calls", []) != [] or (parent is not None and row.get("children", []) != []):
            raise ValueError("only one level of child frames is supported")
        if row["type"] == "CREATE" and parent is None:
            role = row.get("role")
            if (not isinstance(role, str) or role not in roles or role in addresses or
                    target in dest or row.get("ok") is not True or row["children"]):
                raise ValueError("expected exactly one successful local CREATE per project role")
            dest[target], addresses[role] = role, target
            return
        if target not in dest:
            raise ValueError("history destination has no preceding deployment")
        role = dest[target]
        if parent is None:
            if (row.get("role") != role or row["type"] != "CALL" or
                    (role != client and role not in static_from and row["children"])):
                raise ValueError("expected a direct call to its declared role")
        elif dest[parent.lower()] in static_from:
            if (role != client or request[0] != int(parent, 16) or
                    row["type"] != "STATICCALL" or request[1]):
                raise ValueError("expected isolated static query from provider to client")
        elif (role == client or request[0] != int(parent, 16) or
              row["type"] not in ("CALL", "STATICCALL") or (row["type"] == "STATICCALL" and request[1])):
            raise ValueError("expected a child call from the client to a provider")
        requests[roles[role]].append(request)
        targets[roles[role]].append(target)
        counts[role] += 1

    for rows, line in enumerate(data.splitlines(), 1):
        row = json.loads(line, object_pairs_hook=unique)
        if (not isinstance(row, dict) or type(row.get("index")) is not int or row["index"] != rows
                or not isinstance(row.get("children"), list)):
            raise ValueError(f"expected transaction {rows} and its children")
        frame(row)
        trace.append(row)
        for child in row["children"]:
            frame(child, row["to"])
            nested += 1
    if addresses.keys() != roles.keys() or not all(requests):
        raise ValueError("history needs all deployments and at least one call to every image")
    return Workload(sha256(data).hexdigest(), addresses, requests, counts, nested, rows, trace, roles, targets=targets)


def forecast(rows, copies, methods):
    """Use the same padded selector as the dispatcher, even on reverted calls."""
    tags = {tag: name for name, (tag, _, _) in methods.items()}
    weights = Counter()
    moves = zeros = 0
    for _, _, data in rows:
        tag = int.from_bytes(data[:4].ljust(4, b"\0"), "big")
        weights[tags.get(tag, f"0x{tag:08x}")] += 1
        # Count only complete ERC-20 amount words for the zero branch.
        offset = {0xa9059cbb: 36, 0x23b872dd: 68}.get(tag)
        if tag in tags and offset and len(data) >= offset + 32:
            moves += 1
            zeros += not any(data[offset:offset+32])
    return dict(expected_calls=(len(rows) + copies // 2) // copies, call_weights=dict(weights),
                zero_transfer_percent=(100 * zeros + moves // 2) // moves if moves else 0)
