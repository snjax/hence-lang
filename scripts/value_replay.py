"""Turn a Cancun transcript with ETH transfers into closed Lean values.

Roles select byte images from the calling linker. Never use the manifest's
file names to choose code, or splice its strings into Lean declarations.
"""
from hashlib import sha256
import json

import gas_meter
from fixed_project_replay import _bytes, _exit, _hex, _log, gas_column
from verify import unique
from verify_market import bounded


def uint(n, bits=256):
    if type(n) is not int or not 0 <= n < 2**bits:
        raise ValueError(f"expected uint{bits}")
    return n


def account(a):
    return _hex(a, 20).lower()


def balances(book, accounts=None):
    if not isinstance(book, dict) or not book or any(account(a) != a for a in book):
        raise ValueError("expected canonical initial or post ETH balances")
    if accounts is not None and book.keys() != accounts:
        raise ValueError("ETH balance coverage changed")
    return "[" + ", ".join(f"({a}, {uint(book[a])})" for a in sorted(book)) + "]"


def transaction_access(row):
    # Keep order and duplicates: each occurrence incurs an intrinsic charge.
    return gas_meter.access_list(row.get("accessList", []))


def descendants(children, path, accounts, static=False):
    if not isinstance(children, list):
        raise ValueError("expected child list")
    for c in children:
        if "accessList" in c:
            raise ValueError("accessList is only valid on a top-level transaction")
        sender, target = account(c["from"]), account(c["to"])
        if sender != path[-1] or target not in accounts:
            raise ValueError("expected a chain of declared accounts")
        amount = uint(c["value"])
        read_only = static or c["type"] == "STATICCALL"
        if c["type"] not in ("CALL", "STATICCALL") or (read_only and amount):
            raise ValueError("invalid ETH call kind")
        kind = ".staticCall" if c["type"] == "STATICCALL" else f".call {amount}"
        limit, used = uint(c["gas"], 64), uint(c["gasUsed"], 64)
        if used > limit:
            raise ValueError("invalid child gas usage")
        yield f'⟨{kind}, {sender}, {target}, {_bytes(c["input"])}, {_exit(c)}, {limit}, {used}, {len(path)}⟩'
        yield from descendants(c["children"], path + (target,), accounts, read_only)


def transaction(t, deploy, accounts, used):
    sender, target = account(t["from"]), account(t["to"])
    limit = uint(t["gasLimit"], 64)
    if sender not in accounts or not 0 < used <= limit or type(t["ok"]) is not bool:
        raise ValueError("invalid receipt envelope")
    children = list(descendants(t["children"], (target,), accounts))
    if deploy is not None:
        if (t["type"] != "CREATE" or t["output"] != "runtime" or t["error"] is not None
                or not t["ok"] or children):
            raise ValueError("expected successful local deployment")
        item, result = f"some {deploy}", f".returned image{deploy}"
    else:
        if t["type"] != "CALL":
            raise ValueError("expected a call after the deployment prefix")
        item, result = "none", _exit(t)
    if not isinstance(t["logs"], list):
        raise ValueError("expected receipt logs")
    logs = ", ".join(map(_log, t["logs"]))
    step = (f'⟨{item}, {sender}, {target}, {_bytes(t["input"])}, {limit}, {used}, '
            f'{uint(t["timestamp"])}, {result}, [{logs}], [{", ".join(children)}], '
            f'{uint(t["value"])}, {uint(t["effectiveGasPrice"])}, {balances(t["balances"], accounts)}, '
            f'{transaction_access(t)}⟩')
    return step, len(children)


def check_images(entries, images):
    """Bind creation and runtime bytes in role order. Ignore manifest paths."""
    if not isinstance(entries, list) or len(entries) != len(images):
        raise ValueError("wrong receipt image count")
    for index, (info, pair) in enumerate(zip(entries, images, strict=True)):
        for name, code in zip(("creation", "runtime"), pair, strict=True):
            raw = info.get(name) if isinstance(info, dict) else None
            if (not isinstance(raw, dict) or raw.get("sha256") != sha256(code).hexdigest()
                    or uint(raw.get("bytes")) != len(code)):
                raise ValueError(f"history image differs from supplied bytecode (image {index}, {name})")


class Replay:
    def __init__(self, directory, indices, column, images):
        try:
            self._read(directory, indices, column, images)
        except (KeyError, AttributeError, TypeError, RecursionError) as exc:
            raise ValueError(f"invalid ETH replay in {directory}") from exc

    def _read(self, directory, indices, column, images):
        m = json.loads(bounded(directory / "inputs.json", 100_000), object_pairs_hook=unique)
        data = bounded(directory / "history.jsonl", 16_000_000)
        gas = bounded(directory / "gas.tsv", 1_000_000)
        if (m["sha256"] != sha256(data).hexdigest() or m["gasSha256"] != sha256(gas).hexdigest()
                or m["column"] != column or m["hardfork"] != "Cancun"):
            raise ValueError("wrong receipt data, column or hardfork")
        if ({k: uint(i) for k, i in m["indices"].items()} != indices or
                set(indices.values()) != set(range(len(images)))):
            raise ValueError("role to image mapping differs")
        check_images(m["images"], images)
        self.addresses = {k: account(v) for k, v in m["addresses"].items()}
        self.opening = m["initialBalances"]
        self.initial = balances(self.opening)
        accounts = m["initialBalances"].keys()
        roles = m["deployOrder"]
        if (self.addresses.keys() != indices.keys() or not isinstance(roles, list)
                or len(set(self.addresses.values())) != len(indices)
                or not set(self.addresses.values()) <= accounts
                or roles != list(indices)):
            raise ValueError("expected one address and deployment per role")
        rows = [json.loads(line, object_pairs_hook=unique) for line in data.splitlines()]
        used = gas_column(gas, column, len(rows))
        self.nested, self.steps, self.gas = 0, [], sum(used)
        for i, (t, cost) in enumerate(zip(rows, used, strict=True)):
            role = t["role"]
            if (uint(t["index"]) != i + 1 or self.addresses[role] != account(t["to"])
                    or t["from"] != account(t["from"])
                    or (i < len(roles) and role != roles[i])):
                raise ValueError(f"wrong account or receipt order at {i+1}")
            step, count = transaction(t, indices[role] if i < len(roles) else None, accounts, cost)
            self.nested += count
            self.steps.append(step)
        if (len(rows) <= len(roles) or uint(m["transactions"]) != len(rows)
                or uint(m["nested"]) != self.nested or uint(m["gasUsed"]) != self.gas
                or balances(m["closingBalances"], accounts) != balances(rows[-1]["balances"])):
            raise ValueError("receipt summary differs")
        self.images = ", ".join(f"(init{i}, image{i})" for i in range(len(images)))
        self.rows = rows
        self.used = used

    def definition(self):
        steps = ",\n  ".join(self.steps)
        return (f"def initial : ValueReplay.Balances := {self.initial}\n"
                f"def trace : List ValueReplay.Transaction := [\n  {steps}]\n"
                f"def images : ValueReplay.Images := [{self.images}]\n")


def _effects(t, before, used):
    def frames(row, depth=1):
        for c in row["children"]:
            yield depth, tuple(c[k] for k in ("type", "from", "to", "value", "input", "error", "output"))
            yield from frames(c, depth+1)

    delta = {k: n - before[k] for k, n in t["balances"].items()}
    delta[t["from"]] += used * t["effectiveGasPrice"]
    return t["error"], t["output"], t["logs"], list(frames(t)), delta


def comparison_report(candidate, reference):
    """Propose a report. CompareReplay.summarize independently checks every field."""
    if (candidate.initial != reference.initial or candidate.addresses != reference.addresses
            or len(candidate.rows) != len(reference.rows)):
        raise ValueError("histories must share balances, addresses and length")
    deploy, calls = [0, 0, 0], [0, 0, 0]
    regressions, differences = [], []
    before = [candidate.opening, reference.opening]
    fields = ("type", "role", "from", "to", "input", "value", "gasLimit", "timestamp")
    for i, (x, y, a, b) in enumerate(zip(candidate.rows, reference.rows,
                                         candidate.used, reference.used, strict=True), 1):
        if transaction_access(x) != transaction_access(y) or any(x[k] != y[k] for k in fields):
            raise ValueError(f"unaligned transactions at {i}")
        if _effects(x, before[0], a) != _effects(y, before[1], b):
            differences.append(i)
        elif not differences:
            totals = deploy if x["type"] == "CREATE" else calls
            totals[0] += 1
            totals[1] += a
            totals[2] += b
            if a > b:
                regressions.append(i)
        before = x["balances"], y["balances"]

    def costs(row):
        count, market_gas, v1_gas = row
        return dict(count=count, marketGas=market_gas, v1Gas=v1_gas)

    return dict(deploy=costs(deploy), calls=costs(calls),
                regressions=regressions, differences=differences)


def render_comparison(report):
    """Use the same counts, gas totals and indices in the Lean goal and JSON."""
    def totals(row):
        return "⟨" + ", ".join(str(uint(row[k])) for k in ("count", "marketGas", "v1Gas")) + "⟩"

    return (f"{{ deploy := {totals(report['deploy'])}, calls := {totals(report['calls'])}, "
            f"regressions := {list(map(uint, report['regressions']))}, "
            f"differences := {list(map(uint, report['differences']))} }}")


def comparison(candidate, reference):
    return render_comparison(comparison_report(candidate, reference))
