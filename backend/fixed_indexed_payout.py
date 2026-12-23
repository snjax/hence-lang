"""Lower a bounded, indexed quote and its guarded update from the same Fixed DSL.

Join the update continuations only when all lanes perform the same checks,
arithmetic, calls and log. Move a single final write ahead of the sends only
under the host's exclusive gate, with disjoint target slots, protected
scratch and no remaining reads of the old state. As with the shared pair,
the linked proof must cover the entire path, including failures.
"""
from dataclasses import dataclass, replace

if __package__:
    from . import checked, fixed, fixed_calls, fixed_indexed_pair as pair, fixed_payout, fixed_queries as pure, fixed_updates
else:
    import checked
    import fixed
    import fixed_calls
    import fixed_indexed_pair as pair
    import fixed_payout
    import fixed_queries as pure
    import fixed_updates

INFERENCE = "Hence.IR.Auto.InferIndexedPayout"
DRIVER = fixed.ROOT / "scripts/FixedIndexedPayout.lean"


def driver(module):
    return f"import {INFERENCE}\n" + fixed_payout.driver(module) + "\n" + DRIVER.read_text() + "\n"


def _load(module, expr, kernels, helpers):
    data = fixed.query(module, f"Hence.IR.Auto.IndexedPayout.exportPlan ({expr})",
                       INFERENCE, fixed_payout.INFERENCE, "Hence.EVM.Keccak",
                       drivers=(fixed_updates.DRIVER, fixed_payout.DRIVER, DRIVER),
                       options=fixed_payout.OPTIONS)
    return Plan.parse(data, kernels, helpers)


def load(module, methods, indices, storage, kernels, helpers):
    expr = pure.selection(module, methods, indices, storage, kernels)
    return _load(module, "infer_indexed_payout " + expr, kernels, helpers)


def load_plan(module, name, kernels, helpers):
    fixed.validate_names(module, name)
    return _load(module, name, kernels, helpers)


def _same(items):
    first, *rest = items
    if any(x != first for x in rest):
        raise ValueError("divergent indexed effects")
    return first


def _linear(slots):
    base = pure._nat(slots[0])
    if any(pure._nat(x) != base+i for i, x in enumerate(slots)):
        raise ValueError("expected contiguous indexed slots")
    return base


def _column(xs, width, temps):
    words = [pure.operand(x, width, temps) for x in xs]
    if len(set(words)) > 1 and all(k == "slot" for k, _ in words):
        return "indexed", _linear([i for _, i in words])
    return _same(words)


def _send(data, helpers, reserves, immutable):
    ops, amounts = zip(*data)
    calls = tuple(map(fixed_calls.Call.parse, ops))
    if any(c.slot in reserves for c in calls):
        raise ValueError("write would change a call target")
    if calls[0].policy == "optional":
        if len(calls) > helpers.count or any(c != replace(helpers.pay, slot=i) for i, c in enumerate(calls)):
            raise ValueError("unbound indexed payment")
        label = None
    else:
        op = _same(calls)
        names = [name for name, expected in helpers.writes if expected == op]
        if len(names) != 1:
            raise ValueError("unbound fixed payment")
        label, = names
    return label, immutable(_same(amounts))


@dataclass(frozen=True)
class Plan:
    shared: pair.Plan
    selector: int
    limit: tuple
    comparison: fixed_updates.Minimum
    reason: str | None
    calculations: tuple
    base: int
    sends: tuple
    log: dict

    @classmethod
    def parse(cls, data, kernels, helpers):
        p = pair.Plan.parse(data["shared"], kernels)
        rows = data["tails"]
        if len(rows) != len(p.rows[0]):
            raise ValueError("expected one continuation per index")
        steps, posts = zip(*rows)
        post = _same({k: v for k, v in row.items() if k != "writes"} for row in posts)
        width = len(p.inputs) + p.extra
        if (post["name"] != p.action or post["types"] != list(p.inputs) + ["uint256"] * p.extra
                or post["tests"] or post.get("ack") or post.get("before")):
            raise ValueError("unexpected action continuation")
        if any(len(row["writes"]) != 1 for row in posts):
            raise ValueError("expected one final update")
        base = _linear([row["writes"][0][0] for row in posts])
        reserves = range(base, base+len(rows))

        def immutable(x):
            kind, n = pure.operand(x, width, 2)
            if kind == "slot":
                raise ValueError("storage read after early write")
            return kind, n

        first, *rest = zip(*steps, strict=True)
        match _same(first):
            case ["limit", [[op, lower, upper], why]] if why is None or isinstance(why, str):
                comparison = fixed_updates.Minimum(op)
                limit = (pure.operand(lower, width, 2), pure.operand(upper, width, 2))
            case _:
                raise ValueError("expected a lower limit and optional reason")
        sends, calculations = [], []
        for column in rest:
            tag, items = zip(*column)
            if _same(tag) == "send":
                sends.append(_send(items, helpers, reserves, immutable))
            elif not sends and tag[0] == "calc":
                op, a, b = zip(*items)
                op = _same(op)
                if op not in fixed_updates.ARITHMETIC:
                    raise ValueError("unsupported checked operation")
                n = 2 + len(calculations)
                operands = (_column(a, width, n), _column(b, width, n))
                deps = [i for k, i in operands if k == "temp" and i >= 2]
                if deps != ([n-1] if n > 2 else []):
                    raise ValueError("expected a single chain of calculations")
                calculations.append((op, *operands))
            else:
                raise ValueError("expected checked arithmetic followed by payments")
        if (not sends or not calculations or
                any(row["writes"][0][1] != ["temp", 1+len(calculations)] for row in posts)):
            raise ValueError("expected the checked result to be written")
        event, = post["logs"]
        indexed = 0
        for topic, x in event["args"]:
            if type(topic) is not bool:
                raise ValueError("invalid topic flag")
            indexed += topic
            immutable(x)
        if indexed > 3 or len(event["args"])-indexed > 4:
            raise ValueError("event does not fit topics or scratch window")
        pure._nat(event["tag"])
        return cls(p, pure._nat(post["selector"], 2**32), limit, comparison, why,
                   tuple(calculations), base, tuple(sends), event)

    def emit(self, arm, emit, *, call, pay, done, failure=None, send_sites=None, reject="reject", **options):
        sites = send_sites if send_sites is not None else [f"{self.shared.action}Pay{i}" for i in range(len(self.sends))]
        if len(set(sites)) != len(self.sends) or len(sites) != len(self.sends):
            raise ValueError("expected one fresh site per payment")
        if (self.reason is None) != (failure is None):
            raise ValueError("expected a matching rejection handler")
        fixed.validate_names(*sites, pay, failure or reject)
        key = fixed_updates.source_word(("arg", self.shared.index))

        def continuation(outputs):
            # Each noninitial calculation consumes only the immediately
            # preceding result. No checked operation is duplicated or dropped.
            expr = ""

            def leaf(x):
                k, n = x
                if k == "indexed":
                    return f"{key} {n} ADD SLOAD"
                if k == "temp":
                    return f"{outputs[n]} MLOAD" if n < 2 else expr
                return fixed_updates.source_word(x)

            low, high = map(leaf, self.limit)
            emit(self.comparison.jump(low, high, failure or reject))
            for op, a, b in self.calculations:
                left, right = leaf(a), leaf(b)
                if op in ("add", "mul"):
                    if b[0] == "temp" and b[1] >= 2:
                        left, right = right, left
                    expr = f"{left} {right} {op.upper()}!"
                else:
                    suffix = "" if op == "div" and b[0] == "lit" and b[1] else "!"
                    expr = f"{right} {left} {op.upper()}{suffix}"
            emit(checked.checked(expr, reject) + f" {key} {self.base} ADD SSTORE")
            for site, (label, amount) in zip(sites, self.sends):
                emit(call(label, site, leaf(amount)) if label else call(pay, site, key, leaf(amount)))
            topics, offset = [], 0
            for topic, x in self.log["args"]:
                if topic:
                    topics.append(leaf(x))
                else:
                    emit(f"{leaf(x)} {offset} STORE")
                    offset += 32
            emit(" ".join([*reversed(topics), fixed_updates.event_tail(self.log), done]))

        self.shared.emit(arm, emit, continuation, reject=reject, **options)
