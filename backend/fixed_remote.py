"""Untrusted emitter for Fixed endpoints making strict external word queries.

The target is a storage key. The DSL and Remote.readOK must justify that the
value read there is an address and that the request matches the callee ABI.
"""
from collections import Counter
from dataclasses import dataclass

from . import fixed_queries, fixed_updates


SOURCES = {"self": "ADDRESS", "sender": "CALLER",
           **{f"arg{i}": f"{4 + 32*i} LOAD" for i in range(7)}}


def steps(rows):
    """Project requests in execution order, retaining the enclosing input ABI."""
    for row in rows:
        yield row
        for step in row.get("following", []):
            yield {**{k: row[k] for k in ("name", "inputs", "types") if k in row}, **step}


def plans(rows):
    """Drop peer names from compiler input only. Replay uses the original headers."""
    def strip(step):
        return {k: v for k, v in step.items() if k != "method"}

    for row in rows:
        plan = strip(row)
        if "following" in plan:
            plan["following"] = [strip(step) for step in plan["following"]]
        yield plan


def argument_types(row):
    """Project the peer ABI in call order, including repeated inputs and context."""
    types = row.get("types", ["address"] * row.get("inputs", 0))
    return tuple(types[int(a[3:])] if a.startswith("arg") else
                 "uint256" if a.startswith("temp") else "address" for a in row["args"])


def fields(types):
    atoms = {"uint256": ".scalar .uint", "address": ".scalar .address"}
    return ", ".join(atoms[t] for t in types)


@dataclass(frozen=True)
class Step:
    target: int
    tag: int
    args: tuple[str, ...]
    before: tuple


def _request(row, name, inputs, depth):
    target, tag, args = row["target"], row["tag"], row["args"]
    if type(tag) is not int or not 0 <= tag < 2**32:
        raise ValueError(f"invalid external selector for {name}")
    if type(target) is not int or not 0 <= target < 2**256:
        raise ValueError(f"invalid target slot for {name}")
    allowed = SOURCES.keys() | {f"temp{i}" for i in range(depth)}
    if not isinstance(args, list) or any(not isinstance(a, str) or a not in allowed for a in args):
        raise ValueError(f"invalid argument sources for {name}")
    if any(int(a[3:]) >= inputs for a in args if a.startswith("arg")):
        raise ValueError(f"invalid argument index for {name}")


def _view(row, inputs, output):
    """Validate operands in execution order. Guards never introduce a binding."""
    if not {"before", "after", "result", "following"}.intersection(row):
        _request(row, row["name"], inputs, 0)
        return (), (), None, ()
    if output is not None or "result" not in row:
        raise ValueError("a computed remote view needs a result and no output slot")

    def source(x, depth):
        if not isinstance(x, list) or len(x) != 2 or not isinstance(x[0], str):
            raise ValueError("invalid remote view operand")
        return fixed_queries.operand(x, inputs, depth)

    def check(tests, depth):
        if not isinstance(tests, list):
            raise ValueError("expected a list of remote view tests")
        for test in tests:
            if not isinstance(test, list) or len(test) != 3:
                raise ValueError("invalid remote view test")
            op, a, b = test
            source(a, depth)
            source(b, depth)
            if op in fixed_updates.ARITHMETIC:
                # Arithmetic.eval requires 24 free words above retained values.
                if depth + 24 > 1024:
                    raise ValueError("remote view exceeds checked stack capacity")
                depth += 1
            elif op not in ("eq", "le", "lt"):
                raise ValueError("invalid operation in remote view")
        return depth

    depth = check(row.get("before", []), 0)
    _request(row, row["name"], inputs, depth)
    depth += 1
    following = []
    if not isinstance(row.get("following", []), list):
        raise ValueError("expected a list of following reads")
    for step in row.get("following", []):
        if not isinstance(step, dict) or set(step) != {"target", "tag", "args", "before"}:
            raise ValueError("invalid following read")
        depth = check(step["before"], depth)
        _request(step, row["name"], inputs, depth)
        following.append(Step(step["target"], step["tag"], tuple(step["args"]), tuple(step["before"])))
        depth += 1
    depth = check(row.get("after", []), depth)
    before, after = tuple(row.get("before", ())), tuple(row.get("after", ()))
    result = source(row["result"], depth)
    if not following and not before and not after and result == ("temp", 0):
        return (), (), None, ()
    return before, after, result, tuple(following)


@dataclass(frozen=True)
class Read:
    name: str
    target: int
    tag: int
    args: tuple[str, ...]
    output: int | None
    types: tuple[str, ...] = ()
    before: tuple = ()
    after: tuple = ()
    result: tuple[str, int] | None = None
    following: tuple[Step, ...] = ()

    @property
    def inputs(self):
        return len(self.types)

    @classmethod
    def parse(cls, row):
        optional = {"inputs", "types", "before", "after", "result", "following"}
        if not isinstance(row, dict) or set(row) - optional != {"name", "target", "tag", "args", "output"}:
            raise ValueError("invalid remote plan")
        name, target, tag, args, output = (row[k] for k in ("name", "target", "tag", "args", "output"))
        if not isinstance(name, str) or not name:
            raise ValueError("expected a remote endpoint name")
        if output is not None and (type(output) is not int or not 0 <= output < 2**256):
            raise ValueError(f"invalid output slot for {name}")
        inputs = row.get("inputs", 0)
        if type(inputs) is not int or not 0 <= inputs <= 7:
            raise ValueError(f"invalid input width for {name}")
        types = row.get("types", ["address"] * inputs)
        if (not isinstance(types, list) or len(types) != inputs or
                any(t not in ("address", "uint256") for t in types)):
            raise ValueError(f"invalid input types for {name}")
        return cls(name, target, tag, tuple(args), output, tuple(types), *_view(row, inputs, output))


STRICT_WORD = ("GAS STATICCALL ISZERO @reject JUMPI "
               "RETURNDATASIZE 32 XOR @reject JUMPI 0 MLOAD SWAP1 JUMP")


def direct_word(word="32"):
    return f"GAS STATICCALL RETURNDATASIZE {word} EQ AND ISZERO @reject JUMPI"


def _encode(step, args, compact):
    # Right-align the selector at offset 28. Only fresh memory can
    # unconditionally append each argument at MSIZE.
    yield f"{step.tag} 0 STORE"
    for k, src in enumerate(args, 1):
        if src is None:
            continue
        offset = "MSIZE" if compact else 32*k
        yield f"{src} {offset} STORE"


def _inputs(step, word, target):
    return f"{word} 0 {4 + 32*len(step.args)} 28 {target} SLOAD"


def _argument_writes(read, reuse):
    """Only word zero is overwritten by selectors and one-word replies.

    The other words survive short requests. Track immutable logical sources
    by ABI position, independently of stack lifetimes and callee identity.
    """
    resident = {}
    for step in (read, *read.following):
        writes = tuple(None if reuse and resident.get(i) == name else name
                       for i, name in enumerate(step.args))
        resident.update(enumerate(step.args))
        yield writes


def _layout(read, keys=(), *, reuse_args=True, continuation=False):
    """Schedule a computed view. Keep logical bindings separate from DUP offsets."""
    def logical(name):
        if name.startswith("arg"):
            return ("arg", int(name[3:]))
        if name.startswith("temp"):
            return ("temp", int(name[4:]))
        return None

    writes = list(_argument_writes(read, reuse_args))
    args = [logical(v) for row in writes for v in row if v is not None]
    before = [tuple(v) for _, a, b in read.before for v in (a, b) if v[0] != "slot"]
    blocks = [step.before for step in read.following] + [read.after]
    after = [tuple(v) for block in blocks for _, a, b in block for v in (a, b)]
    # Keep immutable inputs and results across calls. Never hoist a
    # storage read over a refusal or reuse a slot across requests.
    uses = Counter(before + args + after + [read.result])
    eligible = ("arg",) if read.following else ("slot", "arg")
    repeated = [v for v, n in uses.most_common() if v and v[0] in eligible and n > 1]
    # Leave room for temp0, all results and the other operand. Long
    # schedules can always use the original reloads without extra stack.
    room = max(0, 14 - len(read.following) - sum(map(fixed_updates.results, [read.before, *blocks])))
    keep = set(sorted(repeated, key=lambda v: v[0] != "slot")[:room])
    stack = []  # Bottom first. Each live word has a unique logical source.

    def operand(v):
        if v in stack:
            return ["temp", stack.index(v)]
        if v[0] == "temp":
            raise ValueError("missing remote view binding")
        return list(v)

    def cache(v):
        if v in keep and v not in stack:
            yield fixed_updates.source_word(v)
            stack.append(v)

    # Track facts by logical operand, before mapping any live word to a DUP.
    # Every new response has a distinct logical index, even if the
    # selector, arguments and target are all identical.
    binding = 0
    positive = set()
    strict = set()
    scaled = set()
    incrementable = set()

    def known(v):
        return v[1] > 0 if v[0] == "lit" else v in positive

    def tests(rows, post):
        nonlocal binding
        for op, left, right in rows:
            a, b = tuple(left), tuple(right)
            first, second = (a, b) if op == "mul" else (b, a)
            for v in (first, second):
                if post or v[0] != "slot":
                    yield from cache(v)
                    uses[v] -= 1

            def consume(index, _):
                # requirements also considers the reverse order for MUL/ADD.
                # Accept only the original push order required by replay.
                if stack[index] != first or uses[first]:
                    return False
                stack.pop()
                return True

            # Omit a check only on the continuation of a dominating guard.
            # Lean checks these plain EVM instructions against checked DSL
            # operations, independently of the scheduler's facts.
            difference = op == "sub" and (b, a) in strict
            successor = op == "add" and a in incrementable and b == ("lit", 1)
            if difference or successor or (op == "div" and known(b)):
                depth = len(stack)
                rhs = fixed_updates.source_word(operand(b), depth)
                lhs = fixed_updates.source_word(operand(a), depth + 1)
                yield f"{rhs} {lhs} {op.upper()}"
            elif op == "mul" and a[0] != "lit" and known(b):
                block = fixed_updates.scale_word(operand(a), operand(b), len(stack))
                yield f"{block} @reject JUMPI"
            else:
                yield from fixed_updates.requirements([(op, operand(a), operand(b))], "@reject JUMPI",
                                                      depth=len(stack), flip_mul=True,
                                                      consume=consume, scale=False)
            if op == "lt":
                if a == ("lit", 0) and (post or b[0] == "arg"):
                    positive.add(b)
                if post:
                    strict.add((a, b))
            if op in fixed_updates.ARITHMETIC:
                # A successful division by d*k, k >= 2, produces at most
                # MAX//2. This fact never removes the zero-divisor guard.
                if op == "mul" and b[0] == "lit" and b[1] >= 2:
                    scaled.add(("temp", binding))
                if op == "div" and b in scaled:
                    incrementable.add(("temp", binding))
                if (difference or (op == "mul" and known(a) and known(b)) or
                        (op == "add" and (known(a) or known(b)))):
                    positive.add(("temp", binding))
                stack.append(("temp", binding))
                binding += 1

    def arguments(index):
        for name in writes[index]:
            if name is None:
                yield None
                continue
            arg = logical(name)
            if arg is None:
                yield SOURCES[name]
            else:
                init = list(cache(arg))
                uses[arg] -= 1
                yield " ".join(init + [fixed_updates.source_word(operand(arg), len(stack))])

    def target(step, index):
        # Gate parameters lie below the scheduler stack and four
        # STATICCALL operands. Their positions never depend on the ABI.
        if index in keys:
            return f"DUP{len(keys) - keys.index(index) + len(stack) + 4}"
        return str(step.target)

    prefix = list(tests(read.before, False))
    request = list(arguments(0))
    first = target(read, 0)
    reply = []
    for index, step in enumerate((*read.following, None), 1):
        answer = ("temp", binding)
        binding += 1
        # The last answer can be returned directly from memory. Earlier
        # answers must survive overwriting the selector and return buffer.
        if uses[answer] > int(step is None and read.result == answer):
            reply.append("0 MLOAD")
            stack.append(answer)
        if step is None:
            break
        reply.extend(tests(step.before, True))
        reply.extend(_encode(step, arguments(index), False))
        reply.append(f"{_inputs(step, '32', target(step, index))} {direct_word()}")
        positive = {v for v in positive if v[0] != "slot"}
        strict = {(a, b) for a, b in strict if a[0] != "slot" and b[0] != "slot"}
    if continuation:
        # The common action prefix has already returned the live replies.
        # Preserve the computed stack map and facts, emit only the suffix.
        reply = []
    reply.extend(tests(read.after, True))
    if read.result != answer:
        if not stack or stack[-1] != read.result:
            reply.append(fixed_updates.source_word(operand(read.result), len(stack)))
        reply.append("0 STORE")
    return prefix, request, first, reply


def groups(reads):
    """Group view programs differing only in destination slots.

    The joined block never substitutes slots used by local computations.
    Each varying request position gets its own parameter, even if two
    targets happen to be equal in one of the arms.
    """
    def tests(rows):
        return tuple((op, tuple(a), tuple(b)) for op, a, b in rows)

    buckets = {}
    for r in reads:
        shape = r.name
        if r.following:
            requests = tuple((s.tag, s.args, tests(s.before)) for s in (r, *r.following))
            shape = (r.types, requests, tests(r.after), r.result)
        buckets.setdefault(shape, []).append(r)
    for rows in buckets.values():
        if len(rows) > 1:
            columns = zip(*[(r.target, *(s.target for s in r.following)) for r in rows], strict=True)
            keys = tuple(i for i, column in enumerate(columns) if len(set(column)) > 1)
            r = rows[0]
            # Worst case before the last SLOAD. Add four call operands,
            # one word per prior reply, and every potentially cached input.
            prior = sum(fixed_updates.results(s.before) for s in (r, *r.following))
            if len(keys) + r.inputs + len(r.following) + prior + 4 <= 16:
                yield rows, keys
                continue
        for r in rows:
            yield [r], ()


def join_savings(reads):
    # One extra DUP for each varying target, one shared JUMPDEST.
    # The last arm falls through. Other arms pay PUSH and JUMP.
    return {r.name: -(3 * len(keys) + 1 + (0 if r is rows[-1] else 11))
            for rows, keys in groups(reads) if len(rows) > 1 for r in rows}


def emit(reads, arm, emit, *, done, inline=False, compact=True, join=False, reuse_args=True,
         prefixes=()):
    """Inline individual strict reads or reuse the shared STATICCALL helper."""
    if not reads:
        return
    call = STRICT_WORD
    shared = sum(r.result is None for r in reads) > 1 and not inline
    if shared:
        emit("read: DEST " + call)
        call = "@read JUMP"
    schedule = groups(reads) if join else (([r], ()) for r in reads)
    for i, (rows, keys) in enumerate(schedule):
        common = next((p for p in prefixes if p.query == i), None)
        for variant in rows:
            arm(variant.name)
            steps = (variant, *variant.following)
            if common:
                if "address" in variant.types:
                    emit(fixed_updates.address_checks(variant.types, "@reject JUMPI"))
                emit(f"@{common.view}")
            for j in common.order if common else keys:
                emit(str(steps[j].target))
            if common:
                emit(f"@{common.target} JUMP")
            elif variant is not rows[-1]:
                emit(f"@queries{i} JUMP")
        if common:
            emit(f"{common.view}: DEST")
            if common.formula:
                emit(common.formula.view(common.count))
            else:
                for part in _layout(rows[0], keys, continuation=True)[-1]:
                    emit(part)
            emit("32 0 RETURN")
            continue
        if len(rows) > 1:
            emit(f"queries{i}: DEST")
        r = rows[0]
        if "address" in r.types:
            # Locked actions acquire first. Any refusal rolls the lock back.
            emit(fixed_updates.address_checks(r.types, "@reject JUMPI"))
        if r.result is not None:
            prefix, args, target, reply = _layout(r, keys, reuse_args=reuse_args)
            for part in prefix:
                emit(part)
        else:
            args = [SOURCES[src] for src in r.args]
            target = r.target
        for part in _encode(r, args, compact):
            emit(part)
        # No argument words means the selector is the only allocated word.
        # Replay must prove MSIZE both here and on return from the child.
        direct = not shared or r.result is not None
        word = "MSIZE" if direct and not r.args else "32"
        inputs = _inputs(r, word, target)
        if direct:
            # STATICCALL writes exactly the requested word on this success path.
            # A view can return it in place, and an action needs no return label.
            emit(f"{inputs} {direct_word(word)}")
            if r.result is not None:
                for part in reply:
                    emit(part)
            if r.output is None:
                width = "32" if r.following else word
                emit(f"{width} 0 RETURN")
            else:
                emit(f"0 MLOAD {r.output} SSTORE {done}")
            continue
        ret = "reply" if r.output is None else f"save{i}"
        emit(f"@{ret} {inputs} {call}")
        if r.output is not None:
            emit(f"{ret}: DEST {r.output} SSTORE {done}")
