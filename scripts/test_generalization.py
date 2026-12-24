"""Generate fresh scalar DSL contracts and replay the public auto pipeline.

    python3 scripts/test_generalization.py
    python3 scripts/test_generalization.py --extended --seed 6754 --jobs 3 --out .work/fresh
    python3 scripts/test_generalization.py --family inference --rounds 3 --seed random
    python3 scripts/test_generalization.py --family matching --trust z3 --cross-check
    python3 scripts/test_generalization.py --family expression --seed 2477361 --trust z3

Default smoke covers 3 programs. Extended covers 12, plus matching
when a trusted SMT solver is explicitly selected. Each integer seed
reproduces the same source. Keep --out for sources, packages, changed
candidates, timings and complete diagnostics. Discover includes parsing
and parser imports. Bind compares the discovered bytes with the source.
Setup and reject_setup include Lake imports within the relevant audit
and can overlap the reported replay or rejection time.
Replay includes the independent ABI and deployment statement, generated
proof, final binding and leanchecker.
Use --family matching separately to exercise nonlinear reasoning. A
failure to prove its product invariant counts as an ordinary test failure.
Reject measures a second audit against changed bytes and a fresh proof.
Seed 2477361 exercises a large multiplier beneath a floor, with commuted
operands. Rejection must survive a coefficient change without a tactic crash.
Use --cross-check to rerun every SMT query from the delivered theorem
with the other solver. Both Python bindings must be installed.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack, contextmanager, nullcontext
from dataclasses import dataclass
from functools import wraps
import hashlib
from importlib.util import find_spec
import json
from multiprocessing import Lock
from pathlib import Path
from random import Random
from secrets import randbits
import string
import sys
from tempfile import TemporaryDirectory
from time import perf_counter
from unittest.mock import patch

import auto
import auto_trust
import hence_alpha as hence
import solver_query
import verify_auto as checker


PEER = {"z3": "cvc5", "cvc5": "z3"}


@dataclass(frozen=True)
class Case:
    family: str
    source: str
    change: int


def generate(seed, extended, *, nonlinear=False):
    rng = Random(seed)
    letters = string.ascii_lowercase
    used = set()

    def name(prefix):
        while True:
            candidate = prefix + "".join(rng.choices(letters, k=rng.randint(3, 7)))
            if candidate not in used:
                used.add(candidate)
                return candidate

    def block(label, header, methods):
        methods = list(methods)
        rng.shuffle(methods)
        body = "\n\n".join(methods)
        return f"contract {label} {{\n{header}\n\n{body}\n}}\n"

    # The weighted value fits by the explicit guard. Rounding is intentional.
    # The next source differs by exactly one coefficient in the same method.
    c, state, arg = name("C"), name("v"), name("n")
    write, read, tmp, err = name("set"), name("get"), name("q"), name("Range")
    limit, scale, bias, divisor = (rng.randrange(1200, 62000), rng.randrange(41, 163),
                                   rng.randrange(1, 20), rng.randrange(2, 19))
    numerator = rng.choice([f"{arg} * {scale} + {bias}", f"{bias} + {scale} * {arg}"])
    base = block(c, f"""  state {state}: Nat
  error {err}(Nat, Nat)""", [
        f"""  external {write}({arg}: Nat) {{
    require {arg} <= {limit} else {err}({arg}, {limit})
    let {tmp} = ({numerator}) / {divisor}
    {state} = {tmp}
    return {tmp}
  }}""", f"  external view {read}() = {state}"])
    yield Case("weighted", base, scale)
    yield Case("small-edit", base.replace(numerator, numerator.replace(str(scale), str(scale + 1))), scale + 1)

    # Both post-state equations must hold regardless of clause or slot order.
    a, b, n = name("a"), name("b"), name("n")
    cap = rng.randrange(1301, 60000)
    names = [a, b]
    rng.shuffle(names)
    changes = [f"{a} -= {n}", f"{b} += {n}"]
    rng.shuffle(changes)
    move, show = name("send"), name("left")
    transfer = block(name("C"), f"""  state {', '.join(names)}: Nat
  constructor() {{ {a} = {cap} }}
  invariant {a} + {b} == {cap}""", [
        f"""  external {move}({n}: Nat) {{
    {changes[0]}
    {changes[1]}
  }}""", f"  external view {show}() = {cap} - {b}"])
    yield Case("conservation", transfer, cap)
    if not extended:
        return

    yield Case("reordered", transfer.replace(f"{changes[0]}\n    {changes[1]}",
                                             f"{changes[1]}\n    {changes[0]}"), cap)
    # Derive one credit from a three-way invariant and two guarded debits.
    fee, z, n = name("f"), name("z"), name("n")
    fields = [a, b, z]
    rng.shuffle(fields)
    items = [f"{a} -= {n} + {fee}", f"{b} += {n}", f"{z} = ?"]
    rng.shuffle(items)
    lines = "\n    ".join(items)
    yield Case("inference", block(name("C"), f"""  state {', '.join(fields)}: Nat
  constructor() {{ {a} = {cap} }}
  invariant {a} + {b} + {z} == {cap}""", [
        f"""  external {name("alloc")}({n}: Nat, {fee}: Nat) {{
    require {n} <= {a}
    require {fee} <= {a} - {n}
    {lines}
  }}""", f"  external view {name('room')}() = {cap} - {a}"]), cap)

    event, fail = name("Changed"), name("High")
    yield Case("event", block(name("C"), f"""  state {state}: Nat
  invariant {state} <= {cap}
  event {event}(indexed address, Nat)
  error {fail}(Nat, address)""", [
        f"""  external {name('put')}({n}: Nat) {{
    require {n} <= {cap} - {state} else {fail}({n}, msg.sender)
    {state} += {n}
    emit {event}(msg.sender, {state} + {n})
  }}""", f"  external view {name('room')}() = {cap} - {state}"]), cap)

    owner, make, next_owner = name("u"), name("init"), name("next")
    fail = name("Denied")
    yield Case("authority", block(name("C"), f"""  state {owner}: address
  error {fail}(address, Nat)
  constructor({make}: address) {{ {owner} = {make} }}""", [
        f"""  external {name('change')}({next_owner}: address) {{
    require msg.sender == {owner} else {fail}(msg.sender, {cap})
    require {next_owner} != zero
    {owner} = {next_owner}
  }}""", f"  external view {name('who')}() = {owner}"]), cap)

    # The debit checks must use the starting state, including a repeated slot.
    q = name("q")
    changes = [f"{state} -= {n}", f"{state} += {q}", f"{state} -= {q}"]
    rng.shuffle(changes)
    lines = "\n    ".join(changes)
    yield Case("net", block(name("C"), f"""  state {state}: Nat
  constructor() {{ {state} = {cap} }}""", [
        f"""  external {name('pay')}({n}: Nat, {q}: Nat) {{
    {lines}
  }}""", f"  external view {name('part')}() = {state} / {scale}"]), scale)

    # Compose new bounded terms, varying the number and order of operations.
    # Small positive literal divisors permit all guarded inputs.
    x, y, store = name("x"), name("y"), name("q")
    term = rng.choice([f"({x} + {y}) * {cap}", f"{cap} * {x} + {y}", f"{x} + {y} * {cap}"])
    for _ in range(rng.randint(1, 3)):
        op = rng.choice(["+", "*", "/"])
        term = f"({term}) {op} {rng.randrange(2, 29)}"
    yield Case("expression", block(name("C"), f"  state {store}: Nat", [
        f"""  external {name('calc')}({x}: Nat, {y}: Nat) {{
    require {x} <= {limit}
    require {y} <= {limit}
    let {tmp} = {term}
    {store} = {tmp}
    return {tmp}
  }}""", f"  external view {name('value')}() = {store}",
        f"  external view {name('whole')}() = {store} / {scale}"]), cap)

    # Both comparisons reference the inputs, including nested clauses and
    # a complementary path that assigns the same field.
    flag, fail = name("b"), name("TooLarge")
    choices = [f"""if {flag} == true {{
      if {x} != 0 {{
        require {x} <= {cap} else {fail}({x}, {cap})
        {store} = {x}
      }}
    }}""", f"if {flag} != true {{ {store} = 0 }}"]
    rng.shuffle(choices)
    yield Case("conditional", block(name("C"), f"""  state {store}: Nat
  error {fail}(Nat, Nat)""", [
        f"""  external {name('choose')}({x}: Nat, {flag}: bool) {{
    {choices[0]}
    {choices[1]}
  }}""", f"  external view {name('value')}() = {store}"]), cap)

    # Four to six freshly named methods exercise the default bucket search.
    # Present slot declarations in one order and shuffle the public API.
    fields = [name("slot") for _ in range(rng.randint(2, 3))]
    methods = []
    for k, key in enumerate(fields):
        arg = name("n")
        methods.extend([f"""  external {name("record")}({arg}: Nat) {{
    require {arg} <= {cap + k}
    {key} = {arg}
  }}""", f"  external view {name('read')}() = {key}"])
    yield Case("indexed", block(name("C"), f"  state {', '.join(fields)}: Nat", methods), cap)

    # Independent bounds imply a word-sized product. The tighter bound
    # under a joint budget requires reasoning about dependent factors.
    score, assign = name("score"), name("allocate")
    budget = 2 * rng.randint(23, 127)
    ceiling = 2 * budget
    x, y = name("left"), name("right")

    def product(bound, extra):
        return block(name("C"), f"""  state {score}: Nat
  invariant {score} <= {bound}""", [
            f"""  external {assign}({x}: Nat, {y}: Nat) {{
    require {x} <= {ceiling}
    require {y} <= {ceiling}{extra}
    {score} = {x} * {y}
  }}"""])

    yield Case("product", product(ceiling ** 2, ""), ceiling)
    if nonlinear:
        # Flipping the even budget's low bit increases it by one.
        # The pair (budget/2, budget/2 + 1) then exceeds the score limit.
        guard = f"\n    require {x} + {y} <= {budget}"
        yield Case("matching", product((budget // 2) ** 2, guard), budget)


@contextmanager
def stage(record, name):
    start = perf_counter()
    record["stage"] = name
    try:
        yield
    finally:
        record["seconds"][name] = round(perf_counter() - start, 4)


# Parallel workers share Lake artifacts. Serialize dependency builds while
# each proof and its replay run independently in fresh directories.
frontend = nullcontext()


def init_worker(lock):
    global frontend
    frontend = lock


@contextmanager
def time_dependencies(record):
    """Each audit can request imports after generating its local proof."""
    run = checker.run

    def observe(root, command, *args):
        if command != "build" or record["stage"] == "bind":
            return run(root, command, *args)
        phase = "reject_setup" if "mutate" in record["seconds"] else "setup"
        parent = record["stage"]
        previous = record["seconds"].get(phase, 0)
        with frontend, stage(record, phase):
            result = run(root, command, *args)
        record["seconds"][phase] = round(previous + record["seconds"][phase], 4)
        # Only a successful setup returns to its caller. Preserve setup as
        # the failure stage when Lake itself rejected the request.
        record["stage"] = parent
        return result

    with patch.object(checker, "run", observe):
        yield


def build(source, package, record):
    """Time the real frontend, compiler, lifter and kernel, without replacing their work."""
    parsed = None
    bind = auto.frontend

    def timed(fn, name):
        @wraps(fn)
        def call(*args, **kwargs):
            nonlocal parsed
            barrier = frontend if name in ("discover", "bind") else nullcontext()
            with barrier, stage(record, name):
                try:
                    result = fn(*args, **kwargs)
                except (Exception, SystemExit):
                    # auto.build cleans its scratch directory on failure.
                    if name == "replay":
                        (source.parent / "failed.lean").write_bytes(args[4])
                    raise
            if name == "bind":
                parsed = result
            if name == "discover":
                try:
                    bind(source.read_bytes() + b" ", result["candidate"])
                except ValueError as exc:
                    if "source changed" not in str(exc):
                        raise
                else:
                    raise AssertionError("reused the AST after an edit")
            return result
        return call

    args = argparse.Namespace(command="build", engine="auto", package=package, smt=None,
                              layout=None, layout_from=None, router=None, workload=None, auto_pack=False, pack=False,
                              at=None, peer=None, trust=record["trust"])
    with ExitStack() as stack:
        # The build must reuse discovery exactly once. Independent verification
        # still parses fresh source via verify_auto.parse.
        fresh = stack.enter_context(patch.object(checker, "parse", wraps=checker.parse))
        for owner, attr, name in [(hence, "discover", "discover"), (auto, "frontend", "bind"),
                                  (auto, "prepare", "compile"), (checker, "_evidence", "lift"),
                                  (checker, "certify", "replay")]:
            stack.enter_context(patch.object(owner, attr, timed(getattr(owner, attr), name)))
        hence.perform(args, source)
        fresh.assert_not_called()
    if parsed is None or "replay" not in record["seconds"]:
        raise AssertionError("the auto build did not replay the generated proof")
    return parsed


def audit_trust(package, record, cross_check):
    policy = record["trust"]
    with stage(record, "trust_report"):
        encoded = (package / "trust.json").read_bytes()
        manifest = json.loads((package / "manifest.json").read_text())
        if manifest["trust.json"] != hashlib.sha256(encoded).hexdigest():
            raise AssertionError("trust report differs from the delivered manifest")
        report = json.loads(encoded)
        if report["policy"] != policy or report["theorem"] != "Hence.Request.delivered":
            raise AssertionError("wrong policy or theorem in the trust report")
        used = report["additional"]
        counts = Counter(row["provider"] for row in used)
        if set(counts) - {"native_decide", policy}:
            raise AssertionError("unexpected trust provider")
        record["assumptions"] = dict(counts)
        if policy not in PEER:
            return
        facts = [row for row in used if row["provider"] == policy]
        record["solver_facts"] = len(facts)
        if record["family"] == "matching" and not facts:
            raise AssertionError("matching did not exercise the requested SMT solver")

    if cross_check:
        peer = PEER[policy]
        record["cross_check"] = {"solver": peer, "checked": 0}
        with stage(record, "cross_check"):
            for fact in facts:
                query = fact["query"]
                digest = hashlib.sha256(query.encode()).hexdigest()
                if fact["sha256"] != digest or fact["result"] != "unsat":
                    raise AssertionError("invalid solver receipt")
                result = solver_query.solve(peer, query)
                if result != "unsat":
                    raise AssertionError(f"{peer} returned {result} on {digest}")
                record["cross_check"]["checked"] += 1


def corrupt(runtime, offset, value):
    """Flip one operand bit in a PUSH within a method, preserving instruction boundaries."""
    code = bytearray(runtime)
    pc = offset
    while pc < len(code):
        width = code[pc] - 0x5f if 0x60 <= code[pc] <= 0x7f else 0
        end = pc + 1 + width
        target = end < len(code) and code[end] in (0x56, 0x57)
        if width and not target and int.from_bytes(code[pc + 1:end], "big") == value:
            code[pc + width] ^= 1
            return bytes(code), pc + width
        pc = end
    raise AssertionError(f"no PUSH of {value} in methods")


def negative(case, parsed, good, bad, record):
    # Generate a fresh candidate proof on coherent creation/runtime bytes.
    # A stale digest or proof mismatch cannot count as a pass.
    raw = case.source.encode()
    with stage(record, "mutate"):
        bad.mkdir()
        for f in ("source.hence", "abi.json", "plan.json"):
            (bad / f).write_bytes((good / f).read_bytes())
        image = checker.checked_image(good, parsed)
        rt, pc = corrupt(image.runtime, min(image.starts), case.change)
        init = checker.literal(good, "creation.hex", 49152)
        if not init.endswith(image.runtime):
            raise AssertionError("expected the deployed image at the end of creation")
        init = init[:-len(rt)] + rt
        (bad / "creation.hex").write_text(f"0x{init.hex()}\n")
        (bad / "runtime.hex").write_text(f"0x{rt.hex()}\n")
        record.update(changed_byte=pc, operand=case.change, runtime_bytes=len(rt),
                      creation_bytes=len(init), router=image.mode)
    # Intercept the actual regeneration to distinguish it from Lean's refusal.
    generate_proof = checker._evidence
    replay = checker.certify

    def relift(*args, **kwargs):
        with stage(record, "relift"):
            result = generate_proof(*args, **kwargs)
            if (bad / "AutoProof.lean").read_bytes() == (good / "AutoProof.lean").read_bytes():
                raise AssertionError("re-lifting a changed operand produced an identical certificate")
            return result

    def reject(*args, **kwargs):
        with stage(record, "reject"):
            return replay(*args, **kwargs)

    with patch.object(checker, "_evidence", relift), patch.object(checker, "certify", reject):
        try:
            checker.audit(bad, raw, parsed, create=True, trust=record["trust"])
        except SystemExit as exc:
            reason = str(exc)
            (bad.parent / "refusal.log").write_text(reason)
            # Lean can report unsolved sibling goals alongside either an SMT
            # counterexample or a resource failure. Prefer the specific reason,
            # and never credit a depth limit as a successful negative test.
            markers = ("did not establish unsat (exit 0): sat", "omega could not prove",
                       "tactic 'decide' failed", "unsolved goals")
            if (record["stage"] != "reject" or "Certificate.lean:" not in reason
                    or not any(x in reason for x in markers)
                    or any(x in reason.lower() for x in ("timeout", "heartbeat", "out of memory",
                                                         "maximum recursion depth", "stack overflow",
                                                         "did not establish unsat (exit 0): unknown"))):
                raise AssertionError(f"unexpected failure while checking changed code\n{reason}") from exc
            record["refusal"] = next(x for x in markers if x in reason)
            return
        raise AssertionError("verifier accepted the modified runtime")


def trial(case, seed, folder, trust=None, cross_check=False):
    print(f"Seed {seed}   {case.family}", flush=True)
    folder.mkdir()
    source = folder / "source.hence"
    source.write_text(case.source)
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    record = dict(seed=seed, family=case.family, trust=trust, source_sha256=digest,
                  seconds={}, stage="build", passed=False)
    start = perf_counter()
    try:
        with time_dependencies(record):
            parsed = build(source, folder / "package", record)
            if trust:
                audit_trust(folder / "package", record, cross_check)
            negative(case, parsed, folder / "package", folder / "changed", record)
        record.update(passed=True, stage="done")
    except (Exception, SystemExit) as exc:
        reason = str(exc)
        (folder / "error.log").write_text(reason)
        record["error"] = reason[:350]
        print(f"Failed at {record['stage']}\n{reason[:600]}", file=sys.stderr, flush=True)
    record["elapsed"] = round(perf_counter() - start, 4)
    print(json.dumps(record, sort_keys=True), flush=True)
    return record


def suite(root, args):
    started = perf_counter()
    nonlinear = bool(args.family) or args.trust in PEER
    jobs = [(item, seed, root / f"{seed}-{item.family}", args.trust, args.cross_check)
            for seed in range(args.seed, args.seed + args.rounds)
            for item in generate(seed, args.extended or args.family, nonlinear=nonlinear)
            if not args.family or item.family in args.family]
    records = []
    with ExitStack() as stack:
        execute = map
        if args.jobs > 1:
            pool = stack.enter_context(ProcessPoolExecutor(
                max_workers=min(args.jobs, len(jobs)), initializer=init_worker, initargs=(Lock(),)))
            execute = pool.map
        for record in execute(trial, *zip(*jobs)):
            records.append(record)
            (root / "results.json").write_text(json.dumps(records, indent=2) + "\n")
    n = len(records)
    passed = sum(r["passed"] for r in records)
    stages = sorted({k for r in records for k in r["seconds"]})
    totals = {k: round(sum(r["seconds"].get(k, 0) for r in records), 3) for k in stages}
    replayed = sum("mutate" in r["seconds"] for r in records)
    print(f"{replayed}/{n} verified builds, {passed}/{replayed} changed images refused, "
          f"{passed} passed, {n - passed} failed")
    print(f"Wall time {perf_counter() - started:.2f}s, cumulative seconds by stage", json.dumps(totals))
    if args.trust:
        used = Counter()
        for record in records:
            used.update(record.get("assumptions", {}))
        print("Additional assumptions across accepted builds", json.dumps(used, sort_keys=True))
    if args.trust in PEER:
        unused = [f"{r['seed']}-{r['family']}" for r in records if r.get("solver_facts") == 0]
        print("Builds using no solver facts", json.dumps(unused))
        if args.cross_check:
            count = sum(r.get("cross_check", {}).get("checked", 0) for r in records)
            total = sum(r.get("solver_facts", 0) for r in records)
            print(f"{PEER[args.trust]} confirmed {count}/{total} SMT queries")
    return int(passed != n)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=lambda x: randbits(32) if x == "random" else int(x),
                        default=6754, help="an integer (default 6754) or random")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--extended", action="store_true")
    group.add_argument("--family", action="append", choices=[c.family for c in generate(0, True, nonlinear=True)],
                       help="only the selected family, repeatable")
    parser.add_argument("--trust", choices=auto_trust.POLICIES,
                        help="permit native evaluation and optionally a trusted SMT solver")
    parser.add_argument("--cross-check", action="store_true",
                        help="rerun each solver query with the other solver")
    parser.add_argument("--jobs", type=int, default=1, help="independent worker processes")
    parser.add_argument("--rounds", type=int, default=1, help="consecutive deterministic seeds")
    parser.add_argument("--out", type=Path, help="retain results in a new directory")
    args = parser.parse_args()
    if args.cross_check and args.trust not in PEER:
        parser.error("--cross-check requires --trust z3 or --trust cvc5")
    for solver in PEER if args.cross_check else (args.trust,):
        if solver in PEER and find_spec(solver) is None:
            parser.error(f"{solver} is not installed for {sys.executable}")
    if args.rounds < 1 or args.jobs < 1:
        parser.error("expected positive rounds and jobs")
    if args.out:
        args.out.mkdir(parents=True)
        return suite(args.out.absolute(), args)
    checker.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=checker.WORK) as tmp:
        return suite(Path(tmp), args)


if __name__ == "__main__":
    raise SystemExit(main())
