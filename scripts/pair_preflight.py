r"""Check observed Fixed pair-table domains before a project replay.

Example invocation for two implementations of the same storage owner:

    python3 scripts/pair_preflight.py examples/fixed/PoolReplay.json \
        --proxy pool=examples/fixed/v2/SharePool.lean --proof .work/Keys.lean

Run from a trusted checkout with trusted project/DSL inputs. The JSONL journals
are data. This checks the key premises of the recorded frames, not the integrity
of the trace, migration, explicit proof scopes, bytecode or future calls.
Each replay starts from fresh deployments. For a proxy, supply its effective
calls (original sender and proxy destination) and the replacement DSL. Input
journals use the Fixed project format, one level of child frames. Keep the
entire lifetime of each storage instance, including upgrades, in one journal.
Proof generation uses native_decide. An identified conflict exits with code 1.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from typing import NamedTuple

import fixed_project
import fixed_pair_certificate
import fixed_pair_scope
import fixed_project_replay
import fixed_project_history
import fixed_views as views


def attempts(workload):
    """Match ServiceRoots.Checks.footprint. Never filter on the exit or keep bit."""
    by_address = {address: role for role, address in workload.addresses.items()}
    groups = {role: [] for role in workload.roles}
    for tx in workload.trace:
        if tx["type"] == "CREATE":
            continue
        for child, frame in enumerate([tx, *tx["children"]]):
            role = by_address[frame["to"].lower()]
            keep = frame.get("keep", True)
            ok = frame.get("ok", frame.get("error") is None)
            if (("ok" not in frame and "error" not in frame) or
                    type(keep) is not bool or type(ok) is not bool or
                    ("error" in frame and ok != (frame["error"] is None))):
                raise ValueError(f'invalid status at transaction {tx["index"]}, child {child}')
            if not child:
                committed = keep and ok
            status = "failed" if not ok else "kept" if committed and keep else "discarded"
            request, = fixed_pair_scope._requests([
                {"from": frame["from"], "data": frame["input"], "value": frame["value"]}])
            groups[role].append((request, dict(tx=tx["index"], child=child, status=status)))
    return groups


# Keep the hash, tag, ABI rejection conditions and the checks in Lean. Python
# formats the witnesses and verifies that they explain every failed check.
HEADER = """
namespace FormalEVM.PairPreflight
open IR.Auto.Batch
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
"""

DRIVER = """
def showDomain (keys : List PairScope.Key) (slots : List Nat)
    (paths : List (List (List PairScope.Key))) (compatible : List Bool) : Lean.Json :=
  let slot := fun k : PairScope.Key => LP.limit k.1 k.2
  Lean.Json.mkObj [
    ("separate", Lean.toJson (PairScope.check slot keys)),
    ("reserved", Lean.toJson (slots.map fun s => (s, PairProxy.protects keys s))),
    ("clearABI", Lean.toJson compatible),
    ("selector", Lean.toJson Proof.Account.Proxy.selector),
    ("keys", Lean.toJson (keys.eraseDups.map fun k => [k.1,k.2,slot k])),
    ("paths", Lean.toJson paths)]
"""


class Image(NamedTuple):
    imports: str
    body: str
    methods: str
    selection: str


def image(path, program, index):
    """Use the same unpermuted method indices as the bytecode certificate."""
    views.validate("explain", path, None, "native")
    _, getters, updates, methods, *_ = views.propose(views._prelude(path.stem, program), path.stem)
    if not views.pair_layout(program):
        return None
    reads, writes = fixed_pair_certificate.indices(methods, getters, updates)
    imports, body = views.certificate_parts(program)
    namespace = f"PairSource{index}"
    ns = path.stem
    methods = f"_root_.{namespace}.{ns}.methods"
    # Compare the compiler proposal with direct Lean extraction on the whole API.
    source = f"""
namespace {namespace}
{body}
open FormalEVM IR.Auto.Batch
set_option maxHeartbeats 16000000
def book := pair_book {ns}.State
def limits := pair_field {ns}.State
def reads := infer_pair_reads {ns}.methods using limits
def writes := infer_pair_moves {ns}.methods using book with_pairs limits with_events {ns}.events
#guard reads == {reads}
#guard writes == {writes}
end {namespace}
"""
    return Image(imports, source, methods, f"{methods} {namespace}.reads {namespace}.writes")


def domain(i, requests, models, reserved):
    """One union over all calls for both versions, scoped to one deployment."""
    name = f"calls{i}"
    ds = [model.selection for model in models]
    if len(models) == 2:
        keys = f"PairScope.shared {ds[0]} {ds[1]} {name}"
        premise = f"PairScope.Both {ds[0]} {ds[1]} {name}"
        rule = "PairScope.both"
        reserved = ["Proof.Account.Proxy.tag", *reserved]
    else:
        keys = f"PairScope.collect {ds[0]} ({name}.map PairScope.probe)"
        premise = f"PairScope.Covered {ds[0]} {name}"
        rule = "PairScope.requests"
    paths = ", ".join(f"{name}.map fun q => PairScope.keys {d} (PairScope.probe q).frame" for d in ds)
    abi = ", ".join(f"PairProxy.clearABI {m.methods}" for m in models) if len(models) == 2 else ""
    calls = ",\n  ".join(f"⟨{sender}, {value}, {fixed_project_replay._bytes('0x'+data.hex())}⟩"
                         for sender, value, data in requests)
    declarations = f"""
def {name} : List PairScope.Request := [
  {calls}]
def keys{i} := {keys}
def reserved{i} : List Nat := [{', '.join(map(str, reserved))}]
"""
    probe = f"""
#eval IO.println ("PAIR " ++ (showDomain keys{i} reserved{i} [{paths}] [{abi}]).compress)
"""
    proof = f"""
theorem separate{i} : LP.Separate (PairScope.scope keys{i}) := PairScope.separate (by native_decide)
theorem covered{i} : {premise} := {rule} (by native_decide)
"""
    for j, slot in enumerate(reserved):
        proof += f"""theorem protects{i}_{j} : PairProxy.Reserved (PairScope.scope keys{i}) {slot} :=
  PairProxy.protects.sound (by native_decide)
"""
    if abi:
        proof += f"theorem clear{i} : [{abi}].all id = true := by native_decide\n"
    return declarations, probe, proof


def explain(lean, frames, versions):
    slots = {(x, y): slot for x, y, slot in lean["keys"]}
    uses = {key: [] for key in slots}
    problems = []
    if len(lean["paths"]) != len(versions):
        raise RuntimeError("incomplete Lean result")
    for i, paths in enumerate(lean["paths"]):
        for keys, (_, location) in zip(paths, frames, strict=True):
            for key in keys:
                uses[tuple(key)].append(dict(location, version=i))
    if not all(uses.values()):
        raise RuntimeError("Lean keys and attributed frames disagree")
    cells, first = [], {}
    for (x, y), slot in slots.items():
        cell = dict(owner=f"0x{x:040x}", spender=f"0x{y:040x}", slot=f"0x{slot:064x}",
                    attempts=uses[(x, y)])
        cells.append(cell)
        if slot in first:
            problems.append(dict(kind="collision", slot=cell["slot"], left=first[slot], right=cell))
        else:
            first[slot] = cell
    if bool(problems) == lean["separate"]:
        raise RuntimeError("could not reconcile pair witnesses with PairScope.check")
    for slot, protected in lean["reserved"]:
        if (slot in first) == bool(protected):
            raise RuntimeError("could not reconcile reserved slot with PairProxy.protects")
        if not protected:
            problems.append(dict(kind="reserved", cell=first[slot]))
    for i, clear in enumerate(lean["clearABI"]):
        if not clear:
            problems.append(dict(kind="proxy-selector", version=i, selector=f'0x{lean["selector"]:08x}'))
    return dict(separate=lean["separate"], reserved=[f"0x{s:064x}" for s, _ in lean["reserved"]],
                clearABI=lean["clearABI"], cells=cells, failures=problems)


def check(plan, *, proxies=None, reserve=(), proof=None):
    """Return a JSON-ready report for complete Fixed project receipt histories."""
    if proof is not None and proof.exists():
        raise FileExistsError(f"proof output already exists: {proof}")
    history = plan.history
    if not isinstance(history, fixed_project_history.Workload):
        raise ValueError("a project with recorded JSONL receipts and child frames is required")
    proxies = proxies or {}
    reserve = list(reserve)
    roles = history.roles
    if not (proxies.keys() | {r for r, _ in reserve}) <= roles.keys():
        raise ValueError("unknown project role")
    if any(type(n) is not int or not 0 <= n < 2**256 for _, n in reserve):
        raise ValueError("reserved slot must be a uint256")
    programs = {path: path.read_text() for path in [*plan.paths, *proxies.values()]}
    views.build_modules("IR.Auto.Batch.PairProxy", "IR.Auto.Batch.PairUpgradeScope", *views.MIXED,
                        *(m for p in programs.values() for m in views.address_modules(p)),
                        *(m for p in programs.values() for m in views.shared_modules(p)))
    images = {p: image(p, src, i) for i, (p, src) in enumerate(programs.items())}
    imports = [f"import FormalEVM.IR.Auto.Batch.{m}\n"
               for m in ("PairProxy", "PairUpgradeScope", "PairLayout", "PairMoves")]
    bodies = []
    for model in images.values():
        if model:
            imports.extend(model.imports.splitlines(keepends=True))
            bodies.append(model.body)
    bodies.append(HEADER)
    reports, jobs, queries, proofs = [], [], [], []
    for w in [r.workload for r in history.replays] or [history]:
        groups = attempts(w)
        results = {}
        reports.append(dict(sha256=w.digest, transactions=w.rows, roles=results))
        for role, frames in groups.items():
            sources = [plan.paths[w.roles[role]]]
            if role in proxies:
                sources.append(proxies[role])
            slots = [s for r, s in reserve if r == role]
            models = [images[p] for p in sources]
            if None in models:
                if slots or len(models) > 1 or w.roles[role] != 0:
                    raise ValueError(f"{role} requires a Fixed pair table")
                continue
            row = dict(address=w.addresses[role], domain=len(jobs), frames=len(frames),
                       versions=[dict(source=p.name, sha256=sha256(programs[p].encode()).hexdigest())
                                 for p in sources])
            results[role] = row
            declarations, probe, claims = domain(len(jobs), [q for q, _ in frames], models, slots)
            bodies.append(f"\n-- {w.digest} / {w.addresses[role]}\n" + declarations)
            queries.append(probe)
            proofs.append(claims)
            jobs.append((row, frames))
    start = "".join([*dict.fromkeys(imports), *bodies])
    end = "end FormalEVM.PairPreflight\n"
    source = start + DRIVER + "".join(queries) + end
    out = views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    results = [json.loads(line[5:]) for line in out.splitlines() if line.startswith("PAIR ")]
    for (row, frames), lean in zip(jobs, results, strict=True):
        row.update(explain(lean, frames, row["versions"]))
    ok = all(not row["failures"] for row, _ in jobs)
    report = dict(ok=ok, histories=reports)
    if ok and proof:
        evidence = start + "".join(proofs) + end
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=evidence)
        with proof.open("x") as out:
            out.write(evidence)
        report["proofSha256"] = sha256(evidence.encode()).hexdigest()
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("project", type=Path)
    parser.add_argument("--proof", type=Path, help="verify and save Lean domain theorems to a new file")
    parser.add_argument("--proxy", action="append", default=[], metavar="ROLE=NEXT.lean",
                        help="check both ABIs, the proxy admin selector and its version slot")
    parser.add_argument("--reserve", action="append", default=[], metavar="ROLE=SLOT",
                        help="also protect a deployment-specific slot (decimal or 0x-prefixed)")
    args = parser.parse_args()
    try:
        proxies = {}
        for arg in args.proxy:
            role, path = arg.split("=", 1)
            if role in proxies:
                raise ValueError(f"duplicate proxy role {role}")
            proxies[role] = Path(path)
        reserve = [(role, int(slot, 0)) for role, slot in (arg.split("=", 1) for arg in args.reserve)]
        report = check(fixed_project.read(args.project), proxies=proxies, reserve=reserve, proof=args.proof)
    except (OSError, RuntimeError, ValueError) as err:
        parser.error(str(err))
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
