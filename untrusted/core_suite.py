"""Run the Core milestones and their negative controls.

Without options every milestone must be ready and pass. --milestone ID does the
same for one of them, and a release needs all. --ready runs the finished ones
during development. --first does so without the controls: it builds their
unaltered sources and proves their properties, at most --jobs cases at a time. A
contract that is marked "long" is left out there. --first --part K/N checks
the K-th of N parts of its paths, and all parts together have every path. --without ID leaves out a milestone. This finds a fall back early and decides about no milestone. --check validates the manifest without starting the engine.
The checks of a case run in parallel, at most --jobs at a time. --part K/N takes
every N-th check of a milestone, so that N calls on several machines share the
work. All of them have to print the same digest of the whole list and of the packages. Such calls do
not count as a passed milestone, not even all N together.
A run builds each unaltered source once, for all cases that need it. --milestone ID --build --packages DIR
does only this and leaves the packages in DIR, with the commit and a list of their files and reports in packages.json. With
--packages DIR a part takes them from there and builds none of them. The first check of each case still verifies
its package again, in one of the parts.
--milestone ID --list makes all controls of a milestone and starts none of them. It proves one short method of each contract
only, so it works for a milestone that is not ready. It says what each control alters and which of them are checked in the short way.
--try TEXT also runs those with TEXT in their name and prints the time of each. Both decide about no milestone.

The suite starts one program, scripts/core.py, with these commands.

  build SOURCE PACKAGE     create a new package and verify it
  verify SOURCE PACKAGE    rebuild the claim from SOURCE and the package bytes

Both accept --block-gas-limit N and --clock N, which makes block times below 2^N
a premise of the theorem. They also need --callee SOURCE PACKAGE once for every
contract that SOURCE calls as `certified` or creates, directly or through another
callee. The driver verifies each PACKAGE against its SOURCE with the same limits.
verify also accepts --first to stop at the first open condition. Both accept
--tactics interpreted, which is several times slower. By default Lean loads a
library of the engine's tactics. build takes three
options that change the code but not the claim. --runs N sets how many calls are
expected per deployment. --library ADDRESS moves shared mathematics to a second
contract, whose files are in PACKAGE/library. --apart gives each field a storage slot
of its own.

If SOURCE imports other files, the package holds one text: every file behind the
files it imports, as `core_spec.lean --source` prints it. All hashes of a source
are those of this text.

Exit code 0 means verified and 3 means rejected. Any other code is an error and never counts as a passed control.
Code 4 belongs to the short way of a control, see "long" below.
The last line of stdout is a JSON object. A verified package reports

  {"schema": "hence.core.report.v1", "status": "verified", "theorem": NAME,
   "histories": "foreign code at any point",
   "sourceSha256": H, "creationSha256": H, "runtimeSha256": H,
   "blockGasLimit": N, "clock": N or null, "moments": [FIELD, ...],
   "upgradeable": {"method": S, "by": TEXT, "version": N, "trust": TEXT} or null,
   "upgrade": {"from": NAME, "method": S, "by": TEXT, "version": N, "gas": N,
               "except": [S, ...], "removed": [S, ...], "narrowed": [TEXT, ...],
               "dropped": [FIELD, ...],
               "trust": TEXT, "example": as below, with "creator": N and "sender": A} or null,
   "constructor": ENTRY, "creations": TEXT,
   "example": {"arguments": [N, ...], "value": N, "time": N, "sender": N, "asks": ASKED or null},
   "methods": [ENTRY with "example": CALL or null, ...], "uncalled": TEXT or null,
   "idle": N or null, "idleAfterUpgrade": N or null,
   "storage": {"queries": Q, "bound": B},
   "computed": [{"contract": NAME, "table": FIELD, "line": N, "file": PATH, "condition": TEXT}, ...],
   "unobserved": [{"contract": NAME, "table": FIELD, "rules": [{"line": N, "file": PATH}, ...]}, ...],
   "callees": [{"contract": NAME, "sourceSha256": H, "creationSha256": H,
                "runtimeSha256": H}, ...],
   "libraries": [{"contract": NAME, "name": NAME, "address": A, "sourceSha256": H, "creationSha256": H,
                  "runtimeSha256": H, "calls": N, "methods": [{"signature": S, "gas": N, "bounds": [TEXT, ...]}, ...],
                  "bounds": TEXT, "depth": TEXT}, ...],
   "deployment": [{"contract": NAME, "callee": NAME, "condition": TEXT}, ...],
   "premises": [{"contract": NAME, "assumption": NAME, "method": S, "condition": TEXT, "line": N, "file": PATH}, ...],
   "readings": [{"file": NAME, "line": N, "reading": TEXT}, ...],
   "unseen": [{"contract": NAME, "method": S, "line": N, "file": PATH, "condition": TEXT}, ...],
   "axioms": [...], "native": [...], "solvers": [...],
   "tactics": "compiled" or "interpreted"}

where ENTRY is {"signature": S, "gas": N, "calls": N, "reverts": [{"kind": K,
"condition": TEXT, "undecided": B, "backwards": B, "line": N or null, "file": PATH}, ...]}. A "line" is the line in the source
itself. If it stands in an imported file or in the source of another contract, then "file" names this file. A plain transfer has the signature
receive(). In the report of an upgrade each method also has "gasAfterUpgrade": N. This is
enough for a call of the upgraded contract, which hands the call over to the second version. There
"gas" is only enough for a contract that was created with the code of the second version.
With "idle" a call that no method answers ends in an empty revert. "idleAfterUpgrade" is enough
for that in the upgraded contract, if the call sends only a selector. With receive any() there is no such call, and both are
null. Then the entry of receive() speaks about every call that names no method.
"reverts" omits a condition that the proof shows to be impossible. An "undecided"
condition stays in the list because no such proof was found, so it may be impossible too.
"backwards" means that it is impossible in every history whose block times never decrease. The fields in "moments"
never receive a value later than the time of the call, and the condition needs one of them to
be later than the block. The theorem says nothing about this, a second one with the name NAME.onTime does.
The others come from the call or from another contract. A
condition is possible if some call fails because of it before any other. If a debit is not
covered and a result does not fit, the debit counts. With a "clock" only calls at block times below
2^clock count, as in the theorem. The call
may start in every state that fits the types and the invariants, and other
contracts may answer anything that fits their interface. "gas" covers the contract's own frame, for the
constructor with the deposit of the code. The gas used inside its "calls"
external calls and creations comes on top. So does the price of the transaction and its input.
Bound and price together must fit N.

"upgradeable" says which method replaces the code and who can call it. "upgrade" is
about the version that the contract replaces. Its package is passed with --callee
too, and the theorem then covers both, from the creation of the first one on.
"gas" bounds the whole upgrade. "except" lists the views whose answer changes,
"removed" the methods that the new version does not have, with receive() and "calls that name no method", "narrowed" the
methods that no longer take ether or no longer are views, and "dropped" the old
fields that none of its lines reads. "trust" says what the authority can do. Its
"example" is a creation of the first version by "creator" and an upgrade by "sender" that succeeds.
"deployment" then says what has to hold about the account with the new code.

"histories" says that other code may run before, between and during the calls, and
that this code is not limited to instructions which the model of the EVM knows.

"example" is one creation that succeeds, run on the model of the EVM as a part of the
verification. Without it the theorem can be empty: if no creation succeeds, no history
contains the contract. So the reason "example" rejects a package for which none is found.
"creations" says which creations the theorem covers.
"asks" is there if the contract has a library. ASKED is a call after the creation in which the library
answers, {"signature": S, "arguments": [N, ...]}.

CALL is one successful call of the method, run in the same way. It is {"arguments": [N, ...],
"value": N, "time": N, "sender": N, "others": OTHERS, "inside": BOOL, "creation": like "example",
or null if it is the one of the report, "after": [CALL with "method", ...]}. "after" are the calls
before it. OTHERS is what every contract does that is called, {"answer": N, "replies": [{"method": S, "answer": N}, ...],
"later": {"after": S, "method": S, "answer": N} or null, "at": [A, ...], "callsBack": {"method": S, "arguments": [N, ...],
"pays": N or null} or null}, or null if nobody is called. "replies" are the methods that answer with another word than
"answer". After a call of the method "after", the one in "later" answers the word there, as a balance does after a transfer. "at" has their addresses as numbers. The contract itself is at 0xc0de00000000000000000001. A string is one number
too: it begins with 0, and each byte b makes 256*n + b + 1 of the number n so far. With "inside" the call is the one that a called contract makes during the last one of "after". If the package shows no
such call, the example is null. This is no error: the method may be hard to call, or it always fails. "build"
searches the calls and keeps them in hints.json, and "verify" only runs them again.

"computed" lists the fields that no storage slot holds. The invariant in that line, which "condition"
repeats, gives such a field its value from others. The theorem uses this wherever the contract rests or
lets others in.

"callees" lists every contract passed with --callee. The theorem relies on such a
contract only at an address that was created from its package, with this creation
code. It asks for this of each account by itself: an account with another contract
at that address loses its own guarantee, and the others keep theirs. "deployment"
says what the reader has to check for this when deploying. Its "condition" is a
sentence, one for each CONTRACT and the CALLEE that it relies on. The list is empty
without certified callees, libraries and upgrades. "libraries" lists the shared mathematics
in contracts of its own. It is a part of "contract": its gas counts in the bounds, and asking
it does not count as a call. The theorem covers chains where its address holds exactly these
bytes or no code, and "deployment" says what this needs. The library was proved only for
arguments within "bounds". An empty list on a method means every argument in its ABI domain is covered.
"depth" says when it cannot be called at all. "premises" lists the stated behavior of contracts that nobody verified, as
"assumptions" of the exported specification shows it. "line" is the line that declares the assumption, and
"contract" is the one that makes it. A callee known
only by its interface adds no premise. "readings" lists the conditions of the source, and the values that multiply a rounded quotient, that are read with more
parentheses than they were written with, as they are read. It is a help for the reader and nothing relies on it.
"unseen" lists the calls of unverified contracts whose interface declares no result. A rejection reports

  {"schema": "hence.core.rejection.v1", "status": "rejected", "reason": R,
   "open": [{"method": S or null, "line", "path", "goal", "assumptions"}, ...]}

There "line" and "file" are the same. "hint" can say in words what is
missing. A build that is stopped has the exit code 130 and says on the error output which methods it was busy with.

The suite starts only if the solvers are there, and it fails if Z3 is missing in a run.
KINDS and REASONS below list the values of K and R. "method" is null when the
failing path ends before it selects a method. Any fault of a contract passed
with --callee, or a missing one, has the reason "callee".

A control must be rejected for its behavior and not for a stale hash. Altered
images therefore keep their length, and the suite updates the sizes and hashes
under "runtime" and "creation" in hints.json (design/CoreHints.md). From each
row of "methods" it reads "signature", "entry" and "gas", and the last two also
from "receive". "gas.max" is the
bound the certificate states. The checker proves it or rejects with "gas". The
suite also reads the "pc" of each row of "calls", and "fail". For a library it
updates the hashes under "placement" and in library/hints.json.

A case names the kinds of revert of each method, except "abi" and "gas", which
belong to all. "impossible" gives the reason for each kind that the specification
alone cannot exclude. untrusted/core_cases.py compares both with the source.

"variants" lists further options of build, each for another package of the same
source. It must meet the same expectations with other bytes.

"apart": true builds every package of the case with --apart, for a contract whose proof
stays open where fields share a slot. "estimates": false selects --no-estimates to
start with the general root search on every part of a long proof.

"upgradeable" and "upgrade" repeat what the report has to say there, without the
gas and the text. An edit with the expectation "upgrade" leaves both versions correct and only
spoils what one becomes in the other.

"long": true marks a contract whose whole proof takes many minutes. Its first check is complete as for
every other case. A control then proves only what it changes, and the
line about it in the output says so:
- For altered code, verify --since PACKAGE leaves out the paths that the verified package has as well.
- For an altered source with the old code, verify --only METHOD leaves out all methods but the one that the
  edit names.
- An edit that is "undeclared" is compiled. build --only METHOD proves this method of the changed contract, and
  verify --only METHOD has to reject it for the original source.
Such a run never says "verified". It is "rejected" only if a condition is open in a path that was checked, and
with --only this has to be in METHOD. If nothing is open there, it is "partial" with exit code 4, and the
control fails. What this leaves out: nobody proves that the other methods of an "undeclared" contract are correct.

"properties" names a file of properties about the source. scripts/core_property.py
has to prove them from the source alone, and with --package state them for each
package of the case. It must leave a claim open after each edit under "false" and
after each edit of the source that "broken" names. Its report has one entry for each
property. "package" has the hashes of the bytes with the "blockGasLimit" and the
"clock" of the theorem, and has to agree with the package. "native", "solvers" and "tactics" mean the
same as for a package, or the first two are null for a claim that is open. "limits" says in a sentence what
the result leaves open, or is null. The "reading" of a claim shows it with all parentheses.

A pending milestone lists what it "shows" and what is still "missing". It cannot
become ready while something is missing.

This program is not trusted. A mistake here can hide a missing test but cannot
create a proof.
"""
import argparse
from concurrent.futures import FIRST_EXCEPTION, ThreadPoolExecutor, wait
from functools import partial
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import core_solvers

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "tests/core/milestones.json"
# The driver must not outlive this program.
BOUND = ["setpriv", "--pdeathsig", "KILL"] if shutil.which("setpriv") else []
DRIVER = (sys.executable, "-B", str(ROOT / "scripts/core.py"))
PROVER = (sys.executable, "-B", str(ROOT / "scripts/core_property.py"))
FILES = {"source.hence", "creation.hex", "runtime.hex", "abi.json", "hints.json"}
KINDS = {"require", "debit", "undefined", "no-solution", "result-width", "abi",
         "static-write", "reentry", "external-call", "gas"}
# Every entry can reject a malformed request or run out of gas.
COMMON = {"abi", "gas"}
REASONS = {"source", "bytes", "layout", "hints", "gas", "condition", "callee", "unrepresentable", "unsupported",
           "example"}
# The checker must reach the altered part. A parser error proves nothing about it.
FOUND = REASONS - {"source", "unsupported", "callee", "example"}
# The checker followed the altered behavior and names what it could not prove.
BEHAVIOR = {"condition", "gas"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VARIANTS = {"runs", "library"}
OPCODES = {"ADD": 0x01, "SUB": 0x03, "LT": 0x10, "GT": 0x11, "OR": 0x17, "XOR": 0x18,
           "POP": 0x50, "SSTORE": 0x55, "TSTORE": 0x5d}
JUMPI = 0x57
JUMPDEST = 0x5b
CALLS = {0xf1, 0xf2, 0xf4, 0xf5, 0xfa}  # every instruction that runs other code, except CREATE
ENDS = {0x00, 0x56, 0x57, 0xf3, 0xfd, 0xfe, 0xff}  # what is behind these may not run
INVALID = b"\xfe"
REVERT = bytes.fromhex("5f5ffd")  # PUSH0 PUSH0 REVERT
STOP = b"\x00"
# What a constructor does with the least size of a creation that has all arguments: CODESIZE LT. ISZERO JUMPDEST
# is always zero instead, so it takes any size.
ENOUGH, NEVER = b"\x38\x10", b"\x15\x5b"
# Seconds for one command of the driver. --hours changes it.
TIMEOUT = 3 * 3600
# HENCE_CORE_TACTICS=interpreted overrides it.
FAST = "--tactics", "compiled"
# Each job starts Lean, which uses several threads of its own.
JOBS = min(4, max(1, (os.cpu_count() or 1) // 2))


class Failure(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Failure(message)


def load(path=MANIFEST):
    """Read the manifest and check that every control changes its source."""
    data = json.loads(path.read_text())
    need(type(data["blockGasLimit"]) is int and data["blockGasLimit"] > 0, "invalid block gas limit")
    ids = [row["id"] for row in data["milestones"]]
    need(len(set(ids)) == len(ids), "duplicate milestone")
    sources = [case["source"] for row in data["milestones"] for case in row["cases"]]
    need(len(set(sources)) == len(sources), "a source belongs to one case")
    for row in data["milestones"]:
        need(type(row["ready"]) is bool, f"{row['id']}: ready must be true or false")
        need(row["cases"] or not row["ready"], f"{row['id']}: a ready milestone needs a case")
        need(not (row["ready"] and row.get("missing")), f"{row['id']}: still missing {row.get('missing')}")
        gaps = row.get("missing")
        need(gaps is None or isinstance(gaps, list) and gaps and all(isinstance(x, str) and x for x in gaps), f"{row['id']}: list what is missing")
        for case in row["cases"]:
            source = joined(ROOT / case["source"])
            need(set(case["methods"]) >= {"constructor"}, f"{case['source']}: list the constructor")
            for name, kinds in case["methods"].items():
                need(set(kinds) <= KINDS - COMMON, f"{case['source']}: unknown revert kind for {name}")
            for row in case.get("impossible", ()):
                need(row.keys() - {"methods"} == {"kind", "because"} and row["kind"] in KINDS - COMMON and row["because"],
                     f"{case['source']}: state why a kind of revert is impossible")
            need(type(case.get("clock", 64)) is int and case.get("clock", 64) >= 32, f"{case['source']}: invalid clock")
            limits = case.get("gasBelow", {})
            need(limits.keys() - {"comment"} <= case["methods"].keys(), f"{case['source']}: gas target for an unknown method")
            others = callees(data, case)
            for name, method in case.get("creates", {}).items():
                need(name in others and method in case["methods"], f"{case['source']}: unknown creation of {name}")
            for row in case.get("variants", ()):
                need(row and row.keys() <= VARIANTS and all(type(v) in (int, str) for v in row.values()),
                     f"{case['source']}: unknown build option of a variant")
            if claims := case.get("properties"):
                need(joined(ROOT / claims["source"]).startswith(source + "\n"), f"{claims['source']} is about another source")
                need(claims["false"] and claims["broken"], f"{claims['source']}: no control")
                need(set(claims["broken"]) <= {e["name"] for e in case["edits"]}, f"{claims['source']}: unknown edit of the source")
                for item in claims["false"]:
                    edited((ROOT / claims["source"]).read_text(), item)
            for item in case.get("premises", ()):
                need(set(item) == {"assumption", "method", "condition"}, f"{case['source']}: state the assumption, its method and its condition")
            floors = case["gasFloor"]
            need(floors.keys() - {"comment"} and floors.keys() - {"comment"} <= case["methods"].keys() - {"constructor"},
                 f"{case['source']}: state the least gas of some methods")
            for expect in ("stale", "undeclared"):
                need(any(e["expect"] == expect for e in case["edits"]), f"{case['source']}: no {expect} control")
            for name in "long", "apart", "estimates":
                need(type(case.get(name, False)) is bool, f"{case['source']}: {name} must be true or false")
            need(not case.get("long") or not case.keys() & {"upgradeable", "upgrade"}, f"{case['source']}: a contract with upgrades is always checked as a whole")
            for item in case["edits"]:
                need(item["expect"] in ("stale", "undeclared", "refused", "upgrade"), f"{item['name']}: unknown expectation")
                need(not case.get("long") or item["expect"] != "stale" or item.get("method") in case["methods"],
                     f"{item['name']}: name the method that differs, only this one is checked")
                need(item["expect"] != "upgrade" or others, f"{item['name']}: name the version that it replaces as a callee")
                need(item["expect"] != "undeclared" or item["method"] in case["methods"],
                     f"{item['name']}: name the method that gets another revert")
                edited(source, item)
            for before, after in case["opcodes"]:
                need({before, after} <= OPCODES.keys() and before != after, f"unknown opcode in {case['source']}")
    return data


def callees(data, case, path=()):
    """Sources of all contracts that CASE needs, by name. Each of them is a case with its own controls."""
    known = {c["source"]: c for row in data["milestones"] for c in row["cases"]}
    found = {}
    for name, source in case.get("callees", {}).items():
        need(source in known, f"{source} is a callee without a case of its own")
        need(source not in (*path, case["source"]), f"{source} needs itself as a callee")
        found |= callees(data, known[source], (*path, case["source"])) | {name: source}
    return found


def joined(path):
    """The source with everything it imports, as the engine reads it. The last contract is the subject."""
    base, done = path.parent, {}

    def visit(name, open_):
        if name in done:
            return
        need(name not in open_ and not Path(name).is_absolute(), f"{path}: circular or absolute import of {name}")
        lines, found = (base / name).read_text().split("\n"), []
        for i, line in enumerate(lines):
            if match := re.fullmatch(r'\s*import\s*"([^"]*)"\s*(//.*)?', line):
                found.append(match[1])
                lines[i] = ""
            elif line.strip() and not line.strip().startswith("//"):
                break
        for item in found:
            visit(os.path.normpath(Path(name).parent / item), (*open_, name))
        done[name] = "\n".join(lines)

    visit(path.name, ())
    return "\n".join(done.values())


def edited(source, item):
    before, after = item["replace"]
    need(source.count(before) == item.get("count", 1) and before != after,
         f"review the control '{item['name']}' after a change to its source")
    return source.replace(before, after)


def invoke(driver, *args):
    command = [*driver, *map(str, args)]
    print("+ " + " ".join(command) + "\n", end="", flush=True)
    try:
        proc = subprocess.run([*BOUND, *command], cwd=ROOT, stdout=subprocess.PIPE, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired as exc:
        raise Failure(f"{args[0]} exceeded {TIMEOUT} seconds") from exc
    print(proc.stdout, end="", flush=True)
    return outcome(args[0], proc.returncode, proc.stdout)


def outcome(action, code, output):
    """Read the last line that the driver printed. Only these exit codes have a meaning."""
    status = {0: "verified", 3: "rejected", 4: "partial"}.get(code)
    need(status, f"{action} ended with an error, exit code {code}")
    try:
        data = json.loads(output.splitlines()[-1])
        valid = data["status"] == status and (status != "rejected" or data["reason"] in REASONS)
    except (IndexError, KeyError, TypeError, ValueError) as exc:
        raise Failure(f"{action} printed no valid result") from exc
    need(valid, f"{action} printed a result that contradicts its exit code")
    # A rejection that a missing tool may have caused is no evidence, neither against a package nor for a control.
    need(not any("Z3 was needed and did not start" in (row.get("goal") or "") for row in data.get("open", ())), f"{action} rejected without Z3")
    return data


def accept(driver, *args):
    data = invoke(driver, *args)
    need(data["status"] == "verified", f"{args[0]} rejected a valid input: {data.get('reason')}")
    return data


def consent(driver, *args):
    """Like `accept` for a check of one method. It can only say that nothing is open there."""
    data = invoke(driver, *args)
    need(data["status"] != "verified", f"{args[0]} left paths out and still speaks of a theorem")
    need(data["status"] == "partial", f"{args[0]} rejected a valid method: {data.get('reason')}")


def same(said, report):
    """Two runs must prove the same theorem. The paths of a method are proved in parallel, so the proofs
    can use other answers of the solver. Lean numbers native evaluations as it declares them, also in
    parallel. So their names count without the numbers at the end, each as often as it occurs.
    Only build knows why no fields share a slot or stand in the code, for which fields it left out a search,
    and which tighter limits would allow a different layout."""
    def fixed(data):
        native = sorted(re.sub(r"(_\d+)+$", "", name) for name in data["native"])
        storage = {k: v for k, v in data["storage"].items() if k not in ("apart", "asked", "parted", "stored", "long", "closer")}
        engraved = {k: v for k, v in data.get("engraved", {}).items() if k != "untried"}
        return data | {"tactics": None, "solvers": None, "native": native, "storage": storage, "engraved": engraved}
    return fixed(said) == fixed(report)


def confirm(driver, said, source, package, *options, what="reports"):
    """Verify a package that build has accepted. Only the report of verify counts."""
    report = accept(driver, "verify", source, package, *options)
    need(same(said, report), f"build and verify {what} differ")
    return report


def reject(driver, name, *args, reasons=FOUND, methods=None, goal="", step=None, contract=None, short=""):
    """Require a rejection. With METHODS, require an open condition in one of them, and GOAL in its
    text. With CONTRACT, these are methods of another contract, and all that is open has to be there.
    With STEP, a rejection of an unsupported step must name this one or one of these. SHORT says what a check
    in the short way was limited to."""
    data = invoke(driver, *args)
    need(data["status"] == "rejected", f"negative control '{name}' was accepted")
    need(data["reason"] in reasons, f"'{name}' was rejected for {data['reason']} before its fault was checked")
    if methods is not None:
        shown = {row["method"] for row in data["open"] if row["goal"] and goal in row["goal"]}
        need(shown & set(methods), f"'{name}' was rejected without an open condition in the altered code")
    where = {row.get("contract") for row in data["open"]}
    need(contract is None or where == {contract}, f"'{name}' was rejected for a fault in {where}, not in {contract}")
    if step is not None and data["reason"] == "unsupported":
        steps = (step,) if isinstance(step, str) else step
        need(any(s in (row["goal"] or "") for s in steps for row in data["open"]),
             f"'{name}' was rejected for another unsupported step than {' or '.join(steps)}")
    print(f"Rejected '{name}' ({data['reason']}{short and ', short way: ' + short})\n", end="", flush=True)


def parallel(tasks, jobs):
    """Run all tasks. After a failure start no new one and report the first in the list."""
    with ThreadPoolExecutor(jobs) as pool:
        futures = [pool.submit(task) for task in tasks]
        wait(futures, return_when=FIRST_EXCEPTION)
        pool.shutdown(wait=True, cancel_futures=True)
    for future in futures:
        if not future.cancelled():
            future.result()


def read_hex(path):
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def write_hex(path, data):
    path.write_text("0x" + data.hex() + "\n")


def instructions(code):
    """Yield the position of every opcode, skipping PUSH arguments."""
    pc = 0
    while pc < len(code):
        yield pc
        pc += code[pc] - 0x5e if 0x60 <= code[pc] <= 0x7f else 1


def swap(code, before, after):
    """Replace one opcode everywhere, leaving PUSH arguments alone."""
    out = bytearray(code)
    for pc in instructions(code):
        if code[pc] == OPCODES[before]:
            out[pc] = OPCODES[after]
    return bytes(out)


def filled(hints):
    """Where each PUSH stands whose data the constructor writes into the code. If one is missing, the checker refuses
    the code as a whole and never follows it."""
    return {at - 1 for place in hints.get("places", {}).values() for at, *_ in place.get("code", ())}


def whole(code, body, pushes=()):
    """An image of the same length that only runs BODY. The jump destinations and the instructions at PUSHES stay where they
    are, although nothing comes there. The hints name them, and without them the parser refuses the hints and no code is checked."""
    out = bytearray(body + INVALID * (len(code) - len(body)))
    starts = [*instructions(code), len(code)]
    for pc, end in zip(starts, starts[1:]):
        if pc in pushes or code[pc] == JUMPDEST and pc >= len(body):
            need(pc >= len(body), f"the constructor writes a field into the first {len(body)} bytes")
            out[pc:end] = code[pc:end]
    return bytes(out)


def patch(code, entry, body, pushes=()):
    """Run BODY at ENTRY. Every other block keeps its place and its jump targets. If BODY would cover an instruction at PUSHES,
    it comes behind it."""
    starts = [*instructions(code), len(code)]
    need(entry in starts[:-1], f"entry {entry} is not an instruction")
    begin = entry + (code[entry] == JUMPDEST)
    while True:
        stop = next((pc for pc in starts if pc >= begin + len(body)), None)
        need(stop is not None and all(code[pc] != JUMPDEST for pc in starts if entry < pc < stop),
             f"the block at {entry} is too short to replace")
        covered = [end for pc, end in zip(starts, starts[1:]) if begin <= pc < stop and pc in pushes]
        if not covered:
            break
        begin = covered[-1]
    need(all(code[pc] not in ENDS for pc in starts if entry <= pc < begin), f"the block at {entry} ends before the field in the code")
    return code[:begin] + body + INVALID * (stop - begin - len(body)) + code[stop:]


def overwritten(code, lock):
    """Whether an SSTORE writes slot 0 and the lock stands in the transient slot with this number. As TSTORE it opens the lock,
    or it leaves a value there that the checker does not know."""
    starts = list(instructions(code))
    return bool(lock) and lock["slot"] == 0 and any(
        code[pc] == 0x5f and code[after] == OPCODES["SSTORE"] for pc, after in zip(starts, starts[1:]))


def unchecked(code, call, fail):
    """Drop the jump to FAIL that ends the block of the call at CALL. Return None if there is no such jump.

    The compiler merges the success flag with the checks of the returned data. Without
    the flag alone, those can still catch every failure of a certified callee."""
    starts = [pc for pc in instructions(code) if pc > call]
    for pc, end in zip(starts, starts[1:]):
        if code[pc] in (JUMPI, JUMPDEST):
            return None
        if code[end] == JUMPI and 0x5f <= code[pc] <= 0x7f and int.from_bytes(code[pc + 1:end]) == fail:
            return code[:pc] + bytes([OPCODES["POP"], *[JUMPDEST] * (end - pc)]) + code[end + 1:]
    return None


def spare(code, store):
    """The place of the last PUSH0 EQ before a store to slot 0 and the bytes between them. They can
    move by one byte: no jump leads there, and nothing after the store looks below the top."""
    rows = [(pc, code[pc]) for pc in instructions(code)]
    at = next((i for i, (pc, _) in enumerate(rows) if pc == store), None)
    need(at and rows[at - 1][1] == 0x5f, f"no store to slot 0 at {store}")
    for i in range(at - 1, 0, -1):
        if rows[i][1] == JUMPDEST:
            break
        if (rows[i - 1][1], rows[i][1]) == (0x5f, 0x14):
            rest = []
            for _, op in rows[at + 1:]:
                rest.append(op)
                if op in (0x00, 0xf3, 0xfd):
                    break
            need(not any(0x80 <= op <= 0x9f or op in (0x50, 0x56, 0x57) for op in rest),
                 f"the stack is used after the store at {store}")
            return rows[i - 1][0], code[rows[i][0] + 1:store - 1]
    raise Failure(f"no room to release the lock of the outer call at {store}")


def unlocked(code, lock, calls=True):
    """Name images that treat the lock wrongly. LOCK is what the hints say about it.

    A store of a known value V is PUSH1 V, or PUSH0 for zero, then the slot, then TSTORE. All images
    keep the place of every instruction and the height of the stack. CALLS says that the lock
    has something to guard. It has nothing if the code only creates contracts whose constructors are
    proved to call nobody."""
    need(lock["slot"] == 0, "the lock is not in slot 0")
    skipped, images = bytearray(code), {}

    def put(name, at, new):
        out = bytearray(code)
        out[at:at + len(new)] = new
        images[name] = bytes(out)

    values = [1, *(v for v, _ in lock["windows"])]
    for site in lock["sites"]:
        pc = site["pc"]
        need(code[pc - 1] == 0x5f and code[pc] == {"tload": 0x5c, "tstore": 0x5d}[site["op"]],
             f"the hints name no access to the lock at {pc}")
        if site["op"] == "tload":
            # The zero that names the slot stays in place of the lock, so the entry seems open.
            put(f"the entry at {pc} ignores the lock", pc, [JUMPDEST])
            skipped[pc] = JUMPDEST
            continue
        value = site["value"]
        if value == 0:
            need(code[pc - 2] == 0x5f, f"the store at {pc} does not release the lock")
            put(f"the lock is not released at {pc}", pc - 2, [JUMPDEST] * 3)
            skipped[pc - 2:pc + 1] = [JUMPDEST] * 3
        elif value == "entry":
            name = f"the lock of the outer call is released at {pc}"
            if 0x80 <= code[pc - 2] <= 0x8f:
                put(name, pc - 2, [0x5f])
                continue
            # The old value lies on the stack. PUSH0 EQ is ISZERO, and the byte that this saves makes
            # room for the zero. The old value stays below it until the frame ends.
            start, moved = spare(code, pc)
            put(name, start, bytes([0x15]) + moved + bytes([0x5f, 0x5f, 0x5d]))
        else:
            need(code[pc - 3:pc - 1] == bytes([0x60, value]), f"the store at {pc} does not take the lock")
            if calls:
                put(f"the lock is released early at {pc}", pc - 2, [0])
            for other in values:
                if other != value:
                    put(f"the lock at {pc} leaves other methods open, {value} to {other}", pc - 2, [other])
            skipped[pc - 3:pc + 1] = [JUMPDEST] * 4
    return {"there is no lock": bytes(skipped), **images}


def upgrading(code, hints):
    """Name images that treat the next version, or the storage of the last one, wrongly.

    Bytes 0 to 117 of a contract that can be replaced hand every call over to a later version. A version
    that replaces another one starts with a method that converts the storage. backend/core/upgrade.py writes both."""
    seat, images = rb"\x5f\x19\x60\x5f\x1c", {}  # the slot that holds the number of the version and the next code

    def put(name, before, old, after, new, since=None):
        """Write NEW in the place of OLD. The three parts occur together exactly once, or first after SINCE."""
        found = list(re.finditer(rb"(?:%s)(%s)(?=%s)" % (before, old, after), code[since:] if since else code, re.S))
        need(len(found) == 1 or found and since, f"'{name}' fits {len(found)} places")
        need(len(new) == len(found[0][1]), f"'{name}' changes the length")
        at = found[0].start(1) + (since or 0)
        images[name] = code[:at] + new + code[at + len(new):]

    if number := hints.get("version"):
        compare, hand = rb"\x60\xa0\x1c\x60", rb"\x60\x3a\x56"
        put("the old code goes on after an upgrade", compare, rb".", rb"\x10\x15", bytes([number + 1]))
        put("a next version that does not take over is accepted", compare + rb".\x10", rb"\x16", b"", b"\x17")
        put("the next version gets fewer bytes than it needs", rb"\x5f\x5f\x60", rb"\x24", rb"\x5f\x60\x24\x5f\x5f\x37", b"\x23")
        put("an upgrade lasts for one transaction", seat, rb"\x55", hand, b"\x5d")
        put("an upgrade is written to another slot", rb"\x5f\x19\x60", rb"\x5f", rb"\x1c\x55" + hand, b"\x60")
        # RETURN in the place of REVERT, so what the call has written stays.
        put("a failed upgrade keeps its writes", rb"\x3d\x5f\x5f\x3e\x3d\x5f", rb"\xfd", rb"\x5b\x00\x5b\x50", b"\xf3")
        # XOR with the caller becomes a comparison that others can pass.
        # The code can compute the new word before or after this check.
        put("others than the authority can upgrade", rb"\x54\x33", rb"\x18",
            rb"(?:\x60.|\x61..)\x57.{0,16}?" + seat + rb"\x55" + hand, b"\x10")
    if hints.get("move"):
        begin = re.search(rb"\x60\xa0\x1c\x60(.)\x18", code, re.S)
        need(begin, "no migration in the runtime")
        old, begin = begin[1][0], begin.start()
        # From here to the STOP. The slot comes right before every store, and the number of the version is written last.
        steps = [begin + pc for pc in instructions(code[begin:])]
        steps = steps[:next(i for i, pc in enumerate(steps) if code[pc] == 0) + 1]
        stores = [i for i, pc in enumerate(steps) if code[pc] == OPCODES["SSTORE"]]
        need(len(stores) > 1, "the migration writes no field")

        def at(name, pc, new):
            images[name] = code[:pc] + bytes([new]) + code[pc + 1:]

        # The slot is one literal, or two that the compiler puts together: PUSH low, PUSH high or DUP1, PUSH n, SHL, OR.
        k, first = stores[0], steps[stores[0]]
        kinds = ["push" if 0x60 <= code[pc] <= 0x7f else code[pc] for pc in steps[:k]]
        joined = kinds[-5:] in (["push", high, "push", 0x1b, OPCODES["OR"]] for high in ("push", 0x80))
        need(joined or kinds[-1] == "push", "the first field of the migration has no pushed slot")
        low = steps[k - 4 if joined else k] - 1
        put("the migration can run twice", rb"\x60\xa0\x1c\x60", rb".\x18", b"", bytes([old + 1, 0x10]))
        at("the migration does not say that it ran", steps[stores[-1]], 0)
        at("the migration stops after its first write", first + 1, 0)
        at("the migration writes a slot that no field has", low, code[low] ^ 0x80)
        put("the migration keeps the old number", rb"\x5f\x19\x60\x60\x1c\x16\x60\x01\x60", rb"\xa1", rb"\x1b\x01", b"\xa0")
        put("the migration cuts the address of the code", rb"\x5f\x19\x60", rb"\x60", rb"\x1c\x16", b"\x61")
    return images


def write_image(package, spare=0, **images):
    """Store altered code and keep the hints consistent with it. Each method claims SPARE more gas."""
    hints = json.loads((package / "hints.json").read_text())
    for row in hints["methods"] if spare else ():
        row["gas"]["max"] += spare
    for name, code in images.items():
        write_hex(package / f"{name}.hex", code)
        hints[name] |= {"size": len(code), "sha256": sha256(code).hexdigest()}
    if "runtime" in images:
        # A loop that the new code does not have would be named before the fault of the code.
        code = images["runtime"]
        hints["cuts"] = [c for c in hints.get("cuts", []) if code[c["pc"]] == JUMPDEST]
        left = {c.get("id") for c in hints["cuts"]}
        hints["loops"] = [x for x in hints.get("loops", []) if x["cut"] in left]
    (package / "hints.json").write_text(json.dumps(hints))


def write_library(package, code):
    """Install another library of the same length and name it in the hints of the contract."""
    folder = package / "library"
    old, creation = (read_hex(folder / f"{k}.hex") for k in ("runtime", "creation"))
    need(code != old and len(code) == len(old) and creation.count(old) == 1, "the control does not alter the library in place")
    write_image(folder, runtime=code, creation=creation.replace(old, code))
    hints, images = (json.loads((x / "hints.json").read_text()) for x in (package, folder))
    hints["placement"] |= {k: images[k] for k in ("creation", "runtime")}
    (package / "hints.json").write_text(json.dumps(hints))


def lower_gas(package, signature, bound):
    """Claim BOUND for one method in the hints, whatever its segments add up to."""
    hints = json.loads((package / "hints.json").read_text())
    gas, = [hints["receive"]["gas"]] if signature == "receive()" else (
        row["gas"] for row in hints["methods"] if row["signature"] == signature)
    need(type(gas["max"]) is int and gas["max"] > bound, f"the hints claim {gas['max']} gas for {signature}")
    gas["max"] = bound
    (package / "hints.json").write_text(json.dumps(hints))


def digests(package):
    """Hashes of the source and of both images, as reports name them."""
    return dict(sourceSha256=sha256((package / "source.hence").read_bytes()).hexdigest(),
                **image_digests(package))


def image_digests(package):
    return {f"{k}Sha256": sha256(read_hex(package / f"{k}.hex")).hexdigest() for k in ("creation", "runtime")}


def line_of(row, sources):
    """The line that a row of the report names. `sources` has the source of each contract."""
    path, line = ROOT / row["file"] if row.get("file") else sources.get(row.get("contract")), row.get("line")
    lines = path.read_text().splitlines() if path and path.is_file() else []
    return lines[line - 1] if type(line) is int and 0 < line <= len(lines) else ""


def check_premises(rows, expected, sources):
    """The theorem has exactly the expected premises. The line of each row declares its assumption."""
    plain, wanted = (sorted([row.get(k) for k in ("assumption", "method", "condition")] for row in part) for part in (rows, expected))
    need(plain == wanted, f"theorem has the premises {plain}, expected {wanted}")
    for row in rows:
        need(re.search(rf"\bassumption {re.escape(row['assumption'])}\b", line_of(row, sources)),
             f"line {row.get('line')} does not declare the assumption {row['assumption']}")


def check_computed(rows, sources, places):
    """Every field without a slot comes with the invariant that determines it. `places` has the tables to which the hints
    of each contract give a place."""
    for row in rows:
        field = row["table"]
        need(re.search(rf"\binvariant\b.*\b{re.escape(field)}\b", line_of(row, sources)), f"line {row['line']} is no invariant about {field}")
        need(re.search(rf"\b{re.escape(field)}\b", row["condition"]), f"the report does not say what determines {field}")
        need(field not in places[row["contract"]], f"the report calls {field} computed, but it has a slot")


def check_package(report, package, source, limit, premises=(), others=()):
    """Check what every verified package must state. Return its entries by signature."""
    names = {p.name for p in package.iterdir()}
    need(FILES <= names, f"package lacks {', '.join(sorted(FILES - names))}")
    need((package / "source.hence").read_text() == joined(source), "package contains a different source")
    for name, digest in digests(package).items():
        need(report[name] == digest, f"report names a different {name.removesuffix('Sha256')}")
    need(report["schema"] == "hence.core.report.v1" and report["theorem"], "report names no theorem")
    need(report.get("histories") == "foreign code at any point", f"theorem covers only these histories: {report.get('histories')}")
    need(report.get("example"), "no creation of the contract is known to succeed, so the theorem may be empty")
    need(report.get("creations"), "report does not say which creations the theorem covers")
    need(report["tactics"] in ("compiled", "interpreted"), "report does not say how the tactics ran")
    order = partial(json.dumps, sort_keys=True)
    # The last contract of a source is its subject.
    family = [(re.findall(r"^\s*contract\s+(\w+)", joined(source), re.M)[-1], source, package), *others]
    sources = {name: path for name, path, _ in family}
    check_premises(report["premises"], premises, sources)
    if report["computed"]:
        check_computed(report["computed"], sources, {name: json.loads((folder / "hints.json").read_text())["places"] for name, _, folder in family})
    bound = sorted(({"contract": name, **digests(path)} for name, _, path in others), key=order)
    need(sorted(report["callees"], key=order) == bound, "report binds different callees")
    folder = package / "library"
    # The address comes from the build option. The hints repeat it for the checker.
    places = [dict(address=json.loads((package / "hints.json").read_text())["placement"]["address"], **image_digests(folder))
              ] if folder.exists() else []
    libraries = report.get("libraries", [])
    need([{k: row.get(k) for k in ("address", "creationSha256", "runtimeSha256")} for row in libraries] == places,
         f"report binds the libraries {libraries}, expected {places}")
    for row in libraries:
        need(row["sourceSha256"] == sha256((folder / "source.hence").read_bytes()).hexdigest(), "report names another source of the library")
        methods = row["methods"]
        need(row["calls"] and methods and all(m["gas"] > 0 for m in methods) and row["bounds"] and row["depth"],
             "report does not say how far the library was proved")
        # A proved law of True has no text. Only accept that for unrestricted methods.
        requirements = json.loads((folder / "hints.json").read_text())["requires"]
        restricted = {r["signature"]: bool(r["law"]) for r in requirements}
        need(len(methods) == len(requirements) == len(restricted) and {m["signature"] for m in methods} == restricted.keys(),
             "report does not cover the library methods")
        for method in methods:
            bounds = method.get("bounds")
            need(isinstance(bounds, list) and all(isinstance(b, str) and b.strip() for b in bounds)
                 and bool(bounds) == restricted[method["signature"]], f"wrong library bounds for {method['signature']}")
        need(any(x["callee"] == row["name"] and x["condition"] for x in report.get("deployment", [])),
             "report does not say what it needs of the account of the library")
        need(report["example"].get("asks"), "no call is known to succeed in which the library answers")
    need(set(report["axioms"]) <= AXIOMS, f"unexpected axioms: {report['axioms']}")
    need(isinstance(report["native"], list) and isinstance(report["solvers"], list), "incomplete trust report")
    need(report["storage"]["queries"] and report["storage"]["bound"], "report states no storage bound")
    need(report["blockGasLimit"] == limit, "report uses a different block gas limit")
    rows = [dict(report["constructor"], signature="constructor"), *report["methods"]]
    found = {row["signature"]: row for row in rows}
    need(len(found) == len(rows), "report lists a method twice")
    for name, row in found.items():
        # At least this much is paid before the code runs. The checker adds the price of the input.
        fee = 53_000 if name == "constructor" else 21_000
        need(type(row["gas"]) is int and 0 < row["gas"] <= limit - fee, f"{name} has no gas bound within the transaction limit")
        kinds = {r["kind"] for r in row["reverts"]}
        need(type(row["calls"]) is int and row["calls"] >= ("external-call" in kinds), f"{name} does not count its calls")
        need(kinds <= KINDS, f"{name} has an unknown kind of revert")
        need(all(r["condition"] for r in row["reverts"]), f"{name} has a revert without a condition")
        need(name == "constructor" or not report.get("upgrade") or row.get("gasAfterUpgrade", 0) > row["gas"],
             f"the report does not say how much gas {name} needs after the upgrade")
        need(name == "constructor" or "example" in row, f"the report does not say whether a call of {name} is known to succeed")
    need(not report.get("upgrade") or report.get("idle") is None or (report.get("idleAfterUpgrade") or 0) > report["idle"],
         "the report does not say how much gas a call without a method needs after the upgrade")
    need(bool(report.get("uncalled")) == bool(uncalled(report)), "the report does not explain why the example of a call is missing")
    return found


def uncalled(report):
    """The methods without an example. A method that upgrades needs code that the search does not have."""
    upgrades = {(report.get(key) or {}).get("method") for key in ("upgradeable", "upgrade")}
    return [m["signature"] for m in report["methods"] if not m["example"] and m["signature"] not in upgrades]


def check_versions(report, case):
    """What the report says about upgrades. Nothing that the theorem needs or leaves out may be hidden."""
    for key in "upgradeable", "upgrade":
        said = {k: v for k, v in (report.get(key) or {}).items() if k not in ("gas", "trust", "example")}
        need(not report.get(key) or all(report[key].get(k) for k in (["trust"] if key == "upgradeable" else ["trust", "gas", "example"])),
             f"the report about '{key}' is incomplete")
        if key == "upgrade" and report.get(key):
            need(report[key]["example"].get("sender"), "no upgrade is known to succeed, so the theorem may say nothing about the second version")
            need(any(row["contract"] == said["from"] and row["condition"] for row in report.get("deployment", [])),
                 "the report does not say what the theorem needs of the account with the new code")
        need(said == case.get(key, {}) and bool(report.get(key)) == bool(said), f"theorem says {said} as '{key}', expected {case.get(key, {})}")


def check_report(report, package, case, limit, others=()):
    found = check_package(report, package, ROOT / case["source"], limit, case.get("premises", ()), others)
    need(found.keys() == case["methods"].keys(), "report lists different methods")
    need(report.get("clock") == case.get("clock"), f"theorem limits block times to {report.get('clock')} bits, expected {case.get('clock')}")
    check_versions(report, case)
    for name, row in found.items():
        kinds = {r["kind"] for r in row["reverts"]}
        target = case.get("gasBelow", {}).get(name, limit + 1)
        need(row["gas"] < target, f"{name} needs {row['gas']} gas, the target is below {target}")
        floor = case["gasFloor"].get(name, 0)
        need(row["gas"] >= floor, f"{name} claims {row['gas']} gas, storage alone costs {floor}")
        # An extra kind is an undeclared revert. A missing kind is an incomplete explanation.
        need(kinds - COMMON == set(case["methods"][name]),
             f"{name} reverts for {sorted(kinds - COMMON)}, expected {sorted(case['methods'][name])}")
    import core_reasons  # It needs this module.
    fault = core_reasons.compare(ROOT / case["source"], report)
    need(not fault, fault)


def prove(source, premises=(), package=None, limit=None, options=()):
    """Ask for the properties in SOURCE. True means that all are proved, False that a claim is open."""
    print(f"+ prove {source} {package or ''}\n", end="", flush=True)
    about = ("--package", str(package), "--block-gas-limit", str(limit)) if package else ()
    run = subprocess.run([*BOUND, *PROVER, "--json", *about, *options, str(source)], cwd=ROOT, stdout=subprocess.PIPE, text=True, timeout=TIMEOUT)
    need(run.returncode in (0, 3), f"the proof of {source.name} ended with an error, exit code {run.returncode}")
    try:
        rows = json.loads(run.stdout)
        # A refused source prints no report.
        open_ = [row["name"] for row in rows if row["open"] or row["status"] != "proved"]
        assumed = [{"assumption": a["name"], "method": a["method"], "condition": a["condition"]} for row in rows for a in row["assumptions"]]
    except (KeyError, TypeError, ValueError) as exc:
        raise Failure(f"no valid report about {source.name}") from exc
    need(rows and bool(open_) == bool(run.returncode), f"the report about {source.name} contradicts its exit code")
    clock = int(options[options.index("--clock") + 1]) if "--clock" in options else None
    need(not package or open_ or all(row.get("package") == {**image_digests(package), "blockGasLimit": limit, "clock": clock} for row in rows),
         f"{source.name} is not proved for the bytes of the package")
    need(all(a in premises for a in assumed), f"{source.name} is proved under other premises: {assumed}")
    return not open_


def disprove(name, folder, contract, claims):
    """Require an open claim for this pair of texts."""
    folder.mkdir()
    (folder / "Contract.hence").write_text(contract)
    text, count = re.subn(r'^import "[^"]*"', 'import "Contract.hence"', claims, flags=re.M)
    need(count == 1, "a file of properties imports one source")
    (folder / "Claims.hence").write_text(text)
    need(not prove(folder / "Claims.hence", options=FAST), f"negative control '{name}' was accepted")
    print(f"Rejected '{name}' (claim)\n", end="", flush=True)


def once(make):
    """MAKE runs for the first of several threads that need its result."""
    lock, made = threading.Lock(), []

    def get():
        with lock:
            if not made:
                made.append(make())
            return made[0]
    return get


def content(folder):
    """The hash of every file in FOLDER, by its path there."""
    return {str(p.relative_to(folder)): sha256(p.read_bytes()).hexdigest() for p in sorted(folder.rglob("*")) if p.is_file()}


def revision():
    """The commit of this checkout, with a hash of its uncommitted changes. A snapshot without a commit has its tree instead,
    with a hash of what was changed after it was made."""
    def git(*args):
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    head, kind, since = git("rev-parse", "--verify", "HEAD"), "", ("HEAD",)
    if head.returncode:
        head, kind, since = git("write-tree"), "tree ", ()
        need(not head.returncode, "stored packages belong to a commit, and this folder has none")
    changes = git("diff", *since).stdout
    return kind + head.stdout.decode().strip() + (f" with changes {sha256(changes).hexdigest()[:16]}" if changes else "")


def states():
    """Every name that `revision` gives to the files of this checkout. A snapshot of a commit has only its tree."""
    here = revision()
    if " " in here:
        return {here}
    return {here, "tree " + subprocess.run(["git", "rev-parse", "HEAD^{tree}"], cwd=ROOT, capture_output=True, check=True, text=True).stdout.strip()}


class Packages:
    """The packages of the unaltered sources in FOLDER. Each is built and verified once, by the first case that needs it.
    A case gets a copy, because its controls alter files. With STORED an earlier call has built all of them. Then
    this one builds nothing, and each file has to be the one in the list."""

    def __init__(self, data, driver, folder, stored=False):
        self.data, self.driver, self.folder, self.stored = data, driver, folder, stored
        self.cases = {c["source"]: c for row in data["milestones"] for c in row["cases"]}
        self.guard, self.locks, self.rows = threading.Lock(), {}, {}
        self.list = folder / "packages.json"
        if stored:
            need(self.list.is_file(), f"{folder} holds no packages. --build --packages makes them")
            listed = json.loads(self.list.read_text())
            need(listed["commit"] in states(), f"the stored packages were verified at {listed['commit']}, this is {revision()}")
            need(listed["blockGasLimit"] == data["blockGasLimit"], "the stored packages have another block gas limit")
            for key, row in listed["packages"].items():
                package = folder / row["folder"]
                need(content(package) == row["files"], f"the stored package of {key} is not the one that was built")
                need((package / "source.hence").read_text() == joined(ROOT / row["source"]), f"the stored package of {key} has another source")
            self.rows = listed["packages"]

    def get(self, source, clock=None):
        """The row of a package. A caller that needs one that is being built waits for it."""
        key = source if clock is None else f"{source} --clock {clock}"
        with self.guard:
            lock = self.locks.setdefault(key, threading.Lock())
        with lock:
            if key not in self.rows:
                need(not self.stored, f"the stored packages lack {key}")
                linked = [x for path in callees(self.data, self.cases[source]).values()
                          for x in ("--callee", ROOT / path, self.folder / self.get(path, clock)["folder"])]
                limits = "--block-gas-limit", self.data["blockGasLimit"], *(() if clock is None else ("--clock", clock))
                folder = f"{Path(source).stem}-{sha256(key.encode()).hexdigest()[:8]}"
                # Verification must not depend on the directory that produced the package.
                with TemporaryDirectory(dir=self.folder, prefix="built-") as tmp:
                    built = Path(tmp) / "package"
                    said = self.accept(source, built, *limits, *linked, *layout(self.cases[source]))
                    built.rename(self.folder / folder)
                self.rows[key] = dict(source=source, clock=clock, folder=folder, files=content(self.folder / folder), report=said)
            return self.rows[key]

    def accept(self, source, package, *options):
        return accept(self.driver, "build", ROOT / source, package, *options)

    def copy(self, source, clock, target):
        """Copy a package to TARGET. Returns what build has said about it."""
        row = self.get(source, clock)
        shutil.copytree(self.folder / row["folder"], target)
        need(content(target) == row["files"], f"the package of {source} has changed since it was built")
        return row["report"]

    def write(self):
        """Leave the list for the parts."""
        self.list.write_text(json.dumps(dict(commit=revision(), blockGasLimit=self.data["blockGasLimit"], packages=self.rows), indent=1, sort_keys=True) + "\n")

    def digest(self):
        """Parts with other packages show another digest. The stored list names each file and report. Parts that build for
        themselves need the same sources and images only."""
        told = self.list.read_bytes() if self.stored else json.dumps(
            {key: digests(self.folder / row["folder"]) for key, row in self.rows.items()}, sort_keys=True).encode()
        return sha256(told).hexdigest()[:16]


def layout(case):
    """Use the same compiler choices for the initial check, each shard and the gas replay."""
    return (("--apart",) if case.get("apart") else ()) + (() if case.get("estimates", True) else ("--no-estimates",))


class Drafts(Packages):
    """Packages that nobody has verified, for a list of the controls. Of each contract one method is proved, since
    the driver leaves no package without a check. Contracts with upgrades are always checked as a whole."""

    def accept(self, source, package, *options):
        case = self.cases[source]
        if case.keys() & {"upgradeable", "upgrade"}:
            return accept(self.driver, "build", ROOT / source, package, *options)
        self.draft(case, ROOT / source, package, *options)
        hints = json.loads((package / "hints.json").read_text())
        rows = [*hints["methods"], *([dict(hints["receive"], signature="receive()")] if "receive" in hints else [])]
        return dict(constructor=dict(gas=0), methods=[dict(signature=m["signature"], gas=m["gas"]["max"]) for m in rows],
                    callees=[dict(contract=name) for name in callees(self.data, case)])

    def draft(self, case, source, package, *options):
        method = min((m for m in case["methods"] if m != "constructor"), key=lambda m: (len(case["methods"][m]), "()" not in m))
        consent(self.driver, "build", source, package, *options, "--only", method)


def belongs(part, i, whole, apart):
    """Whether check I of a milestone runs in PART, which is (K, N). Each check belongs to exactly one part. With APART those
    that are WHOLE, the complete proofs of long contracts, are the first part, and the others share the rest."""
    if part is None:
        return True
    k, n = part
    if not apart or n == 1:
        return i % n == k - 1
    return k == 1 if whole else i % (n - 1) == k - 2


def run_case(case, data, driver=DRIVER, jobs=JOBS, part=None, start=0, first=False, packages=None, listing=None, apart=False):
    """Run every check of a case, or those that belong to PART of the list. START counts the checks
    of earlier cases. With APART the first part has nothing but the complete proofs of the long contracts. Returns the names of
    all checks and how many of them ran. With FIRST the case is only built, and PART is a part of its paths. PACKAGES has the
    unaltered sources, a single case makes its own. With LISTING the controls are made and printed. Then only those run that
    have this text in their name, or none if it is True."""
    source, limit = ROOT / case["source"], data["blockGasLimit"]
    known = {c["source"]: c for row in data["milestones"] for c in row["cases"]}
    clock = ("--clock", case["clock"]) if "clock" in case else ()
    option = ("--block-gas-limit", limit, *clock)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="core-") as tmp:
        root = Path(tmp)
        others = []
        if packages is None:
            (root / "made").mkdir()
            packages = Packages(data, driver, root / "made")

        def flags(rows):
            return [x for _, src, path in rows for x in ("--callee", src, path)]

        for name, path in callees(data, case).items():
            folder = root / "callees" / name
            packages.copy(path, case.get("clock"), folder)
            others.append((name, ROOT / path, folder))
        linked = (*option, *flags(others))

        if first and part:
            consent(driver, "build", source, root / "built", *linked, *layout(case), "--part", "{}/{}".format(*part))
            return ["the paths"], 1
        package = root / "package"
        said = packages.copy(case["source"], case.get("clock"), package)
        if first:
            # The milestone itself verifies the package again.
            check_report(said, package, case, limit, others)
            if row := case.get("properties"):
                need(prove(ROOT / row["source"], case.get("premises", ()), None, limit), f"{row['source']} is not proved")
            return ["the package"] + ["properties"] * bool(row), 1 + bool(row)

        # Prepare the list of all checks first, then run them in parallel. Every process has to list the
        # same names in the same order, whatever its PART is. So the order may not come from a set.
        controls = [("the package", lambda: check_report(confirm(driver, said, source, package, *linked), package, case, limit, others))]

        # The controls of a long contract that prove only what they change.
        long, short = case.get("long", False), []
        changes, drafts = {}, packages  # what a control does to the code, for the list

        def rejects(name, *args, options=linked, since=False, only=None, **kwargs):
            """With SINCE the source is the original and the code has the same length. ONLY is the method where they differ."""
            first = ("--first", *FAST) if args[0] == "verify" else ()
            if long and (since or only):
                short.append(name)
                first += ("--since", package) if since else ("--only", only)
                kwargs |= dict(short="changed paths") if since else dict(short=only, methods=(only,))
            controls.append((name, partial(reject, driver, name, *args, *options, *first, **kwargs)))

        creation, runtime = (read_hex(package / f"{k}.hex") for k in ("creation", "runtime"))
        need(creation.count(runtime) == 1, "creation code does not contain the runtime exactly once")
        hints = json.loads((package / "hints.json").read_text())
        pushes = filled(hints)
        methods = {row["signature"]: row for row in hints["methods"]}
        if "receive" in hints:
            methods["receive()"] = hints["receive"]
        need(methods.keys() == case["methods"].keys() - {"constructor"}, "hints list different methods")

        # A failing path may end before it selects a method.
        anywhere = (None, *case["methods"])

        def altered(folder, original=package):
            return shutil.copytree(original, root / folder)

        def undeclared(item, changed, folder):
            # A correct package with correct hints for a contract that reverts more often.
            only = ("--only", item["method"]) if long else ()
            (consent if long else accept)(driver, "build", changed, folder, *linked, *layout(case), *only)
            need(read_hex(folder / "runtime.hex") != runtime, f"'{item['name']}' did not change the code")
            (folder / "source.hence").write_text(joined(source))
            reject(driver, item["name"], "verify", source, folder, *linked, "--first", *FAST, *only,
                   reasons={"condition"}, methods=[item["method"]], short=item["method"] if long else "")

        def refused(item, changed, folder):
            reject(driver, item["name"], "build", changed, folder, *linked, *layout(case),
                   reasons=REASONS - {"unsupported", "callee"})
            need(not folder.exists(), f"'{item['name']}' left a package behind")

        for i, item in enumerate(case["edits"]):
            changed, folder = root / f"edit{i}.hence", root / f"edit{i}"
            changed.write_text(edited(joined(source), item))
            if item["expect"] == "stale":
                # Replace the enclosed copy too, so only the bytes disagree with the source.
                altered(folder)
                shutil.copy(changed, folder / "source.hence")
                rejects(item["name"], "verify", changed, folder, reasons=BEHAVIOR, methods=anywhere, only=item.get("method"))
            else:
                if long and item["expect"] == "undeclared":
                    short.append(item["name"])
                controls.append((item["name"], partial(undeclared if item["expect"] == "undeclared" else refused, item, changed, folder)))

        def image(name, new, reasons=BEHAVIOR, methods=anywhere, old=runtime, goal="", step=None, spare=0):
            """Install NEW instead of OLD, a part of the creation code, and expect a rejection. Each method
            claims SPARE more gas, so that the price of the new code does not hide what else is wrong with it."""
            need(new != old and len(new) == len(old), f"'{name}' does not alter the code in place")
            places = [i for i, (a, b) in enumerate(zip(old, new)) if a != b]
            changes[name] = f"{len(places)} bytes of the {'runtime' if old is runtime else 'creation code'} from {places[0]} to {places[-1]}"
            folder = altered(name.replace(" ", "-"))
            write_image(folder, creation=creation.replace(old, new),
                        runtime=new if old is runtime else runtime, spare=spare)
            # The constructor comes first anyway, and --since leaves it out.
            rejects(name, "verify", source, folder, reasons=reasons, methods=methods, goal=goal, step=step, since=old is runtime)

        # The creation code of other contracts at the end is not code of this one.
        others_code = [read_hex(path / "creation.hex") for name, _, path in others if name in case.get("creates", {})]
        own = min((at for code in others_code if (at := runtime.find(code)) >= 0), default=len(runtime))
        for before, after in case["opcodes"]:
            # The checker follows no call after a write to transient storage, except for the lock, and then it names the write.
            # If the write goes to the lock itself, the call comes while the lock is open or has an unknown value.
            also = {"unsupported"} if after == "TSTORE" else set()
            image(f"{before} replaced by {after}", swap(runtime[:own], before, after) + runtime[own:], reasons=BEHAVIOR | {"layout"} | also,
                  step=("a call after a write to transient storage", *(["a call while other methods are open"]
                        if after == "TSTORE" and overwritten(runtime[:own], hints.get("lock")) else [])))
        # The verified theorem says of every contract that this one creates that its constructor calls
        # nobody (`Package.Checked.kids`). So only code without any call may run it with an open lock.
        proved = case.get("creates", {}).keys() <= {row["contract"] for row in said["callees"]}
        calls = not proved or any(runtime[pc] in CALLS for pc in instructions(runtime[:own]))
        for name, code in unlocked(runtime, hints["lock"], calls).items() if "lock" in hints else ():
            # The checker follows no external call while the lock is open, and says so. The write to the lock
            # also shows that the call is not static, and only then it follows a creation.
            image(name, code, reasons={"condition", "unsupported"},
                  step=("a call while other methods are open", *(["a creation in a static call"] if case.get("creates") else [])))
        for name, code in upgrading(runtime, hints).items():
            # These two use places that the running version does not have, and the checker has to say this.
            outside = name in ("the migration can run twice", "the migration writes a slot that no field has")
            image(name, code, spare=10_000, **dict(reasons={"layout"}, methods=[hints["move"]["method"]], goal="outside the layout")
                  if outside else dict(reasons={"condition"}))
        image("runtime only stops", whole(runtime, STOP, pushes), reasons={"condition"})
        for word, body in ("reverts", REVERT), ("is invalid", INVALID):
            image(f"runtime only {word}", whole(runtime, body, pushes))
            image(f"constructor {word}", patch(creation, 0, body), methods=["constructor"], old=creation)
            for name, row in methods.items():
                image(f"{name} {word}", patch(runtime, row["entry"], body, pushes), methods=[name])
            for name, method in case.get("creates", {}).items():
                folder, = (path for contract, _, path in others if contract == name)
                child, code = (read_hex(folder / f"{k}.hex") for k in ("creation", "runtime"))
                need(runtime.count(child) == 1, f"the runtime does not contain the creation code of {name} exactly once")
                there = filled(json.loads((folder / "hints.json").read_text()))
                image(f"created {name} {word}", runtime.replace(child, child.replace(code, whole(code, body, there))),
                      methods=[method])
        inputs = [row["inputs"] for row in json.loads((package / "abi.json").read_text()) if row["type"] == "constructor"]
        # A single string that lies inside of the bytes shows that there are enough of them.
        if any(inputs) and [row["type"] for row in inputs[0]] != ["string"]:
            head = hints["creation"]["runtimeOffset"]
            need(creation[:head].count(ENOUGH) == 1, "the constructor does not compare its size with the least one exactly once")
            image("constructor takes any number of bytes", creation[:head].replace(ENOUGH, NEVER) + creation[head:],
                  reasons={"condition"}, methods=["constructor"], old=creation)
        calling = [name for name, kinds in case["methods"].items() if "external-call" in kinds]
        if calling:
            # Several calls can share one jump.
            images = [unchecked(runtime, row["pc"], hints["fail"]) for row in hints["calls"]]
            images = list(dict.fromkeys(code for code in images if code))
            # The hand-over to the next version has its own controls.
            need(images or hints.get("version"), "found no check of an external call in the runtime")
            for i, code in enumerate(images, 1):
                image(f"failed call {i} is ignored", code, methods=calling)
        for name in (x for x in case["gasFloor"] if x != "comment"):
            folder = altered(f"gas-{name}")
            lower_gas(folder, name, case["gasFloor"][name] - 1)
            rejects(f"{name} claims too little gas", "verify", source, folder, reasons={"gas"}, methods=[name], since=True)
        rows = {"constructor": said["constructor"]["gas"], **{r["signature"]: r["gas"] for r in said["methods"]}}
        # A transaction pays 21,000 before the code runs, so a limit equal to the bound is still too low.
        most = max(rows.values())
        rejects("gas limit below a stated bound", "verify", source, package, reasons={"gas"},
                methods=[k for k, v in rows.items() if v == most],
                options=("--block-gas-limit", most, *clock, *flags(others)))

        folder = altered("runtime-only")
        write_image(folder, runtime=runtime + STOP)
        rejects("runtime differs from the installed code", "verify", source, folder, reasons={"bytes", "condition"})
        folder = altered("no-hints")
        (folder / "hints.json").write_text("{}\n")
        rejects("missing hints", "verify", source, folder)
        folder = altered("interface")
        entry = {"type": "function", "name": "undeclared", "inputs": [], "outputs": [], "stateMutability": "view"}
        (folder / "abi.json").write_text(json.dumps([*json.loads((folder / "abi.json").read_text()), entry]))
        rejects("abi.json lists another function", "verify", source, folder, reasons={"bytes"})

        for i, (name, src, path) in enumerate(others):
            def replaced(*row):
                return (*option, *flags([*others[:i], *row, *others[i + 1:]]))

            rejects(f"callee {name} is missing", "verify", source, package, options=replaced(), reasons={"callee"})
            folder, code = altered(f"callee-{name}-reverts", path), read_hex(path / "runtime.hex")
            new = whole(code, REVERT, filled(json.loads((path / "hints.json").read_text())))
            write_image(folder, runtime=new, creation=read_hex(path / "creation.hex").replace(code, new))
            rejects(f"callee {name} reverts", "verify", source, package,
                    options=replaced((name, src, folder)), reasons={"callee"})
            item = next(e for e in known[str(src.relative_to(ROOT))]["edits"] if e["expect"] == "stale")
            folder, changed = altered(f"callee-{name}-differs", path), root / f"callee-{name}.hence"
            changed.write_text(edited(joined(src), item))
            shutil.copy(changed, folder / "source.hence")
            rejects(f"callee {name} differs from its source", "verify", source, package,
                    options=replaced((name, changed, folder)), reasons={"callee"})

        def variant(i, row):
            """Checks of another package of the same source. The package is built for the first of them."""
            name, folder = ", ".join(f"{k} {v}" for k, v in row.items()), root / f"variant{i}"

            @once
            def made():
                # Only build knows the option. The package has to say the rest.
                said = accept(driver, "build", source, folder, *linked, *layout(case), *(x for k, v in row.items() for x in (f"--{k}", v)))
                need((folder / "library").exists() == ("library" in row), f"{name} has the wrong files")
                return said, read_hex(folder / "runtime.hex")

            def honest():
                said, code = made()
                need(code not in [runtime, *(other()[1] for other in builds[:i - 1])], f"{name} did not change the code")
                report = confirm(driver, said, source, folder, *linked, what=f"reports for {name}")
                check_report(report, folder, case, limit, others)
                need("library" not in row or [int(x["address"], 16) for x in report["libraries"]] == [int(row["library"], 16)],
                     f"{name} is bound to another address")

            def bad(word, change, **kwargs):
                """A copy of the package after CHANGE, which may return another source."""
                def check():
                    made()
                    copy = altered(f"variant{i}-{word}".replace(" ", "-"), folder)
                    reject(driver, word, "verify", change(copy) or source, copy, *linked, "--first", *FAST, **kwargs)
                return word, check

            def stale(copy):
                changed = root / f"variant{i}.hence"
                changed.write_text(edited(joined(source), item))
                shutil.copy(changed, copy / "source.hence")
                return changed

            def elsewhere(copy):
                hints = json.loads((copy / "hints.json").read_text())
                hints["placement"]["address"] = f"{int(row['library'], 16) ^ 1:#042x}"
                (copy / "hints.json").write_text(json.dumps(hints))

            def ignored():
                code, hints = made()[1], json.loads((folder / "hints.json").read_text())
                images = [unchecked(code, call["pc"], hints["fail"]) for call in hints["calls"]]
                images = list(dict.fromkeys(x for x in images if x))
                need(images, "found no check of a library call in the runtime")
                for j, new in enumerate(images, 1):
                    bad(f"failed library call {j} is ignored", lambda copy: write_image(
                        copy, runtime=new, creation=read_hex(copy / "creation.hex").replace(code, new)),
                        reasons=BEHAVIOR, methods=anywhere)[1]()

            def shared(word, change):
                """Another library. The open condition has to be in its code, and the rejection names it."""
                def check():
                    made()
                    own = json.loads((folder / "library/hints.json").read_text())
                    bad(word, lambda copy: write_library(copy, change(read_hex(copy / "library/runtime.hex"))),
                        reasons={"callee"}, methods=[r["signature"] for r in own["methods"]], contract=own["name"])[1]()
                return word, check

            item = next(e for e in case["edits"] if e["expect"] == "stale")
            builds.append(made)
            controls.extend([(f"the package, {name}", honest), bad(f"{item['name']}, {name}", stale, reasons=BEHAVIOR, methods=anywhere)])
            if "library" in row:
                for word, body in ("stops", STOP), ("reverts", REVERT), ("is invalid", INVALID):
                    controls.append(shared(f"library {word}", partial(whole, body=body)))
                controls.extend([
                    shared("library subtracts instead of adding", lambda code: swap(code, "ADD", "SUB")),
                    bad("library at another address", elsewhere),
                    bad("library is missing", lambda copy: shutil.rmtree(copy / "library"), reasons=FOUND | {"callee"}),
                    ("failed library calls are ignored", ignored)])
            return f" of the package, {name}", made, folder

        builds, packages = [], [("", lambda: None, None), (" of the package", lambda: None, package)]
        for i, row in enumerate(case.get("variants", ()), 1):
            packages.append(variant(i, row))

        if row := case.get("properties"):
            path = ROOT / row["source"]

            def proved(made, one):
                made()
                need(prove(path, case.get("premises", ()), one, limit), f"{row['source']} is not proved")

            controls.extend((f"properties{name}", partial(proved, *x)) for name, *x in packages)
            claims, text = path.read_text(), joined(source)
            for i, item in enumerate(row["false"]):
                controls.append((item["name"], partial(disprove, item["name"], root / f"claim{i}", text, edited(claims, item))))
            for i, item in enumerate(e for e in case["edits"] if e["name"] in row["broken"]):
                name = f"property after '{item['name']}'"
                controls.append((name, partial(disprove, name, root / f"broken{i}", edited(text, item), claims)))

        names = [name for name, _ in controls]
        need(len(set(names)) == len(names), "two checks have the same name")
        if listing:
            for i, item in enumerate(case["edits"]):
                # A control that runs compiles its contract itself.
                if item["expect"] == "undeclared" and listing is True:
                    folder = root / "draft"
                    drafts.draft(case, root / f"edit{i}.hence", folder, *linked)
                    code = read_hex(folder / "runtime.hex")
                    need(code != runtime, f"'{item['name']}' did not change the code")
                    changes[item["name"]] = f"another contract with {len(code)} instead of {len(runtime)} bytes"
                    shutil.rmtree(folder)
            for i, name in enumerate(names, start + 1):
                print(f"{i:4}  {'short' if name in short else 'full '}  {name}{'  | ' if name in changes else ''}{changes.get(name, '')}", flush=True)
            print(f"{case['source']}: {len(names)} checks, {len(short)} of them in the short way\n", end="", flush=True)
            chosen = [x for x in controls[1:] if listing is not True and listing in x[0]]

            def timed(name, check):
                since = time.monotonic()
                check()
                print(f"{time.monotonic() - since:.0f} s for '{name}'\n", end="", flush=True)

            parallel([partial(timed, *x) for x in chosen], jobs)
            return names, len(chosen)
        if long:
            print(f"{case['source']} is a long contract: {len(short)} of {len(names)} checks prove only what they change. "
                  f"All others run in full: {', '.join(x for x in names if x not in short)}\n", end="", flush=True)
        chosen = [x for i, (name, x) in enumerate(controls, start) if belongs(part, i, long and name == controls[0][0], apart)]
        parallel(chosen, jobs)
        return names, len(chosen)


def run(data, *, only=None, ready_only=False, driver=DRIVER, jobs=JOBS, part=None, first=False, packages=None, build=False,
        listing=None, without=()):
    unknown = {only, *without} - {None, *(row["id"] for row in data["milestones"])}
    need(not unknown, f"unknown milestone {', '.join(sorted(unknown))}")
    rows = [row for row in data["milestones"] if only in (None, row["id"]) and row["id"] not in without]
    for name in without:
        print(f"Left out: milestone {name}. A release checks it with --milestone {name}", flush=True)
    pending = [row["id"] for row in rows if not row["ready"]]
    if pending:
        print("Pending milestones  " + ", ".join(pending), flush=True)
        need(ready_only or first or listing, "the Core gate stays closed while a milestone is pending")
    (ROOT / ".work").mkdir(exist_ok=True)
    if build:
        packages.mkdir(parents=True, exist_ok=True)
        need(not any(packages.iterdir()), f"{packages} is not empty")
        made = Packages(data, driver, packages)
        parallel([partial(made.get, case["source"], case.get("clock")) for row in rows for case in row["cases"]], jobs)
        made.write()
        print(f"Packages of {only}: {len(made.rows)} built and verified, digest {Packages(data, driver, packages, True).digest()}. "
              "They decide about no milestone.", flush=True)
        return
    if listing:
        with TemporaryDirectory(dir=ROOT / ".work", prefix="core-") as tmp:
            drafts, count, ran = Drafts(data, driver, Path(tmp)), 0, 0
            for case in rows[0]["cases"]:
                names, more = run_case(case, data, driver, jobs, None, count, False, drafts, listing)
                count, ran = count + len(names), ran + more
        need(ran or listing is True, f"no control of {only} has '{listing}' in its name")
        print(f"{only} has {count} checks. {ran or 'None'} of them ran. This decides about no milestone.", flush=True)
        return
    with TemporaryDirectory(dir=ROOT / ".work", prefix="core-") as tmp:
        run_rows(rows, data, Packages(data, driver, packages or Path(tmp), packages is not None), driver, jobs, part, first)


def run_rows(rows, data, packages, driver, jobs, part, first):
    if first:
        def one(row, case):
            start = time.monotonic()
            names, _ = run_case(case, data, driver, 1, part, 0, True, packages)
            said = "Nothing is open in part {}/{} of the paths of".format(*part) if part else "Verified"
            also = " and its properties" if "properties" in names else ""
            print(f"{said} {case['source']}{also}, milestone {row['id']}, {time.monotonic() - start:.0f} s", flush=True)

        ready = [(row, case) for row in rows if row["ready"] for case in row["cases"]]
        cases, left = ([x for x in ready if x[1].get("long", False) == long] for long in (bool(part), not part))
        need(cases, "no ready milestone has a long contract, so there are no parts")
        parallel([partial(one, *x) for x in cases], jobs)
        print(f"{len(cases)} sources, without the controls. This decides about no milestone.", flush=True)
        for row, case in () if part else left:
            print(f"Left out: {case['source']}, a long contract. Check it with --first --part K/N", flush=True)
        return
    for row in rows:
        listed, ran = [], 0
        apart = any(case.get("long", False) for case in row["cases"])
        for case in row["cases"] if row["ready"] else ():
            print(f"Milestone {row['id']}  {case['source']}", flush=True)
            names, count = run_case(case, data, driver, jobs, part, len(listed), False, packages, apart=apart)
            listed, ran = listed + [[case["source"], name] for name in names], ran + count
            if part is None:
                print(f"Passed {row['id']}  {case['source']}", flush=True)
        if part is not None:
            # Parts belong together only if they divide the same list, for the same packages.
            digest = sha256(json.dumps([listed, packages.digest()]).encode()).hexdigest()[:16]
            print(f"Part {part[0]}/{part[1]} of {row['id']}: {ran} of {len(listed)} checks succeeded, list {digest}. "
                  + (f"Packages {packages.digest()}. " if packages.stored else "Packages built by this part. ")
                  + "Only all parts together decide about the milestone.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--ready", action="store_true", help="run ready milestones only, not a release check")
    mode.add_argument("--first", action="store_true", help="only build and verify the unaltered sources of the ready milestones")
    mode.add_argument("--check", action="store_true", help="validate the manifest without running the engine")
    mode.add_argument("--milestone", metavar="ID", help="require one milestone to be ready and to pass")
    parser.add_argument("--jobs", type=int, default=JOBS, metavar="N",
                        help="controls to run at the same time (default: %(default)s)")
    parser.add_argument("--part", metavar="K/N",
                        help="with --milestone: run every N-th check, from the K-th on. If the milestone has a long contract, part 1 has only its "
                             "complete proof and the others share the rest. A milestone needs all parts, from the same commit. "
                             "With --first: check a part of the paths of the long contracts, N from 2 to 10")
    parser.add_argument("--without", metavar="ID", action="append", default=[], help="with --first: leave out this milestone")
    parser.add_argument("--packages", metavar="DIR", type=Path,
                        help="with --part: take the packages of the unaltered sources from DIR. With --build: make them there")
    parser.add_argument("--build", action="store_true",
                        help="with --milestone and --packages: only build and verify the packages, once for all parts")
    parser.add_argument("--hours", type=int, choices=range(1, 6), default=3,
                        help="limit for each command of the driver (default: %(default)s). A job on GitHub ends after six")
    parser.add_argument("--list", action="store_const", const=True,
                        help="with --milestone: make its controls and print what they alter, but run none, also if it is not ready")
    parser.add_argument("--try", dest="list", metavar="TEXT", help="like --list, and run the controls with TEXT in their name")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.list and (not args.milestone or args.build or args.packages or args.part):
        parser.error("--list and --try need --milestone and nothing else")
    if (args.build and not args.packages or args.packages and not (args.milestone and args.build != (args.part is not None))):
        parser.error("--packages needs --milestone and either --build or --part, and --build needs --packages")
    if args.without and not args.first:
        parser.error("--without belongs to --first. All other checks need every milestone")
    part = None
    if args.part is not None:
        found = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", args.part)
        part = tuple(map(int, found.groups())) if found else (1, 0)
        if part[0] > part[1] or not (args.milestone or args.first and 2 <= part[1] <= 10):
            parser.error("--part takes K/N with K from 1 to N, and needs --milestone or --first")
    global TIMEOUT
    TIMEOUT = args.hours * 3600
    try:
        data = load()
        if not args.check:
            core_solvers.find()
            run(data, only=args.milestone, ready_only=args.ready, jobs=args.jobs, part=part, first=args.first,
                packages=args.packages and args.packages.resolve(), build=args.build, listing=args.list, without=args.without)
    except (Failure, OSError, KeyError, TypeError, ValueError) as exc:
        raise SystemExit(f"core suite: {type(exc).__name__}: {exc}") from exc


if __name__ == "__main__":
    main()
