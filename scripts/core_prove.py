"""Hand a draft to the checker and say in a few lines what is left. Used by `hence import --prove`.

The comparison helps the proof twice. It knows a creation and a call of each method that succeed, which the package shows.
And it knows where in the code its calls ended: for an open path there is a call that takes it, or none did."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time

from core_compare import HOW, OTHERS, PEOPLE, FIELD, Names, asked, blocks, encode, limit, parts, BITS, SHORT
from core_simulate import ROOT
import core_solvers
from backend.core.evm import selector

STEPS = 40
SEARCH = 40     # seconds for the loops of one method


def flat(types, args):
    """The arguments as the checker numbers them, or None for a type that it has no number for."""
    if any(parts(t) or t["type"] == "tuple" for t in types):
        return None
    return [int.from_bytes(v, "big")+sum(256**k for k in range(len(v))) if isinstance(v, bytes) else v for v in args]


def partner(c, call, seen):
    """The other contracts of a call: each address answers the same, one word for each method."""
    names, words = {selector(m["signature"]): m["signature"] for m in asked(c.spec)}, {}
    called = [x for x in seen.calls if not 0 < x.to < 0x20]
    for x in called:
        head = int.from_bytes(x.data[:4], "big")
        if x.to in OTHERS and x.data:
            if head not in names or call.answers.get((x.to, head | HOW), 0):
                return None
            words.setdefault(head, call.answers.get((x.to, head), 0))
    if not called:
        return call.but(answers={}), None
    first = next(iter(words.values()), 0)
    return call.but(answers={(who, h | i << 32): w for h, w in words.items() for who in OTHERS for i in range(4)}), \
        {"answer": first, "replies": [{"method": names[h], "answer": w} for h, w in words.items() if w != first],
         "at": sorted({x.to for x in called}), "later": None, "callsBack": None}


def follow(c, origin, calls):
    """Repeat calls on a new contract. Gives them in the form of `examples` in hints.json, or None if one fails or cannot be said."""
    b, (args, answers, began) = c.b, origin
    inputs = next((e["inputs"] for e in c.build["abi"] if e["type"] == "constructor"), [])
    given = flat(inputs, args)
    b.tell(answers)
    if given is None or not b.deploy(next(iter(PEOPLE)), encode(inputs, args)).ok:
        return None
    start, out = b.node.now, []
    creation = {"arguments": given, "value": 0, "time": start, "sender": next(iter(PEOPLE))}
    try:
        for call, now in calls:
            b.node.now = start+now-began
            b.tell(call.answers)
            told = flat(call.entry["inputs"], call.args)
            if call.sloppy() or told is None or not (found := partner(c, call, b.call(call.sender, call.data(), call.value))):
                return None
            call, others = found
            b.tell(call.answers)
            seen = b.call(call.sender, call.data(), call.value)
            if not seen.ok:
                return None
            b.keep(seen)
            out.append({"method": "receive()" if call.entry["type"] == "raw" else call.entry["signature"], "arguments": told, "value": call.value,
                        "time": b.node.now, "sender": call.sender, "others": others})
        return creation, out
    finally:
        b.node.now = start


def examples(c):
    """A creation and for each method a short history that ends with its success."""
    out, first = {}, follow(c, c.origin, [])
    for name, (origin, path, last) in c.ways.items():
        if not (name in c.methods or name == "(no calldata)" and c.spec.get("receive")):
            continue
        best, calls = follow(c, origin, [*path, last]), [*path, last]
        for i in reversed(range(min(len(path), STEPS))) if best else ():
            fewer = calls[:i]+calls[i+1:]
            if shorter := follow(c, origin, fewer):
                best, calls = shorter, fewer
        if best:
            creation, done = best
            call = done.pop()
            out[call.pop("method")] = {**call, "creation": creation, "inside": False, "after": done}
    return {"example": first and first[0], "examples": out}


def finished(*command, seconds, python=sys.executable, given=""):
    """The end of a program, or None after SECONDS. Its children end with it."""
    p = subprocess.Popen([python, "-B", *map(str, command)], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, start_new_session=True)
    try:
        out, err = p.communicate(given, timeout=seconds)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None


class Late(Exception):
    pass


@contextmanager
def within(seconds):
    """Raises Late if what is inside takes longer."""
    def stop(*_):
        raise Late(f"takes longer than {seconds} s")
    before = signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, seconds, 1)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, before)


def rounds(work, spec, jobs):
    """What the loops of these methods keep, and the loops for which nothing was found. A loop that link.json describes is left
    alone. The answer stays in WORK/loops.json until the code or the method changes."""
    lifted, link = (json.loads((work/n).read_text()) for n in ("lift.json", "link.json"))
    given = {x["pc"] for x in link.get("cuts", [])}
    methods = {m["signature"]: m for m in spec["methods"]}
    wanted = sorted({h["method"] for h in lifted["heads"] if h["pc"] not in given and h["method"] in methods})
    store = work/"loops.json"
    known = json.loads(store.read_text()) if store.exists() else {}
    key = {n: hashlib.sha256(json.dumps([lifted["runtime"]["sha256"], methods[n]["inputs"], bare(methods[n]["body"])]).encode()).hexdigest() for n in wanted}

    def search(n):
        done = finished("scripts/core_rounds.py", work.resolve(), seconds=SEARCH, python=core_solvers.find(), given=json.dumps(methods[n]))
        if done and not done[0]:
            return json.loads(done[1])
        return {"cuts": [], "loops": [], "missing": [[None, (done[2].strip().splitlines() or ["no answer"])[-1] if done else f"no answer after {SEARCH} s"]]}
    if left := [n for n in wanted if known.get(n, {}).get("key") != key[n]]:
        with ThreadPoolExecutor(jobs) as pool:
            known |= {n: {"key": key[n]} | x for n, x in zip(left, pool.map(search, left))}
        store.write_text(json.dumps(known, indent=1)+"\n")
    return ({k: [x for n in wanted for x in known[n][k]] for k in ("cuts", "loops")},
            [{"method": n, "pc": pc, "why": why} for n in wanted for pc, why in known[n]["missing"]])


def bare(x):
    """A body without the numbers of its lines."""
    if isinstance(x, dict):
        return {k: bare(v) for k, v in x.items() if k != "line"}
    return [bare(v) for v in x] if isinstance(x, list) else x


def linked(work, file, shown):
    """Write WORK/package. Gives what is wrong, if anything is."""
    package = work/"package"
    code, _, err = finished("-m", "backend.lift", "link", work.resolve(), file.resolve(), "-o", package.resolve(), seconds=120) or (1, "", "no end after 120 s")
    if code:
        return err.strip().splitlines()[-1]
    hints = json.loads((package/"hints.json").read_text())
    if new := shown.get("cuts"):
        lifted = json.loads((work/"lift.json").read_text())
        hints["followed"] = not lifted["problems"] and {h["pc"] for h in lifted["heads"]} <= {x["pc"] for x in hints["cuts"]+new}
    (package/"hints.json").write_text(json.dumps(hints | {k: hints[k]+v if isinstance(v, list) else v for k, v in shown.items() if v}, indent=1)+"\n")


def checked(work, file, a, *more):
    """The answer of `hence verify`."""
    done = finished("scripts/core.py", "verify", file.resolve(), (work/"package").resolve(), "--json", *more, seconds=a.seconds)
    if done is None:
        return {"status": "time", "why": f"no answer after {a.seconds} s"}
    try:
        return json.loads(done[1])
    except ValueError:
        return {"status": "failed", "why": (done[2] or done[1]).strip()[-300:]}


def proof(work, file, lines, good, complete, shown, c, a):
    """What the checker says. A COMPLETE draft is proved as a whole, otherwise the methods GOOD one by one. LINES are the draft without
    the methods that nobody can read."""
    lifted, link = (json.loads((work/n).read_text()) for n in ("lift.json", "link.json"))
    found, missing = rounds(work, c.spec | {"methods": [m for m in c.spec["methods"] if m["signature"] in good]}, a.jobs)
    known = {x["pc"] for x in found["cuts"]+link.get("cuts", [])}
    stuck = {x["method"]: f"the lifter stops at pc {x['pc']}: {x['why']}" for x in lifted["problems"]}
    stuck |= {h["method"]: f"nobody has said what the loop at pc {h['pc']} keeps" for h in lifted["heads"] if h["pc"] not in known}
    if complete and not stuck:
        out = prove(work, file, shown | found, c, a)
    else:
        out = prove_some(work, lines, [n for n in good if n not in stuck], found, c, a)
        out["open"] = out.get("open", [])+[{"method": n, "path": "", "goal": stuck[n]} for n in good if n in stuck]
    return out | ({"loops": missing} if missing else {})


def prove(work, file, shown, c, a):
    """What the checker says about a complete draft."""
    began = time.time()
    if why := linked(work, file, shown):
        return {"status": "not linked", "why": why}
    said = checked(work, file, a, "--jobs", a.jobs)
    out = {"status": said["status"], "seconds": round(time.time()-began, 1)} | ({"why": said["why"]} if "why" in said else {})
    if said["status"] == "verified":
        return out | ({"uncalled": said["uncalled"]} if said.get("uncalled") else {})
    return out | ({"reason": said["reason"], "open": explained(said["open"], c)} if "open" in said else {})


def prove_some(work, lines, good, found, c, a):
    """The proofs of the methods GOOD while others are still open. A method that is proved is proved again only after a change.
    The certificate needs all of them and the constructor, so none is written."""
    began, folder = time.time(), work/"partial"
    folder.mkdir(exist_ok=True)
    lifted = json.loads((work/"lift.json").read_text())
    (folder/"lift.json").write_text(json.dumps(lifted | {"methods": [m for m in lifted["methods"] if m["signature"] in good]}))
    for name in ("runtime.hex", "creation.hex", "link.json"):
        (folder/name).write_text((work/name).read_text())
    spec, lines = c.spec | {"methods": [m for m in c.spec["methods"] if m["signature"] in good]}, list(lines)
    for first, last in list(blocks(lines)):
        if any(first < m["line"] <= last for m in c.spec["methods"] if m["signature"] not in good) or re.match(r"\s*receive\b", lines[first]):
            lines[first:last] = [""]*(last-first)
    # Fields that only the open methods use may have no place yet.
    used = json.dumps([m["body"] for m in spec["methods"]]+[spec["constructor"], spec["invariants"]])
    for first, last in list(blocks(lines, FIELD)):
        name = re.match(r"\s*(state|relation|entity)\s+(\w+)", lines[first])
        if name and "," not in lines[first].partition(":")[0].partition("(")[0] and f'"{name[2]}"' not in used and f'"{name[2]}.' not in used:
            lines[first:last] = [""]*(last-first)
    file = folder/f"{spec['name']}.hence"
    file.write_text("\n".join(lines))
    # Each check walks through one method. What nobody knows about the loops of the others does not matter.
    if why := linked(folder, file, found | {"followed": True}):
        return {"status": "not linked", "why": why}
    methods = list(blocks(lines))
    rest = [x for i, x in enumerate(lines) if x.strip() and not any(a <= i < b for a, b in methods)]
    own = {m["signature"]: "\n".join(next(lines[a:b] for a, b in methods if a < m["line"] <= b)) for m in spec["methods"]}
    key = lambda n: hashlib.sha256("\n".join([lifted["runtime"]["sha256"], (work/"link.json").read_text(), *rest, own[n]]).encode()).hexdigest()
    store = work/"proved.json"
    known = json.loads(store.read_text()) if store.exists() else {}
    left = [n for n in good if known.get(n) != key(n)]
    with ThreadPoolExecutor(a.jobs) as pool:
        said = dict(zip(left, pool.map(lambda n: checked(folder, file, a, "--jobs", 1, "--only", n), left)))
    known |= {n: key(n) for n, x in said.items() if x["status"] == "partial"}
    store.write_text(json.dumps(known, indent=1)+"\n")
    rows = [r for n, x in said.items() for r in x.get("open", [{"method": n, "goal": x["why"]}] if "why" in x else [])]
    return {"status": "partial", "seconds": round(time.time()-began, 1), "proved": [n for n in good if known.get(n) == key(n)], "open": explained(rows, c)}


def brief(goal):
    """The goal without the facts behind it."""
    lines = goal.splitlines()
    end = next((i for i, x in enumerate(lines) if i and re.match(r"\(a quantified|\S+( \S+)* : ", x)), len(lines))
    return " ".join(x.strip() for x in lines[:end])[:300]


def oversized(goal, spec, method):
    """Whether the counterexample in the text has an argument that is too large for its type."""
    m = next((m for m in spec["methods"] if m["signature"] == method), {"inputs": []})
    given = dict(re.findall(r"«?([\w.]+)»? = (\d+(?:\^\d+)?(?:-1)?)(?=[,\s]|$)", goal.partition("is false for ")[2]))
    number = lambda x: (lambda a, b, less: int(a)**int(b or 1)-bool(less))(*re.fullmatch(r"(\d+)(?:\^(\d+))?(-1)?", x).groups())
    return any(s["name"] in given and number(given[s["name"]]) >= limit(s["abi"]) for s in m["inputs"])


def explained(rows, c):
    """One entry for each method and goal, with a call that takes this path if the comparison made one. What the language cannot say
    is one entry for all methods, since nobody can do anything about it in the draft."""
    groups, out, beyond_words = defaultdict(list), [], defaultdict(dict)
    for r in rows:
        groups[r.get("method"), r["goal"]].append(r)
    for (method, goal), same in groups.items():
        r, names = same[0], Names(c.build, c.spec, c.b.at)
        entry = {"method": method, "path": ", ".join(dict.fromkeys(x["path"] for x in same if x.get("path"))), "goal": brief(goal)}
        entry |= {k: r[k] for k in ("line", "hint", "example", "invariants") if r.get(k)}
        ends = [c.ends[method, x["pc"]] for x in same if (method, x.get("pc")) in c.ends]
        # Old compilers accept more than the language can describe. Such a request goes on in the code, where the specification reverts without
        # a reason: it succeeds, or it reverts later with a reason of its own.
        beyond = not ends and re.search(r"EVM\.(slice|write).*= \[\]\s*$", brief(goal))
        sloppy = (SHORT if re.search(r"^\d+ ≤ size", goal) else
                  BITS if oversized(goal, c.spec, method) or beyond and method in c.loose.get(BITS, ()) else None)
        if sloppy:
            beyond_words[sloppy][method] = True
            continue
        if "of the loop" in entry["path"]:
            entry["so"] = (f"Lean does not prove this about the loop at pc {r.get('pc')}. The search found it by running the code, see loops.json. "
                           "Copy the entry of this loop from there into cuts and loops of link.json, and change what it keeps")
        elif ends:
            call, seen, before, wrong = ends[0]
            entry["taken by"] = {"call": c.shown(names, call, seen), "state": c.around(names, before, seen)}
            entry["so"] = (f"the bytes accept {call.sloppy()}, and no specification can say that yet" if call.sloppy() else
                           "the draft and the bytes differ on this path, see differences" if wrong else
                           "the draft and the bytes agree on this call, so a fact is missing in the proof, or an invariant in the draft")
        elif method in c.done and r.get("pc"):
            entry["so"] = f"none of {sum(c.done[method].values())} calls ended there. If it is impossible, an invariant may be missing in the draft"
        out.append(entry)
    return out+[{"method": ", ".join(names_), "path": "", "goal": f"the bytes accept {what}",
                 "so": "no specification can say that yet. Another cause may be hidden behind this one"} for what, names_ in beyond_words.items()]
