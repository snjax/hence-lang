"""Hand a draft to the checker and say in a few lines what is left. Used by `hence import --prove`.

The comparison helps the proof twice. It knows a creation and a call of each method that succeed, which the package shows.
And it knows where in the code its calls ended: for an open path there is a call that takes it, or none did."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time

from core_compare import HOW, OTHERS, PEOPLE, FIELD, Names, asked, blocks, encode, parts
from core_simulate import ROOT
from backend.core.evm import selector

STEPS = 40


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


def finished(*command, seconds):
    """The end of a program, or None after SECONDS. Its children end with it."""
    p = subprocess.Popen([sys.executable, "-B", *map(str, command)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, err = p.communicate(timeout=seconds)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None


def linked(work, file, shown):
    """Write WORK/package. Gives what is wrong, if anything is."""
    package = work/"package"
    code, _, err = finished("-m", "backend.lift", "link", work.resolve(), file.resolve(), "-o", package.resolve(), seconds=120) or (1, "", "no end after 120 s")
    if code:
        return err.strip().splitlines()[-1]
    hints = json.loads((package/"hints.json").read_text())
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


def prove_some(work, text, good, c, a):
    """The proofs of the methods GOOD while others are still open. TEXT has only these. A method that is proved is proved again
    only after a change. The certificate needs all of them and the constructor, so none is written."""
    began, folder = time.time(), work/"partial"
    folder.mkdir(exist_ok=True)
    lifted = json.loads((work/"lift.json").read_text())
    (folder/"lift.json").write_text(json.dumps(lifted | {"methods": [m for m in lifted["methods"] if m["signature"] in good]}))
    for name in ("runtime.hex", "creation.hex", "link.json"):
        (folder/name).write_text((work/name).read_text())
    # Fields that only the open methods use may have no place yet.
    lines = text.split("\n")
    used = json.dumps([m["body"] for m in c.spec["methods"] if m["signature"] in good]+[c.spec["constructor"], c.spec["invariants"]])
    for first, last in list(blocks(lines, FIELD)):
        name = re.match(r"\s*(state|relation|entity)\s+(\w+)", lines[first])
        if name and "," not in lines[first].partition(":")[0].partition("(")[0] and f'"{name[2]}"' not in used and f'"{name[2]}.' not in used:
            lines[first:last] = [""]*(last-first)
    text = "\n".join(lines)
    file = folder/f"{c.spec['name']}.hence"
    file.write_text(text)
    # The checker walks through the whole code before it chooses the paths of a method. It has to stop at the loops of the others.
    heads = {h["pc"]: h for h in lifted["heads"] if h["method"] not in good}
    if why := linked(folder, file, {"cuts": [{**{k: h[k] for k in ("id", "pc", "kind", "method", "depth", "vars")}, "clobbers": [], "stores": [], "logs": True, "stack": []}
                                             for h in heads.values()],
                                    "loops": [{"cut": h["id"], "invariant": [], "measure": 0, "bound": 0} for h in heads.values()]}):
        return {"status": "not linked", "why": why}
    methods = list(blocks(lines))
    rest = [x for i, x in enumerate(lines) if x.strip() and not any(a <= i < b for a, b in methods)]
    own = {m["signature"]: "\n".join(next(lines[a:b] for a, b in methods if a < m["line"] <= b)) for m in c.spec["methods"]}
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


def explained(rows, c):
    """One entry for each method and goal, with a call that takes this path if the comparison made one."""
    groups, out = defaultdict(list), []
    for r in rows:
        groups[r.get("method"), r["goal"]].append(r)
    for (method, goal), same in groups.items():
        r, names = same[0], Names(c.build, c.spec, c.b.at)
        entry = {"method": method, "path": ", ".join(dict.fromkeys(x["path"] for x in same if x.get("path"))), "goal": brief(goal)}
        entry |= {k: r[k] for k in ("line", "hint", "example", "invariants") if r.get(k)}
        ends = [c.ends[method, x["pc"]] for x in same if (method, x.get("pc")) in c.ends]
        # Old compilers accept more than the language can describe.
        sloppy = [what for what, names_ in c.loose.items() if method in names_ and
                  (re.search(r"\d+ ≤ size", goal) if "short" in what else "accepts the request" in goal or "size" not in goal and re.search(r"2\^(8|16|32|48|64|96|128|160)\b", goal))]
        if sloppy:
            entry["so"] = f"the bytes accept {sloppy[0]}, and no specification can say that yet"
        elif ends:
            call, seen, before, wrong = ends[0]
            entry["taken by"] = {"call": c.shown(names, call, seen), "state": c.around(names, before, seen)}
            entry["so"] = (f"the bytes accept {call.sloppy()}, and no specification can say that yet" if call.sloppy() else
                           "the draft and the bytes differ on this path, see differences" if wrong else
                           "the draft and the bytes agree on this call, so a fact is missing in the proof, or an invariant in the draft")
        elif method in c.done and r.get("pc"):
            entry["so"] = f"none of {sum(c.done[method].values())} calls ended there. If it is impossible, an invariant may be missing in the draft"
        out.append(entry)
    return out
