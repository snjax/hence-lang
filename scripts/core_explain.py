#!/usr/bin/env python3
"""Show the methods of a contract and every reason to revert that its source names.

Usage: scripts/core_explain.py [--json] SOURCE.hence

Nothing is compiled or proved. A reason in this list can turn out to be impossible.
The report of a package leaves out those that the proof has excluded.

The functions here also print the reports of scripts/core.py for a reader.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys

import core
import core_unobserved

# So many facts of an open condition are shown. The JSON has all of them.
KNOWN = 12


def short(text, inside=True):
    """Numbers near a power of two in the notation of the source: 2^256 and 2^256 - 1. Those with a difference get parentheses INSIDE of an
    expression, where they can stand behind an operator."""
    def near(m):
        n, before = int(m[0]), text[:m.start()].rstrip()
        k = max(range(64, 513), key=lambda k: -abs(n - 2**k))
        if abs(n - 2**k) >= 2**16:
            return m[0]
        out = f"2^{k}" + (f" {'-+'[n > 2**k]} {abs(n - 2**k)}" if n != 2**k else "")
        return f"({out})" if inside and " " in out and before and not before.endswith(("=", "<", "≤", ":")) else out
    return re.sub(r"(?<![\w.])\d{20,}(?!\w)", near, text)


def place(row):
    return (f"{os.path.relpath(row['file'])}, " if row.get("file") else "") + f"line {row['line']}"


def reasons(rows):
    """The bound for the gas has a place of its own, and so have the reasons that no history can produce."""
    for r in rows:
        if r["kind"] != "gas" and not r.get("backwards"):
            yield f"  {place(r)}: {r['condition']}" if r["line"] else f"  {r['condition']}"


def left(methods, reason):
    """Where the proof stayed open, and whether one path asked too many hard questions."""
    most = reason.get("questions")
    return (", ".join(methods) or "not in a method") + f". One path asks {most} hard questions" * bool(most)


def lengthy(storage):
    """Why the fields have slots where the code would be too long for the chain without them."""
    long = storage.get("long", {})
    if fields := long.get("fields"):
        more = f" and {len(fields) - 8:,} more" if len(fields) > 8 else ""
        yield (f"Only the constructor could write {', '.join(fields[:8])}{more}, and still they have slots. With them in the code the contract "
               "would be too long for the chain.")
    if long.get("apart"):
        yield "Each field has a slot of its own. Where fields share a slot, the contract would be too long for the chain."


def slots(found):
    """Which fields share a storage slot, or why none does although the compiler can do that. The same for the fields in the code."""
    storage = found["storage"]
    if storage.get("shared"):
        yield f"Fields that share a slot: {'; '.join(map(', '.join, storage['shared']))}."
    if found["upgradeable"] or found["upgrade"]:
        yield "Each field has a slot of its own, since an upgrade cannot take over shared slots yet."
    elif storage.get("asked"):
        yield "Each field has a slot of its own, because the build was told so with --apart."
    elif "apart" in storage:
        parted = storage.get("parted", {})
        fields = "; ".join(map(", ".join, parted.get("fields", ())))
        yield f"Each field has a slot of its own. Where fields share a slot{fields and f' ({fields})'}, a proof stays open: {left(storage['apart'], parted)}."
    yield from lengthy(storage)
    if stored := storage.get("stored"):
        yield (f"Only the constructor writes {', '.join(stored['fields'])}, and still they have slots. Where they stand in the code, "
               f"a proof stays open: {left(stored['methods'], stored)}.")


def closer(row):
    """Fields that a limit such as `x <= 2^128` keeps apart, because 2^128 itself needs one more bit."""
    both = lambda xs: " and ".join([", ".join(xs[:-1])] * (len(xs) > 1) + xs[-1:])
    powers = {}
    for x in row["limits"]:
        powers.setdefault(x["power"], []).append(place(x))
    limits = [f"2^{n} in {both(list(dict.fromkeys(at)))} takes {n+1} bits" for n, at in powers.items()]
    yield f"The limit {both(limits)}. With < in place of <=, {', and '.join(map(both, row['slots']))} would fit one slot{' each' * (len(row['slots']) > 1)}."
    yield "That is only a hint, because the contract would refuse this one value more. A `require` that keeps the limit has to change too."


def engraved(found):
    """The fields that the constructor writes into the code, and where the code on the chain differs from the file."""
    at = {}
    for x in found["places"]:
        at.setdefault((x["field"], x["contract"], x["length"]), []).append(str(x["start"]))
    yield "The code on the chain has their values where runtime.hex has zeros or ends, so it is not that file and has another hash."
    for (field, contract, n), starts in at.items():
        yield f"{field} of {contract}: {n} byte{'s' * (n > 1)} at {', '.join(starts[:8])}{f' and {len(starts)-8} more places' * (len(starts) > 8)}"
    if names := found.get("untried"):
        yield (f"The code may get shorter if it reads {', '.join(names)} from one place. Trying this takes long for a contract of this size, "
               "so only hence build --runs N does it.")


def report(found, package):
    """The lines about a verified package."""
    yield f"Verified  {package}"
    yield f"  creation code SHA-256 {found['creationSha256']}"
    yield f"  runtime code  SHA-256 {found['runtimeSha256']}"
    gate = found["upgradeable"]
    for m in [found["constructor"], *found["methods"]]:
        more = ", and what the contracts use that it calls or creates" if m["calls"] else ""
        # The theorem has no upper bound for the call that upgrades and for any call after it, see `Does` in Versions.lean and
        # `Package.Passes`. After an upgrade it says only which gas is enough.
        if gate and m["signature"] == gate["method"]:
            more = f" if {gate['by']} does not call it. The theorem has no bound for a call by {gate['by']}"
        elif m.get("gasAfterUpgrade"):
            more += f". After an upgrade {m['gasAfterUpgrade']:,} gas is enough"
        yield ""
        if m.get("enough") is not None:
            # behind a proxy, see `passing` in Certify.lean
            yield f"{m['signature']}  {m['enough']:,} gas is enough. The theorem has no upper bound for a call through the proxy"
        elif m["gas"] is None:
            yield (f"{m['signature']}  NO GAS BOUND: no amount of gas is proved to be enough. Check for a variable-length reply, "
                   "a text or array of arbitrary length, or a loop without a known limit. A call can run out of gas and revert.")
        else:
            yield f"{m['signature']}  at most {m['gas']:,} gas{more}"
        # The list of the constructor is for arguments that it accepts. The example shows whether it has any.
        why = ["it gets less gas"] + ["the bytes behind the creation code are no arguments that it accepts"] * (
            m["signature"] == "constructor" and bool(found["example"]["arguments"]))
        rows = [*reasons(m["reverts"])]
        yield "  reverts only if " + (f"{', '.join(why)}{',' * (len(why) > 1)} or if" if rows else " or ".join(why))
        yield from ("  "+x for x in rows)

    listed = [r for m in [found["constructor"], *found["methods"]] for r in m["reverts"]]
    yield from ["", "The price of a transaction itself comes on top of this gas." +
                " If a method that has an effect runs inside a static call, the EVM takes all its gas." * any(r["kind"] == "static-write" for r in listed)]
    if any(r.get("undecided") and not r.get("backwards") for r in listed):
        yield from ["", "A reason with a line stays in the list unless a proof excludes it. For a `require` that a call can fail this is what "
                    "you expect. Nothing here shows that each of these reasons can really occur."]
    if late := sum(bool(r.get("backwards")) for r in listed):
        yield from ["", f"Not shown: {late} reason{'s' * (late > 1)} that need{'s' * (late == 1)} a block time before that of an earlier call. "
                    f"No call gives {', '.join(found['moments'])} a value later than its own block time, so this is proved. The code still checks these cases. "
                    "--json shows them as \"backwards\"."]

    def item(title, *lines):
        yield from ["", title, *(f"  {x}" for x in lines)]
    if found["upgradeable"]:
        yield from item("Upgrades", f"{found['upgradeable']['method']} installs another version. {found['upgradeable']['trust']}")
    if found["upgrade"]:
        u = found["upgrade"]
        lost = {k: u[k] for k in ("except", "removed", "narrowed", "dropped") if u.get(k)}
        yield from item(f"Upgrade from {u['from']}", f"{u['by']} calls {u['method']}. {u['gas']:,} gas is enough for that",
                        "At a call depth of 1024 the upgrade, and any call after it, can fail without effect, whatever its gas.",
                        *(f"{k}: {json.dumps(v)}" for k, v in lost.items()),
                        *["The storage of a dropped field is not cleared. The slots that no new field takes keep their last values."] * bool(lost.get("dropped")), u["trust"])
    # The conditions below speak about the creation code of these packages.
    for x in found["callees"]:
        yield from item(f"Contract {x['contract']}, proved together with this one", f"creation code SHA-256 {x['creationSha256']}",
                        f"runtime code  SHA-256 {x['runtimeSha256']}")
    for x in found.get("libraries", []):
        yield from item(f"Library {x['name']} at {x['address']}", f"creation code SHA-256 {x['creationSha256']}", f"runtime code  SHA-256 {x['runtimeSha256']}",
                        x["bounds"], *(f"{m['signature']}: {b}" for m in x["methods"] for b in m["bounds"]), x["depth"])
    if found["clock"]:
        yield from item("Block times", f"The theorem and the reasons to revert assume that every block time is below 2^{found['clock']} seconds.")
    if found["premises"]:
        yield from item("Assumptions about other contracts",
                        *(f"{p['assumption']}, {place(p)}: {p['condition']}" for p in found["premises"]))
    if found.get("ether"):
        yield from item("Ether that the contract always has", *(f"{e['contract']}, {place(e)}: {e['condition']}" for e in found["ether"]))
    if found["computed"]:
        yield from item("Fields without a storage slot, because an invariant gives their value",
                        *(f"{c['table']} of {c['contract']}, {place(c)}: {c['condition']}" for c in found["computed"]))
    if found.get("engraved"):
        yield from item("Fields that the constructor writes into the code", *engraved(found["engraved"]))
    for row in found.get("unobserved", []):
        yield from item(f"Stored {'only for an invariant' if row['rules'] else 'without a use'}: {row['table']}", *core_unobserved.sentences(row))
    if found["deployment"]:
        yield from item("To check before you rely on it", *(d["condition"] for d in found["deployment"]))
    yield from item("Creation", found["creations"], f"One that succeeds: {json.dumps(found['example'])}")
    if found["uncalled"]:
        yield from item("Methods without an example", found["uncalled"])
    if found["unseen"]:
        yield from item("Calls without a declared answer", *(f"{r['contract']}, {place(r)}: {r['condition']}" for r in found["unseen"]))
    if found["readings"]:
        yield from item("How the source was read, with all parentheses",
                        *(f"{r['file']}, line {r['line']}: {r['reading']}" for r in found["readings"]))
    bound = found["storage"]["bound"]
    yield from item("Storage", "The theorem says nothing once two table entries share a slot.",
                    *([f"If Keccak-256 behaves like a random function, the probability of that is at most {bound}.",
                       "hashes counts what others ever compute. gas adds up what all calls of the contracts of this certificate use, and the gas",
                       "limits of their creations."] if bound is not None else [found["storage"]["unbounded"]]),
                    *slots(found),
                    *(line for row in found["storage"].get("closer", ()) for line in closer(row)))
    yield from item("Accepted without a proof in the kernel of Lean",
                    f"{len(found['solvers'])} answers of Z3 or cvc5 and {len(found['native'])} results of compiled Lean code. --json names them.",
                    *["The engine ran as machine code, made by the C compiler that ships with Lean. --tactics interpreted does without it."] * (found["tactics"] == "compiled"))


def meaning(o):
    """What an open condition about the state after a call means in the names of the source."""
    example, rules, fields = o.get("example"), o.get("invariants", ()), o.get("unknown", ())
    for i in rules:
        which = f"{'the invariant' if len(rules) == 1 else 'one of several invariants, that'}{f' in {place(i)}' if i.get('line') else ''}: {i.get('text') or i['condition']}"
        yield f"The call can break {which}" if example else f"It is not proved that the call keeps {which}"
    if debt := o.get("owes"):
        which = f"the invariant{f' in {place(debt)}' if debt.get('line') else ''}: {debt.get('text') or debt['condition']}"
        yield f"The call can leave less ether than it owes, against {which}" if example else f"It is not proved that the ether of the contract covers what it owes, by {which}"
    for u in fields:
        yield (f"The invariants allow more than one value for {u['field']}, such as {u['values'][0]} and {u['values'][1]}" if u["values"]
               else f"It is not proved that the invariants allow only one value for {u['field']}")
    if fields and all(u["values"] for u in fields):
        yield "`= ?` stands for the only value. Write `= min ?` or `= max ?`, or add an equation that determines it"
    elif fields:
        yield "`= ?` stands for the only value. If an equation determines it already, the source can be right, and the engine did not find the proof."
        yield "Otherwise add one, or write `= min ?` or `= max ?`"
    if example:
        yield "For example with"
        if example["call"]:
            yield "  " + ", ".join(f"{k} = {v}" for k, v in example["call"])
        if example["state"]:
            yield "  " + ", ".join(f"{k} {a}" if a == b else f"{k} {'?' if a is None else a} → {'?' if b is None else b}"
                                   for k, a, b in example["state"])
        if debt and debt.get("ether") is not None:
            yield f"  and the contract is left with {debt['ether']} wei"
        if example["sampled"]:
            yield "The search tried some facts on samples only, so check these numbers before you rely on them"


def rejection(exc, proof=True):
    """The lines about a source or a package that was not accepted. Numbers that break a rule say more than what was open in the proof, so
    without `proof` they stand alone. Without such numbers the open condition is all that there is, and it stays."""
    yield f"Rejected  {exc.reason}"
    less = False
    # Numbers show a mistake at once. A condition without them can be a consequence of the same mistake.
    for o in sorted(exc.open, key=lambda o: not o.get("example")):
        line = ", ".join(filter(None, [o.get("file"), f"line {o['line']}" if o.get("line") else ""]))
        where = [o.get("contract"), o.get("method"), None if o["goal"].startswith(f"{line}: ") else line, o.get("path")]
        if any(where):
            yield "  " + ", ".join(x for x in where if x)
        said = [*meaning(o)]
        yield from (f"    {short(x, False)}" for x in said)
        yield from (f"    {x}" for x in o.get("hint", "").splitlines())
        known = o.get("assumptions") or []
        fields = o.get("unknown", ())
        shown = not proof and bool(o.get("example") or fields and all(u["values"] for u in fields))
        less |= shown
        # If no rule and no field is named, only the condition itself says what the source demands.
        if not shown or not (o.get("invariants") or fields):
            if said:
                yield "    This is open in the proof:"
            yield from (f"    {short(x)}" for x in o["goal"].splitlines())
        if known and not shown:
            yield "    although this is known" + (f", and {len(known)-KNOWN} facts more that --json shows" if len(known) > KNOWN else "")
            yield from (f"      {short(x)}" for x in known[-KNOWN:])
    if less:
        yield "What was open in the proof is left out where an example shows the fault. --show-proof prints it in the words of Lean, and --json has all of it"


def explained(source):
    """The methods of a source with what they return and why they can revert."""
    spec = json.loads(core.specification(source.resolve()))
    methods = {m["signature"]: m for m in spec["methods"]}
    rows = json.loads(core.specification(source.resolve(), "--reverts", "--json"))
    for r in rows:
        m = methods.get(r["signature"]) or (spec["constructor"] if r["signature"] == "constructor" else spec["receive"])
        r.update(view=m["view"], payable=m["payable"], outputs=[x["abi"] for x in m["outputs"]])
    return {"schema": "hence.core.explain.v1", "contract": spec["name"], "methods": rows}


def show(found):
    yield f"Contract  {found['contract']}"
    for m in found["methods"]:
        more = [w for w in ("view", "payable") if m[w]] + [f"returns ({', '.join(m['outputs'])})"] * bool(m["outputs"])
        yield from ["", " ".join([m["signature"], *more]), "  can revert if", *("  "+x for x in reasons(m["reverts"]))]
    yield from ["", "This list comes from the source alone, so a reason in it can be impossible. The report of a package leaves out those that a proof excludes.",
                "Every method can also revert if it gets less gas than its bound, which build proves and prints."]


def main(argv=None, command=None):
    parser = argparse.ArgumentParser(prog=command and f"{command} explain", description=__doc__ if command is None else __doc__.split("\n\n")[0],
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path)
    parser.add_argument("--json", action="store_true", help="print one line of JSON")
    args = parser.parse_args(argv)
    core.present(parser, args.source)
    core.core_solvers.find()
    # A user waits for the engine once, and not again at the first build.
    core.built(command or "core_explain", *(core.core_native.ROOTS if command else core.MODULES), make=command is not None)
    try:
        found = explained(args.source)
    except core.Rejected as exc:
        print(json.dumps(core.refusal(exc), ensure_ascii=False) if args.json else "\n".join(rejection(exc)))
        return 3
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"{command or 'core_explain'}: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(found, ensure_ascii=False) if args.json else "\n".join(show(found)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
