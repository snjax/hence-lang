"""Hints for the checker. See design/CoreHints.md."""
import hashlib

from .evm import disassemble


def digest(code):
    return {"size": len(code), "sha256": hashlib.sha256(code).hexdigest()}


def describe(program, places, routines, runtime, creation, start, marks, spots, shared):
    out = {"format": "hence-core-hints/1", "name": program.name,
           "runtime": digest(runtime), "creation": digest(creation) | {"runtimeOffset": start,
           "argsOffset": start+len(runtime)},
           "layout": [p.json() for p in places.values() if not p.transient],
           "transient": [p.json() for p in places.values() if p.transient]}
    out["methods"] = [{"name": m.name, "signature": m.signature, "selector": f"0x{m.selector:08x}",
                       "entry": marks[routines[m.name].label(routines[m.name].g.entry)]}
                      for m in program.methods]
    return out
