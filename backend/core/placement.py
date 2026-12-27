"""The shared mathematics of a contract in a contract of its own.

`split` moves the functions that several places use, and that only compute, to a
library without state. The first contract asks it by STATICCALL at an address
known when the code is built. Both are ordinary programs for the compiler.

The contract reverts unless the call succeeds and returns exactly the words of
the result. An address without code, or a library that fails, never leaves a
wrong value. That the words are right follows from the bytes of the library, for
the arguments that `requires` in its hints allows. The contract that asks has to
show at each call that its arguments are among them. So the library of one
contract is not made for others.
"""
from dataclasses import replace

from . import codegen, ir
from .hints import digest
from .ir import Node

CONTROL = {"if", "loop", "yield", "break", "continue", "return", "array", "aload", "astore", "note"}


def walk(nodes):
    for n in nodes:
        yield n
        for b in n.blocks:
            yield from walk(b)


def used(program, bodies):
    """Functions that these bodies need, directly or not."""
    found, todo = set(), list(bodies)
    while todo:
        for n in walk(todo.pop()):
            if n.op == "invoke" and n.attrs["function"] not in found:
                found.add(n.attrs["function"])
                todo.append(program.functions[n.attrs["function"]].body)
    return found


def signature(f):
    return f"{f.name}({','.join(['uint256']*len(f.params))})"


def compile(program, address, options=None, library=None):
    """The outputs of both contracts and the source of the second one. The hints of the first name the second."""
    if program.others:      # which fields have a slot is settled before
        from .choose import reduce
        program = reduce(program, options or codegen.Options(), library)
    parts = split(program, address)
    if parts is None:
        raise ir.IRError(f"{program.name} has no shared mathematics that a library could hold")
    other = codegen.compile(parts[1], options)
    # The bounds of the first contract include the gas of the second one.
    prices = {m["signature"]: m["gas"]["max"] for m in other.hints["methods"]}
    main = codegen.compile(split(program, address, prices)[0], options, library=library)
    main.hints["placement"] = {"address": f"{address:#042x}", "runtime": digest(other.runtime), "creation": digest(other.creation)}
    asked = [(m, program.functions[m.name].states) for m in parts[1].methods]
    other.hints["requires"] = [{"signature": signature(program.functions[m.name]), "words": s["inputs"], "law": s["law"], "beyond": s["beyond"]}
                               for m, s in asked]
    return main, other, statement(parts[1].name, asked)


def statement(name, asked):
    """What the methods of a library compute, as a source."""
    rows = [f"// Shared mathematics that `hence build --library` has moved here. It serves one contract.\ncontract {name} {{"]
    for m, s in asked:
        rows += [f"  external view {m.name}({', '.join(f'a{i}: UInt' for i in range(s['inputs']))}) {{",
                 *(f"    {x}" for x in s["body"]), "  }"]
    return "\n".join([*rows, "}", ""])


def split(program, address, prices={}):
    """The contract that asks a library at `address`, and the library. None if there is nothing to move. `prices`
    gives the gas of the methods of the library."""
    # Only what comes with a statement can move, since the library is proved on its own.
    pure = set()
    for f in program.functions.values():
        if not f.states:
            continue
        ops = [n for g in {f.name, *used(program, [f.body])} for n in walk(program.functions[g].body)]
        if f.shared and all(n.op in ir.PURE or n.op in CONTROL or n.op == "invoke" for n in ops):
            pure.add(f.name)
    count = 0

    def ask(nodes):
        nonlocal count
        out = []
        for n in nodes:
            if n.op == "invoke" and n.attrs["function"] in pure:
                count += 1
                ok, size, fine = (f"lib'{count}{x}" for x in ("", "'size", "'fine"))
                fail = [Node("revert", line=n.line)]
                sig = signature(program.functions[n.attrs["function"]])
                out.append(Node("staticcall", (ok, size, *n.out), (address, 0, *n.args),
                                {"signature": sig, "library": prices.get(sig)}, line=n.line))
                out.append(Node("if", (), (ok,), line=n.line, blocks=([Node("yield")], fail)))
                out.append(Node("eq", (fine,), (size, 32*len(n.out)), line=n.line))
                out.append(Node("if", (), (fine,), line=n.line, blocks=([Node("yield")], fail)))
            else:
                out.append(replace(n, blocks=tuple(ask(b) for b in n.blocks)))
        return out
    # A constructor cannot call anybody, so it keeps what it needs.
    own = used(program, [program.constructor.body]) if program.constructor else set()
    move = lambda m: m and replace(m, body=ask(m.body))
    methods, receive = [move(m) for m in program.methods], move(program.receive)
    functions = {k: f if k in own or k in pure else move(f) for k, f in program.functions.items()}
    if not count:
        return None
    main = replace(program, methods=methods, receive=receive, functions=functions)
    keep = own | used(main, [m.body for m in [*methods, *([receive] if receive else [])]])
    main.functions = {k: f for k, f in functions.items() if k in keep}
    moved = {n.attrs["signature"] for m in [*methods, *([receive] if receive else []), *main.functions.values()]
             for n in walk(m.body) if "library" in n.attrs}
    asked = [f for f in program.functions.values() if f.name in pure and signature(f) in moved]
    # What a method takes for granted about its arguments stands in the conditions on them, see `compile`.
    own_body = lambda f: [n for n in f.body if not n.attrs.get("granted")]
    library = ir.Program(program.name+"Library", methods=[
        ir.Method(f.name, tuple(("uint256", p) for p in f.params), ("uint256",)*f.results, "view", own_body(f), f.line) for f in asked])
    library.functions = {k: program.functions[k] for k in used(program, [f.body for f in asked])}
    for p in (main, library):
        ir.validate(p)
    return main, library
