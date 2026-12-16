"""Link arbitrary sequences of checked iterative solvers on the EVM stack.

compile_pipeline consumes the same numeric tuples and arrays as compile_ast.
Both relocation and scheduling remain untrusted. IR.Checked.Pipeline validates
the final addresses, including inner returns and carried values.
"""
from dataclasses import dataclass, replace
from .checked import Block, checked, compile_ast, _op
from .prepared import _costs, _prefixes, batch_graph, compile_prepared


def _link(stage, **options):
    """Pick a literal absent from the incoming expressions as a relocation
    marker. This lets the regular scheduler place the return PC itself."""
    # A closed expression can introduce a literal that did not occur in
    # the source. Reserve the relocation marker after reducing the setup.
    graph = batch_graph(stage["arity"], stage["seed"], stage["fixed"], stage["keep"],
                        options.get("optimize", True))
    marker = 255
    while ("lit", marker) in graph.nodes:
        marker += 1
    prepared = compile_prepared(stage["arity"], stage["seed"], stage["fixed"],
                                stage["ast"], stage["limit"], epsilon=stage["epsilon"],
                                retained=[("lit", marker), *stage["keep"]], **options)
    return marker, prepared


@dataclass(frozen=True)
class Pipeline:
    arity: int
    links: tuple
    result: Block

    def emit(self, image, *, label="checked", reject="reject", fallthrough=False):
        """[args...,ret,...] -> [result,...] at ret or jump to reject."""
        here = label
        for index, (marker, stage) in enumerate(self.links):
            dest = f"{label}.resume{index}"
            setup = " ".join("@"+dest if step == ("const", marker) else _op(step)
                             for step in stage.setup)
            image.emit(f"{here}: DEST {checked(setup, reject)}")
            stage.loop.emit(image, label=here+".solver", reject=reject)
            here = dest
        if fallthrough:
            ops = checked(" ".join(map(_op, self.result.steps)), reject)
            image.emit(f"{here}: DEST {ops}")
        else:
            self.result.emit(image, label=here, reject=reject)

    def bind(self, labels, *, label="checked"):
        """Call after the enclosing image has been fully linked."""
        pairs = []
        for i, (marker, stage) in enumerate(self.links):
            pc = labels[f"{label}.resume{i}"]
            setup = tuple(("const", pc) if row == ("const", marker) else row for row in stage.setup)
            pairs.append((pc, replace(stage, setup=setup)))
        return Bound(tuple(pairs), self.result)


@dataclass(frozen=True)
class Bound:
    links: tuple
    result: Block

    @property
    def steps(self):
        return dict(links=[dict(dest=pc, plan=stage.steps) for pc, stage in self.links],
                    result=self.result.steps)

    def plan_lean(self):
        links = ", ".join(f"⟨{pc}, {stage.plan_lean()}⟩" for pc, stage in self.links)
        return f"⟨[{links}], {self.result.plan_lean()}⟩"


def compile_pipeline(arity, stages, ast, *, optimize=True, objective="gas", iterations=None, budget=12000, outputs=None):
    """Stage inputs are [previous result, previous keep...], or original ABI
    arguments for the first stage. The final expression reads the last output."""
    if not stages and outputs is None:
        raise ValueError("expected one or more solver stages")
    n, links = arity, []
    for i, stage in enumerate(stages):
        if n != stage["arity"] or len(stage["keep"]) > 15:
            raise ValueError(f"unsupported input or continuation width at iteration {i+1}")
        updates = None if iterations is None else min(stage["limit"], iterations)
        links.append(_link(stage, optimize=optimize, objective=objective, iterations=updates, budget=budget))
        n = 1 + len(stage["keep"])
    if outputs:
        graph = batch_graph(n, ast, (), outputs, optimize)
        proposals = _prefixes(graph, optimize, len(outputs)).get(())
        if not proposals:
            raise ValueError("result batch exceeds scheduler's stack window")

        def score(seq):
            gas, size = _costs(seq)
            return (size, gas, seq) if objective == "size" else (gas, size, seq)

        final = Block(n, min(proposals, key=score))
    else:
        final = compile_ast(n, ast, optimize=optimize, budget=budget)
    return Pipeline(arity, tuple(links), final)


@dataclass(frozen=True)
class Method:
    """[arg0,...,returnPc] -> [returnValue] at returnPc. Memory starts empty.
    The callee starts with an index guard, TIMESTAMP or PUSHn.
    A caller may enter by falling through after its own destination.
    """
    arity: int
    keys: tuple
    written: tuple
    timed: bool
    pipe: Pipeline
    signed: tuple = ()

    def emit(self, image, *, label="checked", reject="reject"):
        for k in self.signed:
            image.emit(f"DUP{k+1} 127 SHR @{reject} JUMPI")
        if self.timed:
            image.emit("TIMESTAMP")
        for key in reversed(self.keys):
            image.emit(f"{key} SLOAD")
        self.pipe.emit(image, label=label, reject=reject, fallthrough=True)
        for key in self.written:
            image.emit(f"{key} SSTORE")
        image.emit("SWAP1 JUMP")

    def bind(self, labels, *, label="checked"):
        return dict(keys=self.keys, pipe=self.pipe.bind(labels, label=label).steps)


def layout_keys(details, layout=None):
    """Resolve by field name. The delivered keys retain declaration order."""
    fields = details["fields"]
    if layout is None:
        return tuple(range(len(fields)))
    if not isinstance(layout, dict) or set(layout) != set(fields):
        raise ValueError("supply a slot for each declared field, without extras")
    keys = tuple(layout[f] for f in fields)
    if not all(type(x) is int and 0 <= x < 65536 for x in keys) or len(set(keys)) != len(keys):
        raise ValueError("expected distinct 16-bit storage keys")
    return keys


def compile_method(details, layout=None, **options):
    if details["kind"] != "checked-update":
        raise ValueError("expected a checked update or view")
    keys = layout_keys(details, layout)
    writes = tuple(keys[i] for i in details["writeIndices"])
    inputs = details["arity"] + len(keys) + int(details["timed"])
    first, *rest = details["outputs"]
    pipe = compile_pipeline(inputs, details["stages"], first, outputs=rest, **options)
    return Method(details["arity"], keys, writes, details["timed"], pipe,
                  tuple(details.get("signed", ())))
