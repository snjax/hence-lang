"""Link arbitrary sequences of checked iterative solvers on the EVM stack.

compile_pipeline consumes the same numeric tuples and arrays as compile_ast.
Both relocation and scheduling remain untrusted. IR.Checked.Pipeline validates
the final addresses, including inner returns and carried values.
"""
from dataclasses import dataclass, replace
from .checked import Block, Graph, checked, compile_ast, _op
from .prepared import compile_prepared


def _link(stage, **options):
    """Pick a literal absent from the incoming expressions as a relocation
    marker. This lets the regular scheduler place the return PC itself."""
    graph = Graph(stage["arity"], stage["seed"], outputs=[*stage["fixed"], *stage["keep"]])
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

    def emit(self, image, *, label="checked", reject="reject"):
        """[args...,ret,...] -> [result,...] at ret or jump to reject."""
        here = label
        for index, (marker, stage) in enumerate(self.links):
            dest = f"{label}.resume{index}"
            setup = " ".join("@"+dest if step == ("const", marker) else _op(step)
                             for step in stage.setup)
            image.emit(f"{here}: DEST {checked(setup, reject)}")
            stage.loop.emit(image, label=here+".solver", reject=reject)
            here = dest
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


def compile_pipeline(arity, stages, ast, *, optimize=True, objective="gas", iterations=None, budget=12000):
    """Stage inputs are [previous result, previous keep...], or original ABI
    arguments for the first stage. The final expression reads the last output."""
    if not stages:
        raise ValueError("expected one or more solver stages")
    n, links = arity, []
    for i, stage in enumerate(stages):
        if n != stage["arity"] or len(stage["keep"]) > 15:
            raise ValueError(f"unsupported input or continuation width at iteration {i+1}")
        updates = None if iterations is None else min(stage["limit"], iterations)
        links.append(_link(stage, optimize=optimize, objective=objective, iterations=updates, budget=budget))
        n = 1 + len(stage["keep"])
    final = compile_ast(n, ast, optimize=optimize, budget=budget)
    return Pipeline(arity, tuple(links), final)
