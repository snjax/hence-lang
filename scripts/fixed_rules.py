"""Independent rule documents for Fixed. Expressions are checked by Lean."""
from dataclasses import dataclass

import fixed_post as post
import fixed_property as prop


@dataclass(frozen=True)
class Rules:
    order: str | None
    query: str | None
    posts: tuple
    sends: tuple

    def obligations(self, source, trust, files):
        if self.query is not None:
            yield "Measure", prop.obligation(source, self.query, self.order, trust, files,
                                  delivery="Measure", suffix="Measure")
        for kind, rows in (("Post", self.posts), ("Sends", self.sends)):
            for i, (name, expr) in enumerate(rows, 1):
                tag = f"{kind}{i}"
                yield tag, post.obligation(source, name, expr, trust, files,
                                      sends=kind == "Sends", delivery=tag, suffix=tag)

    def assemble(self, source, trust, files):
        tags, parts = zip(*self.obligations(source, trust, files), strict=True)
        imports, specs, proofs, bindings = zip(*parts, strict=True)
        imports = "".join(dict.fromkeys("".join(imports).splitlines(keepends=True)))
        spec = "".join(specs) + f"""
namespace FormalEVM.Request
def Delivery : Prop := {" ∧ ".join(tags)}
#eval IO.println ("ABI " ++ FixedRequest.abi.json.compress)
end FormalEVM.Request
"""
        terms = ["delivered" + tag for tag in tags]
        witness = terms[0] if len(terms) == 1 else "⟨" + ", ".join(terms) + "⟩"
        binding = "".join(bindings) + f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem delivered : Delivery := {witness}
#print axioms delivered
end FormalEVM.Request
"""
        return prop.standalone(source, files, (imports, spec, "".join(proofs), binding))


def read(path):
    order = query = None
    posts, sends = [], []
    for line, raw in enumerate(path.read_text().splitlines(), 1):
        text = raw.partition("#")[0].strip()
        if not text:
            continue
        try:
            words = text.split(maxsplit=2)
            if words[0] in prop.ORDERS:
                if order is not None:
                    raise ValueError("expected only one global measure")
                if len(words) < 2:
                    raise ValueError("missing measure")
                order, query = text.split(maxsplit=1)
                prop.observable(query)
            elif len(words) == 3 and words[0] in ("post", "sends"):
                kind, name, expr = words
                post.inputs(name, expr, sends=kind == "sends")
                group = sends if kind == "sends" else posts
                if (name, expr) in group:
                    raise ValueError("duplicate rule")
                group.append((name, expr))
            else:
                raise ValueError("expected a measure, post METHOD EXPR or sends METHOD CALLS")
        except ValueError as exc:
            raise ValueError(f"{path}:{line}: {exc}") from exc
    if order is None and not posts and not sends:
        raise ValueError(f"{path}: empty rules")
    return Rules(order, query, tuple(posts), tuple(sends))


def prove(source, rules, out, package, trust):
    model, links = [], []
    for needed, modules, link in ((rules.order, prop.MODEL, prop.LINK),
                                  (rules.posts, post.MODEL, post.LINK),
                                  (rules.sends, post.SENDS_MODEL, post.SENDS_LINK)):
        if needed:
            model.extend(modules)
            links.append(link)
    qualifier = prop.check(source, out, package, trust, dict.fromkeys(model), links,
                           lambda path, files: rules.assemble(path, trust, files))
    print(f"Proved {int(rules.order is not None) + len(rules.posts) + len(rules.sends)} rules for {source.stem} from states satisfying its invariant.")
    if rules.sends:
        print("Ordered calls require true replies on success. Token effects require a peer specification.")
    if package is not None:
        print(f"Verified for {qualifier}direct histories of {package}.")
