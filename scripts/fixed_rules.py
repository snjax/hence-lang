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
    tokens: tuple = ()
    distinct: tuple = ()
    products: tuple = ()
    funded: bool = False
    liquidity: tuple = ()
    complete_flows: bool = False
    quotes: tuple = ()

    def require_model_only(self):
        if self.tokens or self.distinct or self.products or self.liquidity or self.funded:
            raise ValueError("token, distinct, product, liquidity and funded rules require certify --rules")

    def obligations(self, source, trust, files):
        self.require_model_only()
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


def read(path, *, external_inventory=False):
    order = query = None
    posts, sends = [], []
    tokens, distinct, products, liquidity = [], [], [], []
    funded = False
    for line, raw in enumerate(path.read_text().splitlines(), 1):
        text = raw.partition("#")[0].strip()
        if not text:
            continue
        try:
            words = text.split()
            if words[0] in prop.ORDERS:
                if order is not None:
                    raise ValueError("expected only one global measure")
                if len(words) < 2:
                    raise ValueError("missing measure")
                order, query = text.split(maxsplit=1)
                prop.observable(query)
            elif len(words) >= 3 and words[0] in ("post", "sends"):
                kind, name, expr = text.split(maxsplit=2)
                post.inputs(name, expr, sends=kind == "sends")
                group = sends if kind == "sends" else posts
                if (name, expr) in group:
                    raise ValueError("duplicate rule")
                group.append((name, expr))
            elif words[0] == "token":
                if len(words) != 2:
                    raise ValueError("expected token FIELD")
                tokens.append(words[1])
            elif words[0] == "distinct":
                if len(words) != 3:
                    raise ValueError("expected distinct LEFT RIGHT")
                distinct.append(tuple(words[1:]))
            elif words[0] == "product":
                if len(words) != 6:
                    raise ValueError("expected product METHOD INPUT OUTPUT FEE SCALE")
                products.append(tuple(words[1:]))
            elif words[0] == "liquidity":
                if len(words) != 7:
                    raise ValueError("expected liquidity seed|add|remove METHOD X Y LP SUPPLY")
                liquidity.append(tuple(words[1:]))
            elif words == ["funded"]:
                if funded:
                    raise ValueError("duplicate funded rule")
                funded = True
            else:
                raise ValueError("expected a measure, post, sends, token, distinct, product, liquidity or funded")
        except ValueError as exc:
            raise ValueError(f"{path}:{line}: {exc}") from exc
    if tokens or distinct or products or liquidity or funded:
        # Resolve references after parsing so the declaration order is free.
        from fixed_roles import validate
        if not tokens:
            raise ValueError(f"{path}: distinct, product, liquidity and funded require token FIELD")
        try:
            validate(tokens, distinct, products=products, liquidity=liquidity, token_only=True,
                     external_inventory=external_inventory)
        except ValueError as exc:
            raise ValueError(f"{path}: {exc}") from exc
    elif order is None and not posts and not sends:
        raise ValueError(f"{path}: empty rules")
    return Rules(order, query, tuple(posts), tuple(sends), tuple(tokens), tuple(distinct),
                 tuple(products), funded, tuple(liquidity))


def prove(source, rules, out, package, trust):
    rules.require_model_only()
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
