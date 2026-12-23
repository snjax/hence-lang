"""Replay the gate, jumps and shared tests of routed Market actions."""
from textwrap import indent

import market_trades
from market_trades import bounds

MODULE = "Hence.IR.Auto.ServiceRouteEntry"
TIMED = "Hence.IR.Auto.ServiceRouteTiming"


def claim(labels, *, execution=False):
    contract = "Execution" if execution else "Certificate"
    return (f"IR.Auto.ServiceRoutes.{contract} raw DSL.Exchange.Full.imports code plan targets "
            f"{labels['receive']} gates readers hops {labels['find']} peerSites {labels['query']} {labels['collect']} settlements")


def boolean(value):
    return str(bool(value)).lower()


def tests(rows):
    return "[" + ", ".join("." + row[0][5:] if row[0].startswith("peer.") else
                           f".input ({market_trades.guard(row)})" for row in rows) + "]"


def reserve(labels, code, ops, entry_steps):
    start = labels["routeInputPricing"]
    _, span, steps = entry_steps(start, market_trades.block(code, start, ops))
    return f"""theorem reserveHop_bytes : {span} := by native_decide
theorem reserveHop : reservePath code {start} {labels['query']} {labels['riReserve']} := by
  intro d peer receiver m
  have facts := reserveHop_bytes
{steps}
  exact ReadPath.refl _
"""


def generate(plan, code, labels, ops, entry_steps, *, timed=False):
    """With timed=True, consume decoding(..., timed_routes=True) from market_replay.
    Price the decoder, the post-lookup guards and the post-kernel limits independently.
    """
    indexes = {r["name"]: i for i, r in enumerate(plan["surface"]["abi"])}
    proof = [f"""section
open IR.Auto.ServiceRoutes IR.Auto.ServiceReplay World.Execution
attribute [local irreducible] CheckedPath{" TimedPath" if timed else ""}
set_option linter.unusedSimpArgs false"""]
    proof.append(reserve(labels, code, ops, entry_steps))
    proof.append(f"""def settlements : IR.Auto.ServiceRoutes.Settlements
  | .input => ⟨{labels['riPrice']}, {labels['riCollected']}, {labels['riReserve']}⟩
  | .output => ⟨{labels['roPrice']}, {labels['roCollected']}, {labels['roReserve']}⟩""")
    # Several DSL conjunctions may be proved against the same instructions.
    # Reuse the closed byte check, but replay the ordered predicates separately.
    blocks = {}

    def guarded(title, start, stop=None, prefix=None, *, meter=False):
        span = prefix, start, stop, meter
        if span not in blocks:
            parts = []
            if prefix is not None:
                # Follow just this prefix, skipping any adjacent alternatives.
                # Replay proves the JUMP (or fallthrough) reaches the common PC.
                extra = market_trades.block(code, prefix, ops, start)
                if "jump" in extra:
                    extra = extra[:extra.index("jump") + 1]
                parts.append((prefix, extra))
            parts.append((start, market_trades.block(code, start, ops, stop)))
            checks, *trace = market_trades.guarded_steps(title, parts, entry_steps, timed=meter)
            blocks[span] = trace
            proof.append(checks)
        return blocks[span]

    names, readers, shared, priced, post = [], [], {}, {}, []
    decoders, resumed, shared_costs = [], [], {}
    limit_costs, price_costs = {}, {}
    for row in plan["routes"]:
        key = f"hop{len(names)}"
        names.append(key)
        index = indexes[row["name"]]
        readers.append(f"List.getElem_mem (l := readers) (n := {index}) (by decide)")
        side, lookup = row["path"], boolean(row["lookup"])
        transfer = boolean(row["recipient"] is not None)
        lock = labels["acquire_" + row["name"]]
        common, pricing = labels["route" + side], labels["route" + side + "Pricing"]
        prefix = labels.get(row["name"] + ".peer")
        resume = common if prefix is None else prefix
        demands = tests(row["shared"])
        path = (side, resume, demands)
        if path not in shared:
            title = f"peerTests{len(shared)}"
            shared[path] = title
            body, *fees = guarded(title, common, pricing, prefix, meter=timed)
            claim_path = f"sharedPath code {resume} {pricing} reject {demands}"
            if timed:
                gas, = fees
                if shared_costs.setdefault(resume, gas) != gas:
                    raise ValueError("inconsistent cost for shared peer guards")
                claim_path = f"timedShared code {resume} {pricing} reject {demands} {gas}"
            proof.append(f"""theorem {title} : {claim_path} := by
  intro d peer recipient m
  simp only [passesAt, Guard.holds, arg, ↓reduceIte, Bool.false_eq_true]
{body}""")
        guard = shared[path]
        if timed:
            decoders.append(f"decode{index}")
            resumed.append(guard)
            guard = f"fun d peer receiver m => ({guard} d peer receiver m).forget"
        pc = lock + 4
        _, span, steps = entry_steps(pc, market_trades.block(code, pc, ops))
        proof.append(f"""def {key} : Hop := ⟨decode{index}, {lookup}, .{side.lower()}, {transfer},
    {demands}, {bounds(row)}, {resume}, {pricing}⟩
theorem {key}_gate : IR.Region.sees code {lock} [.lit 1 1, .op 0x5f, .op 0x5d] = true := by native_decide
theorem {key}_jump : {span} := by native_decide
theorem {key}_entry : EntryPath {key} code reject {labels['find']} where
  check := decode{index}_guarded
  acquire := by
    have g := {key}_gate
    simp only [IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq] at g
    exact ⟨g.1.1,g.1.2,g.2.1,g.2.2.1⟩
  jump := by
    intro d
    simp only [{key},decode{index}, Bool.false_eq_true, ite_false, ite_true]
    have facts := {key}_jump
{indent(steps, '  ')}
    exact ReadPath.refl _
  positive := by
{indent(market_trades.positive_amount(key, f"decode{index}"), "    ")}
  resume := by rw [destinations]; decide
  guard := {guard}
""")
        price = labels["riPrice" if side == "Input" else "roPrice"]
        start = labels.get(row["name"] + ".limits", price)
        settle = side, start, bounds(row)
        params = f"code reject {labels['collect']} (settlements .{side.lower()})"
        if settle not in priced:
            title = f"routedLimit{len(priced)}"
            priced[settle] = title
            body, *fees = guarded(title, start, meter=timed)
            limit = f"Hop.limitPath {key} {params} {start} d"
            if timed:
                gas, = fees
                limit_costs[settle] = gas
                limit = f"timedLimit {key} {params} {start} d {gas}"
            proof.append(f"""theorem {title} : ∀ d, {limit} := by
  intro d price quote peer receiver m
  simp only [{key}, settlements, IR.Auto.ServiceLimits.Bound.holds, Token.arg, arg, List.all,
    Bool.and_eq_true, decide_eq_true_eq, and_true, ite_true, ite_false, Bool.false_eq_true, beq_self_eq_true]
{body}
""")
        if timed:
            price_costs[lock] = limit_costs[settle]
        if start == price:
            post.append(f"    · exact fun d _ => {priced[settle]} d")
            continue

        # The linker only suggests the selected span. Symbolically executing
        # every comparison proves where the admitted selector actually goes.
        tag = plan["surface"]["abi"][index]["tag"]
        stop = labels[row["name"] + ".selected"]
        stack = "[price,peer,receiver]" if side == "Input" else "[price,quote,peer,receiver]"
        gas, span, steps = entry_steps(price, market_trades.block(code, price, ops, stop),
            fallthrough="simp only [List.drop_zero, EVM.selector, hit]")
        claim_price, first = f"Hop.priced {key} {params}", "CheckedPath.step path"
        if timed:
            price_costs[lock] += gas
            claim_price = f"pricedAt {key} {params} {price_costs[lock]}"
            first = "TimedPath.first path (by decide)"
        proof.append(f"""theorem {key}_select : IR.ServiceRoute.tag {key}.endpoint = {tag} ∧ {span} := by native_decide
theorem {key}_priced : {claim_price} := by
  intro d matchesTag price quote peer receiver m
  have hit : EVM.read 4 d.input.data = {tag} := matchesTag.trans {key}_select.1
  have path : ReadPath code d ⟨{price},{stack},m⟩ {gas} ⟨{start},{stack},m⟩ := by
    have facts := {key}_select.2
{indent(steps, "  ")}
    exact ReadPath.refl _
  exact {first} ({priced[settle]} d price quote peer receiver m)
""")
        post.append(f"    · exact {key}_priced")
    cases = " | ".join(["rfl"] * len(names))
    intro = f"""    intro h mem
    simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with {cases}"""
    members = "\n".join(f"    · exact {reader}" for reader in readers)
    paths = "\n".join(f"    · exact {key}_entry" for key in names)
    post = "\n".join(post)
    final = f"by\n{intro}\n{post}"
    timing = ""
    if timed:
        costs = [f"{key}_cost" for key in decoders]
        costs.extend(f"({pc}, {gas})" for pc, gas in shared_costs.items())
        before = "\n".join(f"    · exact {key}_timed" for key in decoders)
        after = "\n".join(f"    · exact {key}" for key in resumed)
        timing = f"""def routeCosts : IR.Auto.ServiceTrades.GuardCosts := [{', '.join(costs)}]
theorem routeTiming : Priced code reject hops routeCosts where
  paths := by
{intro}
{before}
  shared := by
{intro}
{after}
def routePrices : IR.Auto.ServiceTrades.GuardCosts := {list(price_costs.items())}
theorem routeLimits : ∀ h ∈ hops,
    pricedAt h code reject {labels['collect']} (settlements h.exact) (priceCost routePrices h) := by
{intro}
{post}
"""
        final = "fun h mem => pricedAt.forget (routeLimits h mem)"
    proof.append(f"""def peerSites : IR.Auto.ServiceRoutes.Sites
  | .input => ({labels['routeInput']}, {labels['routeInputPricing']})
  | .output => ({labels['routeOutput']}, {labels['routeOutputPricing']})
def hops := [{', '.join(names)}]
{timing}theorem routed : {claim(labels)} where
  decoded := decoding
  parsed := by native_decide
  connected := by native_decide
  readers := by
{intro}
{members}
  paths := by
{intro}
{paths}
  reserve := reserveHop
  returns := by intro k; cases k <;> rw [destinations] <;> decide
  priced := {final}
end
""")
    return "\n".join(proof)
