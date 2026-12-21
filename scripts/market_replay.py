"""Generate a Lean certificate for Market deployment, dispatch, ABI decoding, local methods, quote execution, trade guards, LP settlement and storage history."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import auto_trust
import inventory_profile
import lake_build
import market_quotes
import market_price_inputs
import market_price_limits
import market_payout
import market_pay_eth
import market_routes
import market_find
import market_seed
import market_peer_quote
import market_routed_price
import market_peer_payment
import market_completion
import market_direct_eth
import market_liquidity_entry
import market_liquidity_pay
import market_liquidity_logs
import market_proportion
import market_reserve
import market_trades
from market_trades import bounds
import market_views
import market_updates
import segments
import read_blocks
import verify
from verify_market import literal

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
import market
from generate import jumpdests

MODULE = "Hence.Market.Liquidity.Replay"
ROUTER = "Hence.IR.Auto.ServiceDecoder"
BOOT = "Hence.IR.Auto.ServiceInstall"
DEFAULT = ROOT / "examples/historical/ExchangeActions.hence"


HISTORY = "Hence.Market.StateHistory"
FRAME_GAS = "Hence.Market.FrameGas"
TOTAL_HISTORY = "Hence.Market.TotalHistory"
REPLAY_MODULES = (HISTORY, FRAME_GAS, TOTAL_HISTORY, "Hence.IR.Auto.ServiceLocalRefusal")


def fragments(code, labels, row, side, *, costs=None):
    """Split at jumps and storage instructions, independently of absolute PCs."""
    start = labels[side + "Priced"]
    add = side == "add"
    end = labels["issued" if add else "refundShares"]
    sites = [i for i in segments.boundaries(code) if start <= i < end]
    # An entire source conjunction can reduce to true on Nat. The linked
    # boundary is only a hint: verify_limits proves both branch destinations.
    stop = labels[side + "Priced.checked"]
    fees = {}
    plain, indexed = "x y z", "funds key x y z"

    def part(name, a, b, stack=plain):
        return segments.segment(side + name, a, b, stack, ["*"], code=code, native_region=True, fees=fees)

    yield part("Limit", start, stop)
    gas = fees[side + "Limit"]
    yield (f"theorem {side}Guard : Guards code {bounds(row)} {start} {stop} reject {gas} := by\n"
           f"  verify_limits {side}Limit\n")
    jump, = [i+1 for i in sites if i >= stop and code[i] == 0x57]
    load, = [i for i in sites if code[i] == 0x54]
    a, b = [i for i in sites if code[i] == 0x55]

    def record():
        # At most one cold owner read and two cold stores. The six
        # generated straight-line proofs account for every other opcode.
        cap = sum(fees.values()) + 2100 + 2 * 22100
        if costs is not None:
            if add:
                costs.update(addGuard=gas, overflow=fees["addFits"], addWrite=cap)
            else:
                costs.update(removeGuard=gas, owner=fees["removeOwner"], funds=fees["removeFunds"],
                             removeWrite=cap)
            return f" (some {cap})"
        return ""

    if add:
        yield part("Fits", stop, jump)
        yield part("Supply", jump, a, "total x y z")
        yield part("Owner", a+1, load)
        yield part("Credit", load+1, b, indexed)
        yield part("Collect", b+1, end)
        cap = record()
        yield (f"theorem added : Addition code {bounds(row)} {start} {labels['collect']} {end} reject{cap} := by\n"
               f"  replay_add addGuard addFits addSupply addOwner addCredit addCollect {a} {load} {b}\n")
    else:
        yield part("Owner", stop, load)
        yield part("Funds", load+1, jump, indexed)
        yield part("Debit", jump, a, indexed)
        yield part("Supply", a+1, b)
        yield part("Refund", b+1, end)
        cap = record()
        yield (f"theorem removed : Removal code {bounds(row)} {start} {end} reject{cap} := by\n"
               f"  replay_remove removeGuard removeOwner removeFunds removeDebit removeSupply removeRefund {load} {a} {b}\n")


def liquidity_prices(costs):
    return "def lpCosts : IR.Auto.ServiceLiquidityEntry.Costs where\n" + "\n".join(
        f"  {name} := {fee}" for name, fee in costs.items())


def dispatch(plan, labels):
    rows = market.entries(plan)
    mode = market.bucket.choose([tag for tag, _ in rows.values()], True)
    pick = "." + mode if isinstance(mode, str) else f".divisor {mode}"
    methods = ", ".join(f"⟨{tag}, {labels[name]}⟩" for name, (tag, _) in rows.items())
    # Use the original declaration order independently of the physical table.
    targets = ", ".join(f"({json.dumps(row['name'])}, {labels[row['name']]})"
                        for row in plan["surface"]["abi"])
    return f"""def plan : IR.Bucket.Plan := ⟨{pick}, [{methods}], some {labels['receive']}, .indexed⟩
def targets : IR.Auto.ServiceReplay.Targets := [{targets}]

theorem dispatch : IR.Auto.ServiceReplay.Certificate raw DSL.Exchange.Full.imports code plan targets {labels['receive']} where
  parsed := by native_decide
  checked := by native_decide
  enabled := rfl

theorem validReject : reject ∈ EVM.jumpdests code :=
  (IR.GatedBucket.installed dispatch.checked).gate.valid
"""


def prelude(source, plan, code, labels, *, init=None, bound=False):
    if init is None:
        init = market.lp.creation({"slots": [], "initial": []}, {}, code)
    if not code or not init.endswith(code):
        raise ValueError("constructor must include the proposed runtime verbatim")
    imports = f"import {MODULE}\nimport {ROUTER}\nimport {BOOT}"
    if bound:
        # The independent request supplies all literals once. Reusing them
        # avoids reducing String.toUTF8 to compare a long list byte by byte.
        imports = "import Expected\n" + imports
        image = "def code := Request.body\ndef init := Request.boot"
        raw = "def raw : List Nat := Request.actions"
        if "replaySource" in plan:
            # This text is only a witness. The certificate separately
            # elaborates the originals under their own import environment.
            raw = literal("raw", "List Nat", plan["replaySource"].encode("utf-8"))
    else:
        # Use the package verifier's closed numeral-list elaborator. Translating
        # thousands of separate OfNat instances dominates small replay tests.
        image = literal("code", "EVM.Bytes", code) + f"def init : EVM.Bytes := {list(init[:-len(code)])} ++ code"
        raw = f"def raw : List Nat := {json.dumps(source, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat"
    header = f"""-- Generated by scripts/market_replay.py.
{imports}

namespace Hence.Candidate
set_option maxRecDepth 32000
{image}
def reject : Nat := {labels['reject']}
theorem destinations : EVM.jumpdests code = {jumpdests(code)} := by native_decide
"""
    spec = f"""open EVM Market.Liquidity.Replay
set_option maxHeartbeats 5000000

{raw}

"""
    return "\n".join([header, spec, dispatch(plan, labels)])


OPS = read_blocks.OPS


def _target(conditional):
    # The checked entry gate already establishes the common reject target.
    # Unification checks the actual PUSH value at each guard. Ordinary jumps
    # and split paths may have other destinations and keep their own proof.
    return "validReject" if conditional else "(by rw [destinations]; decide)"


def _fork(guard, pc, index, timed=False):
    kind = "TimedPath" if timed else "CheckedPath"
    return [f"  refine {kind}.fork (by simp) ?_ ?_",
            "  · intro needed", f"    {guard}", f"  intro ok{pc}_{index}"]


def _guard_step(rule, timed):
    if timed:
        return f"  refine TimedPath.first ({rule}) (by decide) ?_"
    return f"  refine CheckedPath.step ({rule}) ?_"


def _cached_guard(shape, pc, guard, timed):
    """Replay one closed byte check in maximal single-exit blocks."""
    start, steps = 0, []
    for index, op in enumerate(shape):
        if op not in (0x56, 0x57):
            continue
        part = shape[start:index+1]
        if part not in read_blocks.HOT:
            return None
        facts = "facts"
        if index + 1 < len(shape):
            steps.append(f"  obtain ⟨part, facts⟩ := ReadPath.splitBlock {len(part)} facts")
            facts = "part"
        rule = f"ReadPath.{read_blocks.name(part)} {facts} {_target(op == 0x57)} (by simp)"
        steps.append(_guard_step(rule, timed))
        if op == 0x57:
            steps.extend(_fork(guard, pc, index, timed))
        start = index + 1
    return steps if start == len(shape) else None


def entry_steps(pc, ops, *, reach=False, guard=None, load=None, fallthrough=None, arguments=None, timed=False):
    """One closed bytes check, followed by symbolic execution with its facts."""
    gas, proof, facts, span = 0, [], [], []
    if arguments is not None:
        # Put the expected offsets in the byte check. This also keeps Lean
        # from normalising 32 symbolic calldata bytes during unification.
        ops = list(ops)
        for pos, offset in zip((i for i, op in enumerate(ops) if op == "arg"), arguments, strict=True):
            if pos == 0 or not isinstance(ops[pos - 1], tuple):
                raise ValueError("expected an immediate calldata offset")
            ops[pos - 1] = (ops[pos - 1][0], offset)

    def reach_step(rule):
        return f"BoundedReach.step {rule} (by decide)" if timed else f"Reach.step {rule}"

    for index, op in enumerate(ops):
        name = f"op{index}"
        if guard is not None:
            name = "facts" + ".2" * index + ".1"
        facts.append(name)
        if type(op) is int or isinstance(op, tuple):
            width, op = op if isinstance(op, tuple) else (1, op)
            span.append(f".lit {width} {op}")
            param = f"v{index}"
            if guard is not None:
                name, param = name + ".1", name + ".2"
            facts[-1] = f"⟨{name}, {param}⟩"
            push = f"push{width} {op}" if width <= 4 else f"pushWord {width} {op} (by decide)"
            fee, apply = 3, f"{push} {name} {param}"
        else:
            byte, fee = OPS[op]
            span.append(f".op {byte}")
            apply = f"{op} {name}"
            if op == "load":
                if not load:
                    raise ValueError("MLOAD requires a proved memory bound and value")
                apply += " " + load
            if op in ("branch", "jump"):
                apply += " " + _target(op == "branch" and fallthrough is None)
        gas += fee
        if guard is not None:
            proof.append(_guard_step(f"ReadPath.{apply} (by simp)", timed))
            if op == "branch":
                proof.extend(_fork(guard, pc, index, timed))
            continue
        if reach:
            rule = f"(ReadPath.{apply} (by simp))"
            proof.append(f"  refine {reach_step(rule)} ?_")
            continue
        proof.append(f"  refine ReadPath.first (ReadPath.{apply} (by simp)) (by decide) ?_")
        if op == "branch" and fallthrough:
            proof.append(f"  {fallthrough}")
    if guard is None and ops[-1] not in ("branch", "jump"):
        raise ValueError("entry does not end at a branch or jump")
    predicate = f"IR.Region.sees code {pc} [{', '.join(span)}] = true"
    shape = bytes(0x60 if type(op) is int else 0x5f + op[0] if isinstance(op, tuple)
                  else OPS[op][0] for op in ops)
    if guard is not None:
        cached = _cached_guard(shape, pc, guard, timed)
        if cached:
            return gas, predicate, "\n".join(cached)
    elif shape in read_blocks.HOT and fallthrough is None:
        rule = f"(ReadPath.{read_blocks.name(shape)} facts {_target(shape[-1] == 0x57)} (by simp))"
        step = reach_step(rule) if reach else f"ReadPath.first {rule} (by decide)"
        return gas, predicate, f"  refine {step} ?_"
    return gas, predicate, "\n".join([
        "  simp only [IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq] at facts",
        *([f"  obtain ⟨{', '.join(facts)},_⟩ := facts"] if guard is None else []), *proof])


def admission(plan, labels):
    """Bind every first branch to its parsed name, calldata width and payment rule."""
    basic, paid, proofs = [], [], []
    for row in plan["surface"]["abi"]:
        name, size = row["name"], row["size"]
        entry, stop = labels[name], labels[name + ".body"]
        fields = f"{json.dumps(name)}, {entry}, {size}"
        if name not in plan["payable"]:
            fee = 18 if size == 4 else 29
            basic.append(f"⟨{fields}, false, none, {stop}, {fee}⟩")
            continue
        before = "none"
        ops = ["dest", "pop", size, "size", "lt"]
        simplify = "Proof.flag_zero"
        if name == plan["liquidity"]["issue"]["name"]:
            deadline, _ = market.liquidity_guards(plan["liquidity"])
            before = f"some {deadline}"
            ops.extend(["timestamp", 4 + 32*deadline, "arg", "gt", "iszero", "lor"])
            simplify += ", Nat.or_eq_zero_iff, and_comm"
        fee, span, steps = entry_steps(entry, [*ops, labels["reject"], "branch"])
        key = f"paid{len(paid)}"
        paid.append(key)
        proofs.append(f"""def {key} : Header := ⟨{fields}, true, {before}, {stop}, {fee}⟩
theorem {key}_bytes : {span} := by native_decide
theorem {key}_checked : {key}.Checked code reject := by
  intro d sig long
  have facts := {key}_bytes
  simp only [{key}, Header.accepts]
{steps}
  simp [{simplify}]
  exact ReadPath.refl _
""")
    paths = "\n".join(f"    · exact {k}_checked" for k in paid)
    return f"""section
open IR.Auto.ServiceReplay World.Execution
def unpaid : List Header := [{", ".join(basic)}]
theorem standard : unpaid.all (basic code reject) = true := by native_decide
{''.join(proofs)}
def gates : List Header := unpaid ++ [{', '.join(paid)}]
theorem admission : Admission raw DSL.Exchange.Full.imports code plan targets {labels['receive']} gates where
  router := dispatch
  matched := by native_decide
  distinct := by native_decide
  paths := by
    intro h mem
    rcases List.mem_append.mp mem with left | right
    · exact basic_sound (IR.GatedBucket.deny dispatch.checked) (List.all_eq_true.mp standard h left)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at right
    rcases right with {" | ".join(["rfl"] * len(paid))}
{paths}
end
"""


def routed_decoder(key, route, types, start, finish, code, *, timed=False):
    """Address narrowing can be interleaved with any checked guards before
    the first external call. Keep the exact stack for the guarded continuation.
    """
    pc = start
    blocks, current = [], []
    for op in market_trades.block(code, start, OPS, finish):
        current.append(op)
        if op == "branch":
            blocks.append((pc, current))
            pc += sum(op[0] + 1 if isinstance(op, tuple) else 1 for op in current)
            current = []
    if current or pc != finish:
        raise ValueError("incomplete guarded route decoder")
    checks, steps, *fees = market_trades.guarded_steps(key, blocks, entry_steps, timed=timed)
    target = route["target"]
    recipient = "d.caller" if route["recipient"] is None else f"arg d {route['recipient']}"
    conditions = market_trades.guards(route["guards"])
    start_frame = f"code d ⟨{start},[],[]⟩ (fits {key}.types d.input ∧ {key}.extra d)"
    stop_frame = f"{finish} reject [arg d {target}, {recipient}]"
    guarded = f"theorem {key}_guarded (d : Snapshot) :\n    CheckedPath {start_frame}\n      {stop_frame}"
    claim, forget = guarded, ""
    if timed:
        gas, = fees
        claim = f"""def {key}_cost : Nat × Nat := ({start}, {gas})
theorem {key}_timed (d : Snapshot) : TimedPath {start_frame} {stop_frame} {gas}"""
        forget = f"{guarded} := ({key}_timed d).forget\n"
    return f"""def {key} : Decoder := ⟨{json.dumps(route['name'])}, {types}, {start}, {finish}, {conditions}⟩
{checks}
{claim} := by
  simp [{key},fits,IR.ServiceRoute.values,Decoder.extra,passes,Guard.holds,arg,
    List.range_succ,DSL.Ty.fits,full,-Nat.reducePow]
{steps}
{forget}theorem {key}_checked : {key}.Checked code reject :=
  fun d => ({key}_guarded d).reach (by simp)
"""


def decoder_blocks(row, reject, first):
    """Recover the type-specific entry prefix without relying on external names."""
    types = row["canonical"].split("(", 1)[1].removesuffix(")").split(",")
    types = [{"uint256": "uint", "address": "address"}[ty] for ty in types if ty]
    slots = [i for i, ty in enumerate(types) if ty == "address"]
    clean = ["dup1", 160, "shr", reject, "branch"]
    blocks = []
    if len(slots) == 2:
        a, b = (4+32*i for i in slots)
        prefix = ([1, b, "arg", a, "arg", "dup2", "dup2"] if len(types) > 2
                  else [a, "arg", b, "arg", "dup2"])
        blocks.append([*prefix, "lor", 160, "shr", reject, "branch"])
    elif len(slots) == 1:
        start = ["zero"] if first == 0x5f else []
        blocks.append([*start, 4+32*slots[0], "arg", *clean])
    elif slots:
        raise ValueError("unsupported ABI prefix")
    return "[" + ", ".join("." + ty for ty in types) + "]", blocks


def decoding(plan, code, labels, *, timed_routes=False, metered=False):
    """Meter each decoder once, even when it doubles as the first guard of a route."""
    timed_routes = metered or timed_routes
    done = "BoundedReach.done" if metered else "Reach.done"
    fees, rows = [], []
    routes = {r["name"]: r for r in plan["routes"]}
    keys, proofs = [], []
    for i, row in enumerate(plan["surface"]["abi"]):
        name, key = row["name"], f"decode{i}"
        start = pc = labels[name + ".body"]
        types, blocks = decoder_blocks(row, labels["reject"], code[start])
        if name in routes:
            keys.append(key)
            proofs.append(routed_decoder(key, routes[name], types, start, labels["acquire_" + name], code,
                                         timed=timed_routes))
            fees.append(f"{key}_cost.2")
            rows.append(f"({key}_timed d).bounded (by simp)")
            continue
        body, total = [], 0
        for j, block in enumerate(blocks):
            cost, span, steps = entry_steps(pc, block, reach=True, timed=metered)
            total += cost
            pc += sum(2 if type(op) is int else 1 for op in block)
            proofs.append(f"theorem {key}_block{j} : {span} := by native_decide")
            body.extend([f"  have facts := {key}_block{j}", steps])
            rules = "Proof.flag_zero" if "eq" in block else "narrow"
            if "lor" in block:
                rules += ", Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff"
            body.append(f"  simp [{rules}, -Nat.reducePow]")
            if j + 1 < len(blocks):
                # simp turns the flag_zero test into a positive equality with flipped arms.
                denied = "isTrue" if "eq" in block else "isFalse"
                body.extend(["  split", f"  case {denied} h => simp [h, -Nat.reducePow] <;> exact {done} (by simp)",
                             "  rename_i accepted" + str(j),
                             f"  simp [accepted{j}, -Nat.reducePow]"])
        body.append(f"  exact {done} (by simp)")
        simp = [key, "fits", "IR.ServiceRoute.values", "Decoder.extra", "passes", "DSL.Ty.fits", "-Nat.reducePow"]
        if types != "[]":
            simp.append("List.range_succ")
        if ".uint" in types:
            simp.append("full")
        steps = "\n".join(body)
        keys.append(key)
        fees.append(str(total))
        rows.append(f"{key}_metered d")
        claim = (f"{key}_metered : {key}.Metered code reject {total}" if metered
                 else f"{key}_checked : {key}.Checked code reject")
        proofs.append(f"""def {key} : Decoder := ⟨{json.dumps(name)}, {types}, {start}, {pc}, []⟩
theorem {claim} := by
  intro d
  simp [{', '.join(simp)}]
{steps}
""")
    cases = f"""by
    intro r mem
    simp only [readers, List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with {" | ".join(["rfl"] * len(keys))}"""
    costs = ""
    if metered:
        paths = "\n".join(f"    · exact fun d => ({term}).weaken (by decide +kernel)" for term in rows)
        costs = f"""def refusalCap : Nat := [{', '.join(fees)}].foldr max 0
theorem refusalCosts : DeniedCosts code plan readers refusalCap := {cases}
{paths}
"""
        evidence = "fun r mem => (refusalCosts r mem).forget"
    else:
        evidence = cases + "".join(f"\n    · exact {key}_checked" for key in keys)
    return f"""section
open IR.Auto.ServiceReplay World.Execution
attribute [local irreducible] CheckedPath{" TimedPath" if timed_routes else ""}{" BoundedReach" if metered else ""}
set_option linter.unusedSimpArgs false
{chr(10).join(proofs)}
def readers : List Decoder := [{', '.join(keys)}]
{costs}theorem decoding : Decoding raw DSL.Exchange.Full.imports code plan targets {labels['receive']} gates readers where
  admission := admission
  linked := by native_decide
  distinct := by native_decide
  paths := {evidence}

theorem invalidCall {{p : DSL.Service.Program}} (source : DSL.Service.Translation raw DSL.Exchange.Full.imports p)
    {{j : State}} {{f : World.Frame}} (installed : j.ledger.code f.codeAt = code)
    (ordinary : World.Calls.precompile f.codeAt = false)
    (invalid : IR.ServiceRoute.route p (World.Pure.input f) = (.invalid,[])) :
    ∃ gas, World.Execution.run j f =
      if f.gas < gas then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - gas,[]⟩ :=
  decoding.rejects source installed ordinary invalid
end
"""


def pricing(init, code):
    base = 53000 + inventory_profile.calldata(init) + 2 * ((len(init) + 31) // 32)
    total = inventory_profile.creation({"initial": []}, init, code)
    return base, total


def certificate(source, plan, code, labels, *, init=None, standalone=True):
    if init is None:
        init = market.lp.creation({"slots": [], "initial": []}, {}, code)
    base, total = pricing(init, code)
    add, remove = (plan["liquidity"][key] for key in ("issue", "burn"))
    costs = {}
    storage = [*fragments(code, labels, add, "add", costs=costs),
               *fragments(code, labels, remove, "remove", costs=costs)]
    names = f"{json.dumps(add['name'])} {json.dumps(remove['name'])}"
    strict, amount = plan["liquidity"]["floor"]
    floor = f"⟨{str(strict).lower()}, {amount}⟩"
    spec = f"""theorem parsed : Source raw {bounds(add)} {bounds(remove)} {names} {floor} = true := by native_decide
"""
    install_type = f"IR.Auto.ServiceReplay.Installation init code {base} {total}"
    creation = f"""theorem image : IR.Auto.ServiceReplay.installs init code {base} {total} = true := by native_decide
theorem creation : {install_type} := IR.Auto.ServiceReplay.installation image
"""
    settlement = f"""Market.Liquidity.Replay.Certificate raw code {bounds(add)} {bounds(remove)}
    {labels['addPriced']} {labels['collect']} {labels['issued']} {labels['removePriced']}
    {labels['refundShares']} reject {names} {floor}"""
    theorem = f"""theorem settlement : {settlement} :=
  ⟨parsed, ⟨rfl, rfl, rfl, rfl⟩, added.forget, removed.forget⟩
"""
    stages = f"""
{liquidity_prices(costs)}

def witness : Market.Replay.Witness where
  plan := plan
  targets := targets
  receiver := {labels['receive']}
  gates := gates
  readers := readers
  refusalCap := refusalCap
  floor := {floor}
  lpLayout := liquidityLayout
  lpCosts := lpCosts
  quotes := quotes
  trades := trades
  guardCosts := guardCosts
  locks := locks
  priceSites := priceSites
  limits := ⟨{labels['payToken']}, {labels['payEth']}, {labels['refundExcess']}, directRules⟩
  query := {labels['query']}
  reply := {labels['reply']}
  priceExit := {labels['priceExit']}
  perform := {labels['perform']}
  transferGas := {labels['transferGas']}
  tokenPaid := {labels['tokenPaid']}
  sendEth := {labels['sendEth']}
  collect := {labels['collect']}
  ethPaid := {labels['ethPaid']}
  done := {labels['done']}
  hops := hops
  routeCosts := routeCosts
  routePrices := routePrices
  find := {labels['find']}
  peerSites := peerSites
  settlements := settlements
  factoryGas := {labels['factoryGas']}
  registry := {labels['registry']}
  peerQuote := {labels['peerQuote']}
  peerInput := {labels['peerInput']}
  peerOutput := {labels['peerOutput']}
  adds := {bounds(add)}
  removes := {bounds(remove)}
  acquireFirst := {labels['acquireFirst']}
  payShares := {labels['payout']}
  addReserve := {market_proportion.site(labels, True)}
  removeReserve := {market_proportion.site(labels, False)}
  removed := {labels['removed']}
  addPriced := {labels['addPriced']}
  issued := {labels['issued']}
  removePriced := {labels['removePriced']}
  refundShares := {labels['refundShares']}
  issueName := {json.dumps(add['name'])}
  burnName := {json.dumps(remove['name'])}

theorem imageChecks : World.Execution.Coverage.accepts code = true ∧
    IR.Auto.ServiceLocalRefusal.checks code witness.reject = true := by native_decide

theorem stages : Market.Replay.Stages raw init code {base} {total} witness where
  opcodes := imageChecks.1
  covered := by native_decide
  earlyLinked := by native_decide
  entry := IR.Auto.ServiceReplay.entry creation decoding
  views := views
  refusalCosts := refusalCosts
  updates := updates
  prices := prices.execution
  direct := direct.execution
  guardTiming := guardTiming
  directLimits := by native_decide
  settlement := ⟨payout, directEth⟩
  routed := routed.execution
  routeTiming := routeTiming
  routeLimits := routeLimits
  routedBounds := by decide +kernel
  factory := factoryLookup
  seed := seed
  peerQuote := peerQuote
  routedPrice := routedPrice
  payment := peerPayment
  lpPrice := lpPrice
  moreIssueAt := IR.Auto.ServiceMoreIssue.certifyAt lpPrice added addGuard addFits directEth.charge liquidityLogs
  redemptionAt := IR.Auto.ServiceRedemption.certifyAt lpPrice removed removeGuard removeOwner removeFunds
    (by native_decide) liquidityPay
  lpSource := lpSource
  lpGuards := by native_decide
  lpLinked := by native_decide
  lpPaths := liquidityEntryPaths
  lpPay := liquidityPay
  liquidity := settlement
"""
    bundle = f"""
namespace Hence.Request
open Candidate
theorem delivered : Market.Replay.Certified DSL.LP.raw DSL.Exchange.raw raw init code {base} {total} :=
  (stages.verify.deliver (DSL.Exchange.Full.Sources.reference raw)).certify
end Hence.Request
"""
    extra = "\n".join(f"import {module}" for module in REPLAY_MODULES)
    proof = "\n".join([extra, prelude(source, plan, code, labels, init=init, bound=not standalone), creation,
                       admission(plan, labels), decoding(plan, code, labels, metered=True),
                       market_views.views(plan, code, labels), market_updates.generate(plan, code, labels),
                       market_quotes.generate(plan, code, labels), market_reserve.generate(plan, code, labels),
                       market_price_inputs.generate(plan, code, labels),
                       market_price_limits.generate(plan, code, labels),
                       market_payout.generate(plan, code, labels), market_pay_eth.generate(plan, code, labels),
                       market_trades.generate(plan, code, labels, OPS, entry_steps),
                       market_routes.generate(plan, code, labels, OPS, entry_steps, timed=True),
                       market_find.generate(plan, code, labels), market_seed.generate(plan, code, labels),
                       market_peer_quote.generate(plan, code, labels),
                       market_routed_price.generate(plan, code, labels),
                       market_peer_payment.generate(plan, code, labels), market_completion.generate(plan, code, labels),
                       market_direct_eth.generate(plan, code, labels),
                       market_proportion.generate(plan, code, labels, OPS, entry_steps),
                       market_liquidity_entry.generate(plan, code, labels, OPS, entry_steps),
                       market_liquidity_logs.generate(plan, code, labels),
                       market_liquidity_pay.generate(plan, code, labels), spec,
                       *storage, theorem, stages, "end Hence.Candidate\n"])
    if not standalone:
        return proof
    return auto_trust.instrument(proof + bundle, "native", ("Candidate",))[0]


def audit(result):
    output = result.stdout + result.stderr
    report = auto_trust.Audit("native", ("Candidate",))
    report.collect(verify.delivered_axioms(output), output, output)
    return report.report


def check(text):
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / "Settlement.lean"
        path.write_text(text)
        return lake_build.run(ROOT, "env", "lean", "--trust=0", "-j3", str(path),
                              check=True, text=True, capture_output=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", default=DEFAULT, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    auto_trust.check_output(args.output, "native")
    source = args.source.read_bytes().decode("utf-8")
    plan, = market.trade_plans([source])
    code, labels, _ = market.link_runtime(plan)
    lake_build.build(MODULE, ROUTER, BOOT, *REPLAY_MODULES)
    text = certificate(source, plan, code, labels)
    try:
        report = audit(check(text))
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout + error.stderr) from error
    auto_trust.publish(args.output, text, report)
    print("Market linked slices verified (Lean + native_decide). Includes creation, dispatch, local methods, "
          "quotes, direct and routed swaps, LP settlement, storage history and successful return bytes. "
          "Every successful entry satisfies Program.admits. Full lifetime behavior, failure coverage and gas "
          "sufficiency remain outside this certificate.")


if __name__ == "__main__":
    main()
