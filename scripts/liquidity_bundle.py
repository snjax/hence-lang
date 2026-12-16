"""Check the LiquidityMarket release statement before the independent Git rebuild.

Read data only. Never import Python or elaborate Lean from the supplied archive.
The rebuild checks the proofs, traces, native claims and computed gas budgets.
"""
import json
import re
from itertools import combinations

NAME = "LiquidityMarket"
SOURCE = f"examples/fixed/{NAME}.lean"
RULES = f"examples/fixed/{NAME}.rules"
CLIENT = f"{NAME}/package"
PROOF = f"{NAME}/RoleLink.lean"
REPORT = PROOF + ".trust.json"
PACKAGE = ("Expected.lean", "Certificate.lean", "Request.lean", "creation.hex",
           "runtime.hex", "abi.json", "assumptions.json", "trust.json")
TOKENS = ("coinX", "coinY", "shares")
PAIRS = tuple(combinations(TOKENS, 2))
LIQUIDITY = (("add", "addLiquidity"), ("remove", "removeLiquidity"))
READS = ("quoteX(uint256)", "quoteY(uint256)")
MOVES = ("seed(uint256,uint256)", "addLiquidity(uint256,uint256,uint256)",
         "removeLiquidity(uint256,uint256,uint256)", "sellX(uint256,uint256)", "sellY(uint256,uint256)")
NS = "_root_.LiquidityMarket"
THEOREM = "FormalEVM.Request.delivered"


def _sources(source, proof):
    """Hash the transitive FormalEVM imports. Lean imports come from the pinned toolchain."""
    from release import TOKEN_IMAGES, sha
    hashes = {}
    todo = [SOURCE, RULES, "lean-toolchain", *TOKEN_IMAGES]

    def imports(text):
        for module in re.findall(r"^[ \t]*(?:public\s+)?import\s+([^\n]+)", text, re.M):
            if not re.fullmatch(r"(?:FormalEVM|Lean)(?:\.\w+)*", module):
                raise ValueError(f"Unexpected LiquidityMarket import {module!r}")
            if module.startswith("FormalEVM"):
                todo.append(module.replace(".", "/") + ".lean")

    imports(proof)
    while todo:
        name = todo.pop()
        if name not in hashes:
            path = source / name
            if path.is_symlink() or not path.is_file():
                raise ValueError(f"Missing or invalid LiquidityMarket input {name}")
            data = path.read_bytes()
            hashes[name] = sha(data)
            if name.endswith(".lean"):
                imports(data.decode())
    return hashes


def _abi():
    word = dict(name="", type="uint256")
    rows = [dict(type="constructor", inputs=[dict(name="", type="address")] * 3,
                 stateMutability="nonpayable")]
    for signature in ("totalShares()", *MOVES[:3], *READS, *MOVES[3:]):
        view = signature in READS or signature == "totalShares()"
        rows.append(dict(name=signature.partition("(")[0], type="function",
                         inputs=[word] * signature.count("uint256"), outputs=[word] if view else [],
                         stateMutability="view" if view else "nonpayable"))
    return rows


def _conditions():
    """The ABI-only client still needs its own exact ordered request manifest."""
    x, y, lp = range(3)
    supply, n, first, second = ["slot", 3], ["arg", 0], ["arg", 1], ["arg", 2]
    zero, one = ["lit", 0], ["lit", 1]

    def t(i):
        return ["temp", i]

    def balance(target):
        return dict(target=target, tag=0x70a08231, args=["self"], signature="balanceOf(address)")

    def pull(target, amount, **kw):
        return dict(target=target, tag=0x23b872dd, signature="transferFrom(address,address,uint256)",
                    args=["sender", "self", amount], **kw)

    def send(target, amount, **kw):
        return dict(target=target, tag=0xa9059cbb, signature="transfer(address,uint256)",
                    args=["sender", amount], **kw)

    def action(i, start, *rest, **kw):
        sig = MOVES[i]
        return dict(start, name=sig.partition("(")[0], types=["uint256"] * sig.count("uint256"),
                    reads=[0, 1] if i < 3 else [0, 1, 3], following=list(rest), writes=[], **kw)

    def effect(result, *tests):
        return dict(writes=[[3, result]], tests=list(tests), logs=[])

    def deposit(reserve, j):
        return [["mul", n, t(reserve)], ["div", t(j), supply], ["mul", t(j+1), supply],
                ["sub", t(j), t(j+2)], ["add", t(j+3), one], ["div", one, t(j+4)],
                ["sub", one, t(j+5)], ["add", t(j+1), t(j+6)]]

    add = deposit(0, 2) + deposit(1, 10) + [["le", t(9), first], ["le", t(17), second]]
    remove = [["mul", n, t(0)], ["div", t(2), supply], ["mul", n, t(1)], ["div", t(4), supply],
              ["lt", zero, t(3)], ["lt", zero, t(5)], ["le", first, t(3)], ["le", second, t(5)]]
    calls = [
        action(0, balance(lp), dict(target=lp, tag=0x18160ddd, signature="totalSupply()", args=[]),
               pull(x, "arg0", before=[["eq", t(0), t(1)]]), pull(y, "arg1"), send(lp, "arg0"),
               before=[["eq", supply, zero], ["lt", zero, n], ["lt", zero, first]], effect=effect(n)),
        action(1, balance(x), balance(y), pull(x, "temp9", before=add), pull(y, "temp17"), send(lp, "arg0"),
               before=[["lt", zero, supply], ["lt", zero, n]], effect=effect(t(18), ["add", supply, n])),
        action(2, balance(x), balance(y), pull(lp, "arg0", before=remove), send(x, "temp3"), send(y, "temp5"),
               before=[["lt", zero, n], ["le", n, supply]], effect=effect(t(6), ["sub", supply, n])),
    ]

    def price(amount, j):
        return [["mul", amount, ["lit", 997]], ["mul", t(j), t(1)], ["mul", t(0), ["lit", 1000]],
                ["add", t(j+2), t(j)], ["div", t(j+1), t(j+3)]]

    positive = [["lt", zero, t(0)]]
    payment = [["sub", t(2), t(0)], *price(t(3), 4), ["lt", zero, t(8)], ["le", first, t(8)]]
    static = []
    for src, dst in ((x, y), (y, x)):
        read = dict(method="balanceOf", tag=0x70a08231, args=["self"])
        static.append(dict(read, target=src, name=READS[src].partition("(")[0], inputs=1, before=[],
                           types=["uint256"], following=[dict(read, target=dst, before=positive)],
                           after=price(n, 2), result=t(6), output=None))
        calls.append(action(3+src, balance(src), dict(balance(dst), before=positive), pull(src, "arg0"),
                            balance(src), send(dst, "temp8", before=payment)))
    return dict(profile="abi-only", requires="Coverage.SupportedSeries", totality="Timed.TotalWithPeers",
                acknowledgement="true-only", staticcalls=static, calls=calls,
                sequenceReads="reads indexes STATICCALL steps from zero, each returns one uint256")


def _funding(body):
    values = re.findall(r"^      = some (\[[0-9, ]*\])(?: ∧)?$", body, re.M)
    if len(values) != 2:
        raise ValueError("Missing or ambiguous LiquidityMarket funding")
    limits = {}
    for signatures, text in zip((READS, MOVES), values, strict=True):
        amounts = json.loads(text)
        if text != str(amounts) or len(amounts) != len(signatures) or any(n <= 0 for n in amounts):
            raise ValueError("Invalid LiquidityMarket frame costs")
        limits.update(zip(signatures, amounts, strict=True))
    return limits


def _headers(actions):
    """The pricing checks must use the ABI of each actual call in order."""
    def fields(types):
        prefix = "FormalEVM.DSL.Fixed.Field.scalar FormalEVM.DSL.Fixed.Atom."
        return "[" + ", ".join(prefix + name for name in types) + "]"

    def header(row):
        name = row.get("method") or row["signature"].partition("(")[0]
        view = name in ("totalSupply", "balanceOf")
        inputs = dict(totalSupply=[], balanceOf=["address"], transfer=["address", "uint"],
                      transferFrom=["address", "address", "uint"])[name]
        outputs = ["uint" if view else "bool"]
        return (f'{{ name := "{name}", inputs := {fields(inputs)}, outputs := {fields(outputs)}, '
                f'view := {str(view).lower()} }}')

    groups = ["[" + ", ".join(header(c) for c in [a, *a["following"]]) + "]" for a in actions]
    return "[" + ", ".join(groups) + "]"


def _facts(root, proof_hash, limits, assumptions):
    from release import token_dependencies
    base, full = root / CLIENT / "trust.json", root / REPORT
    client = token_dependencies(base)
    linked = token_dependencies(full, proof_hash)
    reports = [json.loads(path.read_bytes()) for path in (base, full)]
    fields = {"policy", "theorem", "standard", "additional"}
    if set(reports[0]) != fields or set(reports[1]) != fields | {"sourceProofSHA256"}:
        raise ValueError("Unexpected LiquidityMarket report fields")
    rows, facts = (r["additional"] for r in reports)
    tags = ["certified", "destinations", "entries", "entries", "entries", "selector0", "wired"]
    roles = ["catalog", "effects0", "effects1", "effects2", *(["schedule"] * 4), "serves0", "serves1", "serves2"]
    expected = [f"FormalEVM.FixedRequest.{tag}" for tag in tags] + [f"FormalEVM.RoleLink.{tag}" for tag in roles]
    if (len(client) != len(tags) or facts[:len(rows)] != rows or len(set(linked)) != len(expected)
            or [name.partition("._native.native_decide.")[0] for name in linked] != expected
            or any(not re.search(r"\._native\.native_decide\.ax_\d+_\d+$", name) for name in linked)
            or any(set(row) != {"name", "claim", "provider"} or not isinstance(row["claim"], str)
                   for row in facts)):
        raise ValueError("Unexpected LiquidityMarket client, catalog, token or funding dependencies")
    # Bind the roles, signatures, traces and budgets before independent replay.
    claims = [" ".join(r["claim"].split()) for r in facts[len(rows):]]
    catalog = "FormalEVM.IR.Auto.Batch.Timed.Calls.checkRoles FormalEVM.Request.roles FormalEVM.Request.images"
    support = "FormalEVM.IR.Auto.Batch.TokenPeer.supports FormalEVM.Request.role"
    local = "FormalEVM.World.Execution.Coverage.localOnly FormalEVM.Request.tokenBody"
    checks = [catalog, *(support + str(i) for i in range(3))]
    if (claims[:4] != [f"decide ({term} = true) = true" for term in checks]
            or claims[-3:] != [f"decide ({local} = true) = true"] * 3):
        raise ValueError("Unexpected LiquidityMarket role claims")
    for i, (sigs, ids, func, traces) in enumerate(((READS, "remoteIds", "readGroupCosts", "remoteTraces"),
                                                  (MOVES, "sendIds", "moveCosts", "callTraces"))):
        selection = f"(FormalEVM.IR.Auto.FrameProof.pick LiquidityMarket.methods FormalEVM.FixedRequest.{ids})"
        costs = [limits[sig] for sig in sigs]
        headers = _headers(assumptions["staticcalls" if i == 0 else "calls"])
        decision = (f"decide (FormalEVM.IR.Auto.Batch.Timed.Calls.{func} FormalEVM.FixedRequest.router "
                    f"{selection} {headers} FormalEVM.FixedRequest.{traces} = some {costs}) = true")
        names = f"decide (List.map (fun x => x.header.canonical) {selection} = {json.dumps(sigs)}) = true"
        if claims[4+i] != names or claims[6+i] != decision:
            raise ValueError("LiquidityMarket schedule differs from native decisions")
    return len(client), len(linked)


def _expected(dsl, boot, code):
    """Keep both public delivery types independent of the compiler and its tactics."""
    return f"""import FormalEVM.IR.Auto.Batch.Mixed
import FormalEVM.IR.Auto.Remote.Replay
import FormalEVM.IR.Auto.Remote.Sequence.Replay
import FormalEVM.IR.Auto.Remote.Sequence.EventReplay
import FormalEVM.Automation.Solver
import FormalEVM.IR.Auto.Batch.Local
import FormalEVM.IR.Auto.Batch.Invariant
import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.IR.Auto.Batch.Layout
import FormalEVM.DSL.Fixed.Json
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.Batch.Infer
{dsl}

namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def slots := flat_slots {NS}.State
def condition : {NS}.State → Prop := declared_invariant LiquidityMarket
def events : List Event := declared_events LiquidityMarket
def abi : Interface := ⟨{NS}.init.inputs, {NS}.methods.map Endpoint.header, events⟩
end FormalEVM.FixedRequest

namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def Delivery : Prop :=
  ∃ p inv router gs ready,
    Timed.Certified {boot} {code} p {NS}.init slots inv router events
      {NS}.methods gs ready ∧
    Timed.TotalWithPeers {boot} {code} p {NS}.init slots inv router
      {NS}.methods gs ready ∧
    (∀ s, inv s → condition s) ∧
    (∀ a s, ready a s → condition a)
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""


def _statement(boot, code, init, peer, limits):
    from release import MARKET_PRODUCTS
    ctor = f"{boot} {code} pc {NS}.init"
    history = f"{ctor} targets images {NS}.methods"
    reads, moves = ([limits[sig] for sig in group] for group in (READS, MOVES))
    statement = f"""
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
def targets (s : {NS}.State) : List Nat := [s.coinX, s.coinY, s.shares]
def addresses (s : {NS}.State) :=
  (infer_targets {NS}.methods using FixedRequest.slots at s) ++
  (infer_call_targets {NS}.methods using FixedRequest.slots at s)
def requests :=
  (infer_interfaces {NS}.methods using FixedRequest.slots) ++
  (infer_call_interfaces {NS}.methods using FixedRequest.slots)
def role0 := infer_role {NS}.State.coinX from addresses with requests
def role1 := infer_role {NS}.State.coinY from addresses with requests
def role2 := infer_role {NS}.State.shares from addresses with requests
def roles := [role0, role1, role2]
def tokenInit : Bytes := {init}
def tokenBody : Bytes := {peer}
def tokenTargets (s : {NS}.State) : List Nat := [s.coinX, s.coinY, s.shares]
def tokenABI := role0 ++ role1 ++ role2
def images := [tokenBody, tokenBody, tokenBody]

def funded (c : Bytes) (router : IR.Bucket.Plan) (inv : {NS}.State → Prop) : Prop :=
  let pre := Eventful.Ready (fun a => Words FixedRequest.slots a ∧ inv a) FixedRequest.slots
  ∃ (ri mi : List Nat) (rt : List Remote.Hint) (mt : List Remote.Sequence.Trace),
    let reads := pick {NS}.methods ri
    let moves := pick {NS}.methods mi
    reads.map (·.header.canonical) = {json.dumps(READS)} ∧
    moves.map (·.header.canonical) = {json.dumps(MOVES)} ∧
    Timed.Calls.readRows c router pre FixedRequest.slots reads rt ∧
    Timed.Calls.moveRows c router pre FixedRequest.slots moves mt ∧
    Timed.Calls.readGroupCosts router reads (infer_read_groups {NS}.methods using FixedRequest.slots) rt
      = some {reads} ∧
    Timed.Calls.moveCosts router moves (infer_call_groups {NS}.methods using FixedRequest.slots) mt
      = some {moves}

def providerLaw : Remote.EffectLaw := fun caller req j f o =>
  TokenPeer.law tokenBody caller req j f o ∨
  TokenPeer.law tokenBody caller req j f o ∨
  TokenPeer.law tokenBody caller req j f o
def answers (s : {NS}.State) (j : World.Execution.State) (f : World.Frame) (tr : Transcript) :=
  Timed.Calls.TokenAnswers s.coinX role0 j f tr ∧
  Timed.Calls.TokenAnswers s.coinY role1 j f tr ∧
  Timed.Calls.TokenAnswers s.shares role2 j f tr
def RoleDelivery : Prop :=
  ∃ pc ic rc gc,
    Timed.Certified {ctor} FixedRequest.slots ic rc
      FixedRequest.events {NS}.methods gc (Views.ready FixedRequest.slots ic) ∧
    (∀ a, ic a → FixedRequest.condition a) ∧
    FixedPeers targets {NS}.methods ∧
    Routes roles targets {NS}.methods ∧
    TokenPeer.Installed tokenInit tokenBody ∧
    Token.Implements tokenBody ∧
    TokenPeer.Effects role0 tokenBody ∧
    TokenPeer.Effects role1 tokenBody ∧
    TokenPeer.Effects role2 tokenBody ∧
    Timed.TokenRoutes tokenABI tokenTargets {NS}.methods ∧
    Timed.TokenThread rc {NS}.methods gc FixedRequest.slots targets images ∧
    Timed.TokenHistory {ctor} targets images ∧
    Timed.DialogueHistory {history} ∧
"""
    for i, (name, src, dst, fee, scale) in enumerate(MARKET_PRODUCTS, 6):
        statement += (f'    Timed.ProductHistory {history} {NS}.methods[{i}] "{name}" '
                      f'{NS}.State.{src} {NS}.State.{dst} {fee} {scale} ∧\n')
    fields = " ".join(f"{NS}.State.{t}" for t in (*TOKENS, "supply"))
    for i, (side, name) in enumerate(LIQUIDITY, 2):
        statement += f'    Timed.LiquidityHistory {history} {NS}.methods[{i}] "{name}" .{side} {fields} ∧\n'
    for left, right in PAIRS:
        statement += f"    Timed.DeployedApart {ctor} {NS}.State.{left} {NS}.State.{right} ∧\n"
    return statement + f"""    funded {code} rc ic ∧
    Interfaces requests {NS}.methods ∧
    Remote.Services providerLaw roles images ∧
    Timed.BoundRoles rc {NS}.methods gc FixedRequest.slots targets images providerLaw ∧
    Timed.ThreadedRoles rc {NS}.methods gc FixedRequest.slots targets images providerLaw ∧
    Timed.BoundAnswers {code} rc {NS}.methods gc FixedRequest.slots
      (Views.ready FixedRequest.slots ic) requests targets answers ∧
    Remote.Supplies roles images ∧
    Timed.TotalWithChecks (fun world ns => Remote.pins world ns images = true)
      {ctor} FixedRequest.slots ic rc {NS}.methods gc
      (Views.ready FixedRequest.slots ic) targets
#eval IO.println ("ABI " ++ FixedRequest.abi.json.compress)
end FormalEVM.Request
"""


def _check_link(package, dsl, proof, images, limits):
    boot, code, init, peer = map(list, images)
    expected = _expected(dsl, boot, code)
    if (package / "Expected.lean").read_bytes() != expected.encode():
        raise ValueError("Unexpected LiquidityMarket client statement or DSL")
    request = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, FixedRequest.certified, FixedRequest.total, fun _ h => h.2, fun _ _ h => h.2.2.2⟩
#print axioms delivered
end FormalEVM.Request
"""
    if (package / "Request.lean").read_bytes() != request.encode():
        raise ValueError("Unexpected LiquidityMarket client binding")
    extra = "import FormalEVM.IR.Auto.Remote.Sequence.RoundUp\n"
    certificate = (package / "Certificate.lean").read_bytes().decode()
    header = extra + "import Expected\n"
    lines = certificate.splitlines()
    declarations = (f"def boot : Bytes := {boot}", f"def code : Bytes := {code}",
                    "def readIds : List Nat := [0]", "def writeIds : List Nat := []",
                    "def remoteIds : List Nat := [4, 5]", "def sendIds : List Nat := [1, 2, 3, 6, 7]")
    if not certificate.startswith(header) or any(lines.count(line) != 1 for line in declarations):
        raise ValueError("Unexpected LiquidityMarket client images or method groups")
    imports = """import FormalEVM.IR.Auto.Remote.Scanned
import FormalEVM.IR.Auto.Batch.RoleValues
import FormalEVM.IR.Auto.Batch.RoleDialogue
import FormalEVM.IR.Auto.InferRoles
import FormalEVM.IR.Auto.Batch.RoleProduct
import FormalEVM.IR.Auto.Batch.RoleLiquidity
import FormalEVM.IR.Auto.Batch.Apart
import FormalEVM.IR.Auto.Batch.Funded
"""
    start = imports + extra + expected + _statement(boot, code, init, peer, limits)
    end = """
end FormalEVM.RoleLink

namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : RoleDelivery := RoleLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    if (not proof.startswith(start + certificate[len(header):] + "\nnamespace FormalEVM.RoleLink\n")
            or not proof.endswith(end)
            or any(proof.count(line) != 1 for line in (
                "def RoleDelivery :", "def funded (", "theorem delivered :",
                "theorem verified : RoleDelivery :=",
                "theorem schedule : funded FixedRequest.code FixedRequest.router FixedRequest.Safe := by"))):
        raise ValueError("Missing or mismatched LiquidityMarket delivery, conditions or certificate")


def record(root, source):
    """Describe the exact claims at root/LiquidityMarket against the Git source tree."""
    from release import FRAME_FUNDING, MARKET_PRODUCTS, TOKEN_IMAGES, market_products, sha
    folder = root / NAME
    package = root / CLIENT
    paths = [root / PROOF, root / REPORT, *(package / name for name in PACKAGE)]
    if (folder.is_symlink() or package.is_symlink() or any(p.is_symlink() or not p.is_file() for p in paths)
            or set(folder.rglob("*")) != {*paths, package}):
        raise ValueError("Unexpected LiquidityMarket bundle layout")
    files = {p.relative_to(root).as_posix(): sha(p.read_bytes()) for p in paths}
    proof = (root / PROOF).read_bytes().decode()
    limits = _funding(proof)
    assumptions = _conditions()
    client, linked = _facts(root, files[PROOF], limits, assumptions)
    for name, obj in (("assumptions.json", assumptions), ("abi.json", _abi())):
        if (package / name).read_bytes() != (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode():
            raise ValueError(f"Unexpected LiquidityMarket {name}")

    rules = [f"token {t}" for t in TOKENS] + [f"distinct {l} {r}" for l, r in PAIRS]
    rules += ["product " + " ".join(row) for row in MARKET_PRODUCTS]
    rules += [f"liquidity {side} {name} coinX coinY shares supply" for side, name in LIQUIDITY]
    if [s for s in (source / RULES).read_text().splitlines() if s.strip()] != rules + ["funded"]:
        raise ValueError("Unexpected LiquidityMarket rules")

    def image(path, prefix=""):
        raw = path.read_bytes()
        value = bytes.fromhex(raw.decode().removeprefix(prefix))
        if not value or raw != (prefix + value.hex() + "\n").encode():
            raise ValueError(f"Invalid LiquidityMarket image {path.name}")
        return value

    boot, code = (image(package / p) for p in ("creation.hex", "runtime.hex"))
    init, peer = (image(source / p, "0x") for p in TOKEN_IMAGES)
    if not boot.endswith(code) or not init.endswith(peer):
        raise ValueError("LiquidityMarket creation and runtime images disagree")
    _check_link(package, (source / SOURCE).read_bytes().decode(), proof, (boot, code, init, peer), limits)
    token = dict(creationSha256=sha(init), runtimeSha256=sha(peer))
    return dict(client=CLIENT, proof=PROOF, report=REPORT, files=files, sources=_sources(source, proof),
                clientImages=dict(creationSha256=sha(boot), runtimeSha256=sha(code)),
                clientAssumptions=assumptions, clientFacts={"native_decide": client},
                roles={k: token.copy() for k in TOKENS}, policy="native", theorem=THEOREM,
                facts={"native_decide": linked}, observations="Timed.TokenThread",
                history="Timed.TokenHistory", dialogue="Timed.DialogueHistory", products=market_products(),
                distinct=[dict(property="Timed.DeployedApart", left=l, right=r) for l, r in PAIRS],
                liquidity=[dict(property="Timed.LiquidityHistory", side=side, method=name, x="coinX", y="coinY",
                                lp="shares", supply="supply", rounding="ceiling" if side == "add" else "floor")
                           for side, name in LIQUIDITY],
                senderOnSuccess="f.sender ≠ f.owner", frameGas=limits,
                funding=FRAME_FUNDING + " Mutable calls also require a nonzero frame owner.",
                assumptions=[
                    "Successful creation, a non-precompile client and direct client calls.",
                    "All three constructor-selected token addresses must satisfy Remote.pins.",
                    "Token accounting and interpreting the reserve replies require Calls.Aligned on "
                    "the initial peer ledger and Calls.Separated for observed keys.",
                    "Liquidity bounds concern successful add and remove transcripts, limits and supply "
                    "updates relative to the two balance replies and the entry supply."],
                availability="Observed reads and transfers include rollback. Success is not guaranteed.")
