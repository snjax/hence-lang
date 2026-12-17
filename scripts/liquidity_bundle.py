"""Check liquidity release statements before the independent Git rebuild.

Read data only. Never import Python or elaborate Lean from the supplied archive.
The rebuild checks the proofs, traces, native claims and computed gas budgets.
"""
import json
import re
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Pool:
    name: str

    def __post_init__(self):
        if self.name not in ("LiquidityMarket", "PoolShares"):
            raise ValueError("Unknown liquidity profile")

    @property
    def local(self):
        return self.name == "PoolShares"

    @property
    def tokens(self):
        return ("coinX", "coinY") if self.local else ("coinX", "coinY", "shares")

    @property
    def pairs(self):
        return tuple(combinations(self.tokens, 2))

    @property
    def source(self):
        return f"examples/fixed/{self.name}.lean"

    @property
    def rules(self):
        return f"examples/fixed/{self.name}.rules"

    @property
    def history(self):
        return "Timed.SharesHistory" if self.local else "Timed.LiquidityHistory"


PACKAGE = ("Expected.lean", "Certificate.lean", "Request.lean", "creation.hex",
           "runtime.hex", "abi.json", "assumptions.json", "trust.json")
LIQUIDITY = (("add", "addLiquidity"), ("remove", "removeLiquidity"))
READS = ("quoteX(uint256)", "quoteY(uint256)")
MOVES = ("seed(uint256,uint256)", "addLiquidity(uint256,uint256,uint256)",
         "removeLiquidity(uint256,uint256,uint256)", "sellX(uint256,uint256)", "sellY(uint256,uint256)")
THEOREM = "FormalEVM.Request.delivered"


def _sources(pool, source, proof):
    """Hash the transitive FormalEVM imports. Lean imports come from the pinned toolchain."""
    from release import TOKEN_IMAGES, sha
    hashes = {}
    todo = [pool.source, pool.rules, "lean-toolchain", *TOKEN_IMAGES]

    def imports(text):
        for module in re.findall(r"^[ \t]*(?:public\s+)?import\s+([^\n]+)", text, re.M):
            if not re.fullmatch(r"(?:FormalEVM|Lean)(?:\.\w+)*", module):
                raise ValueError(f"Unexpected liquidity import {module!r}")
            if module.startswith("FormalEVM"):
                todo.append(module.replace(".", "/") + ".lean")

    imports(proof)
    while todo:
        name = todo.pop()
        if name not in hashes:
            path = source / name
            if path.is_symlink() or not path.is_file():
                raise ValueError(f"Missing or invalid liquidity input {name}")
            data = path.read_bytes()
            hashes[name] = sha(data)
            if name.endswith(".lean"):
                imports(data.decode())
    return hashes


def _abi(pool):
    word = dict(name="", type="uint256")
    rows = [dict(type="constructor", inputs=[dict(name="", type="address")] * len(pool.tokens),
                 stateMutability="nonpayable")]
    if pool.local:
        rows.append(dict(name="balanceOf", type="function", stateMutability="view",
                         inputs=[dict(name="", type="address")], outputs=[word]))
    for signature in ("totalShares()", *MOVES[:3], *READS, *MOVES[3:]):
        view = signature in READS or signature == "totalShares()"
        rows.append(dict(name=signature.partition("(")[0], type="function",
                         inputs=[word] * signature.count("uint256"), outputs=[word] if view else [],
                         stateMutability="view" if view else "nonpayable"))
    return rows


def _conditions(pool):
    """The ABI-only client still needs its own exact ordered request manifest."""
    x, y, lp = range(3)
    supply, n, first, second = ["slot", len(pool.tokens)], ["arg", 0], ["arg", 1], ["arg", 2]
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
        if i != 0 or not pool.local:
            kw["reads"] = [0, 1] if i < 3 else [0, 1, 3]
        return dict(start, name=sig.partition("(")[0], types=["uint256"] * sig.count("uint256"),
                    following=list(rest), writes=[], **kw)

    def effect(result, *tests):
        return dict(writes=[[3, result]], tests=list(tests), logs=[])

    def deposit(reserve, j):
        return [["mul", n, t(reserve)], ["div", t(j), supply], ["mul", t(j+1), supply],
                ["sub", t(j), t(j+2)], ["add", t(j+3), one], ["div", one, t(j+4)],
                ["sub", one, t(j+5)], ["add", t(j+1), t(j+6)]]

    add = deposit(0, 2) + deposit(1, 10) + [["le", t(9), first], ["le", t(17), second]]
    remove = [["mul", n, t(0)], ["div", t(2), supply], ["mul", n, t(1)], ["div", t(4), supply],
              ["lt", zero, t(3)], ["lt", zero, t(5)], ["le", first, t(3)], ["le", second, t(5)]]
    seed_guard = [["eq", supply, zero], ["lt", zero, n], ["lt", zero, first]]
    add_guard = [["lt", zero, supply], ["lt", zero, n]]
    if pool.local:
        caller = ["slot", 3]

        def update(index, op):
            return dict(senderBase=3, effect=dict(writes=[[2, t(index+1)], [3, t(index)]],
                        tests=[[op, caller, n], [op, supply, n]], logs=[]))

        calls = [
            action(0, pull(x, "arg0"), pull(y, "arg1"), before=seed_guard, **update(0, "add")),
            action(1, balance(x), balance(y), pull(x, "temp9", before=add), pull(y, "temp17"),
                   before=add_guard, **update(18, "add")),
            action(2, balance(x), balance(y), send(x, "temp3", before=remove), send(y, "temp5"),
                   before=[["lt", zero, n], ["le", n, caller]], **update(6, "sub")),
        ]
    else:
        calls = [
            action(0, balance(lp), dict(target=lp, tag=0x18160ddd, signature="totalSupply()", args=[]),
                   pull(x, "arg0", before=[["eq", t(0), t(1)]]), pull(y, "arg1"), send(lp, "arg0"),
                   before=seed_guard, effect=effect(n)),
            action(1, balance(x), balance(y), pull(x, "temp9", before=add), pull(y, "temp17"), send(lp, "arg0"),
                   before=add_guard, effect=effect(t(18), ["add", supply, n])),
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
        raise ValueError("Missing or ambiguous liquidity funding")
    limits = {}
    for signatures, text in zip((READS, MOVES), values, strict=True):
        amounts = json.loads(text)
        if text != str(amounts) or len(amounts) != len(signatures) or any(n <= 0 for n in amounts):
            raise ValueError("Invalid liquidity frame costs")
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


def _facts(pool, root, proof_hash, limits, assumptions):
    from release import token_dependencies
    base, full = root / pool.name / "package/trust.json", root / pool.name / "RoleLink.lean.trust.json"
    client = token_dependencies(base)
    linked = token_dependencies(full, proof_hash)
    reports = [json.loads(path.read_bytes()) for path in (base, full)]
    fields = {"policy", "theorem", "standard", "additional"}
    if set(reports[0]) != fields or set(reports[1]) != fields | {"sourceProofSHA256"}:
        raise ValueError("Unexpected liquidity report fields")
    rows, facts = (r["additional"] for r in reports)
    tags = ["certified", "destinations", "entries", "entries", "entries", "selector0", "wired"]
    count = len(pool.tokens)
    roles = ["catalog", *(f"effects{i}" for i in range(count)), *(["schedule"] * 4),
             *(f"serves{i}" for i in range(count))]
    expected = [f"FormalEVM.FixedRequest.{tag}" for tag in tags] + [f"FormalEVM.RoleLink.{tag}" for tag in roles]
    if (len(client) != len(tags) or facts[:len(rows)] != rows or len(set(linked)) != len(expected)
            or [name.partition("._native.native_decide.")[0] for name in linked] != expected
            or any(not re.search(r"\._native\.native_decide\.ax_\d+_\d+$", name) for name in linked)
            or any(set(row) != {"name", "claim", "provider"} or not isinstance(row["claim"], str)
                   for row in facts)):
        raise ValueError("Unexpected liquidity client, catalog, token or funding dependencies")
    # Bind the roles, signatures, traces and budgets before independent replay.
    claims = [" ".join(r["claim"].split()) for r in facts[len(rows):]]
    catalog = "FormalEVM.IR.Auto.Batch.Timed.Calls.checkRoles FormalEVM.Request.roles FormalEVM.Request.images"
    support = "FormalEVM.IR.Auto.Batch.TokenPeer.supports FormalEVM.Request.role"
    local = "FormalEVM.World.Execution.Coverage.localOnly FormalEVM.Request.tokenBody"
    checks = [catalog, *(support + str(i) for i in range(count))]
    if (claims[:len(checks)] != [f"decide ({term} = true) = true" for term in checks]
            or claims[-count:] != [f"decide ({local} = true) = true"] * count):
        raise ValueError("Unexpected liquidity role claims")
    for i, (sigs, ids, func, traces) in enumerate(((READS, "remoteIds", "readGroupCosts", "remoteTraces"),
                                                  (MOVES, "sendIds", "moveCosts", "callTraces"))):
        selection = f"(FormalEVM.IR.Auto.FrameProof.pick {pool.name}.methods FormalEVM.FixedRequest.{ids})"
        costs = [limits[sig] for sig in sigs]
        headers = _headers(assumptions["staticcalls" if i == 0 else "calls"])
        decision = (f"decide (FormalEVM.IR.Auto.Batch.Timed.Calls.{func} FormalEVM.FixedRequest.router "
                    f"{selection} {headers} FormalEVM.FixedRequest.{traces} = some {costs}) = true")
        names = f"decide (List.map (fun x => x.header.canonical) {selection} = {json.dumps(sigs)}) = true"
        if claims[len(checks)+i] != names or claims[len(checks)+2+i] != decision:
            raise ValueError("liquidity schedule differs from native decisions")
    return len(client), len(linked)


def _expected(pool, dsl, boot, code, network):
    """Keep both public delivery types independent of the compiler and its tactics."""
    ns = "_root_." + pool.name
    imports = ""
    shared = (f"""    Timed.FixedNetwork.Deployments {boot} {code} p {ns}.init slots inv router
      {ns}.methods gs ready ∧
""" if network else "")
    layout = f"def slots := flat_slots {ns}.State"
    if pool.local:
        imports = "".join(f"import FormalEVM.IR.Auto.Batch.Address{module}\n" for module in
                          ("Layout", "Init", "Replay", "Invariant", "Projection"))
        layout = f"""def scalarSlots := address_prefix {ns}.State
def accountBase := address_field {ns}.State
noncomputable def slots (a : {ns}.State) := AddressTail.encode (scalarSlots a) (accountBase a)"""
    if network:
        imports = "import FormalEVM.IR.Auto.Batch.FixedNetwork\n" + imports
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
{imports}{dsl}

namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

{layout}
def condition : {ns}.State → Prop := declared_invariant {pool.name}
def events : List Event := declared_events {pool.name}
def abi : Interface := ⟨{ns}.init.inputs, {ns}.methods.map Endpoint.header, events⟩
end FormalEVM.FixedRequest

namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def Delivery : Prop :=
  ∃ p inv router gs ready,
    Timed.Certified {boot} {code} p {ns}.init slots inv router events
      {ns}.methods gs ready ∧
    Timed.TotalWithPeers {boot} {code} p {ns}.init slots inv router
      {ns}.methods gs ready ∧
{shared}    (∀ s, inv s → condition s) ∧
    (∀ a s, ready a s → condition a)
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""


def _statement(pool, boot, code, init, peer, limits, network):
    from release import MARKET_PRODUCTS
    ns = "_root_." + pool.name
    indices = range(len(pool.tokens))
    roles = [f"role{i}" for i in indices]
    targets = ", ".join("s." + field for field in pool.tokens)
    defs = "\n".join(f"def role{i} := infer_role {ns}.State.{field} from addresses with requests"
                     for i, field in enumerate(pool.tokens))
    effects = "\n".join(f"    TokenPeer.Effects role{i} tokenBody ∧" for i in indices)
    law = " ∨\n  ".join("TokenPeer.law tokenBody caller req j f o" for _ in indices)
    answers = " ∧\n  ".join(f"Timed.Calls.TokenAnswers s.{field} role{i} j f tr"
                            for i, field in enumerate(pool.tokens))
    layout = "FixedRequest.scalarSlots" if pool.local else "FixedRequest.slots"
    mutable = layout + (" with_book FixedRequest.accountBase" if pool.local else "")
    ctor = f"{boot} {code} pc {ns}.init"
    shared = (f"""    Timed.FixedNetwork.Deployments {ctor} FixedRequest.slots ic rc
      {ns}.methods gc (Views.ready FixedRequest.slots ic) ∧
""" if network else "")
    history = f"{ctor} targets images {ns}.methods"
    reads, moves = ([limits[sig] for sig in group] for group in (READS, MOVES))
    statement = f"""
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
def targets (s : {ns}.State) : List Nat := [{targets}]
def addresses (s : {ns}.State) :=
  (infer_targets {ns}.methods using {layout} at s) ++
  (infer_call_targets {ns}.methods using {mutable} at s)
def requests :=
  (infer_interfaces {ns}.methods using {layout}) ++
  (infer_call_interfaces {ns}.methods using {mutable})
{defs}
def roles := [{", ".join(roles)}]
def tokenInit : Bytes := {init}
def tokenBody : Bytes := {peer}
def tokenTargets (s : {ns}.State) : List Nat := [{targets}]
def tokenABI := {" ++ ".join(roles)}
def images := [{", ".join("tokenBody" for _ in indices)}]

def funded (c : Bytes) (router : IR.Bucket.Plan) (inv : {ns}.State → Prop) : Prop :=
  let pre := Eventful.Ready (fun a => Words FixedRequest.slots a ∧ inv a) FixedRequest.slots
  ∃ (ri mi : List Nat) (rt : List Remote.Hint) (mt : List Remote.Sequence.Trace),
    let reads := pick {ns}.methods ri
    let moves := pick {ns}.methods mi
    reads.map (·.header.canonical) = {json.dumps(READS)} ∧
    moves.map (·.header.canonical) = {json.dumps(MOVES)} ∧
    Timed.Calls.readRows c router pre FixedRequest.slots reads rt ∧
    Timed.Calls.moveRows c router pre FixedRequest.slots moves mt ∧
    Timed.Calls.readGroupCosts router reads (infer_read_groups {ns}.methods using {layout}) rt
      = some {reads} ∧
    Timed.Calls.moveCosts router moves (infer_call_groups {ns}.methods using {mutable}) mt
      = some {moves}

def providerLaw : Remote.EffectLaw := fun caller req j f o =>
  {law}
def answers (s : {ns}.State) (j : World.Execution.State) (f : World.Frame) (tr : Transcript) :=
  {answers}
def RoleDelivery : Prop :=
  ∃ pc ic rc gc,
    Timed.Certified {ctor} FixedRequest.slots ic rc
      FixedRequest.events {ns}.methods gc (Views.ready FixedRequest.slots ic) ∧
    (∀ a, ic a → FixedRequest.condition a) ∧
    FixedPeers targets {ns}.methods ∧
    Routes roles targets {ns}.methods ∧
{shared}    TokenPeer.Installed tokenInit tokenBody ∧
    Token.Implements tokenBody ∧
{effects}
    Timed.TokenRoutes tokenABI tokenTargets {ns}.methods ∧
    Timed.TokenThread rc {ns}.methods gc FixedRequest.slots targets images ∧
    Timed.TokenHistory {ctor} targets images ∧
    Timed.DialogueHistory {history} ∧
"""
    for i, (name, src, dst, fee, scale) in enumerate(MARKET_PRODUCTS, 7 if pool.local else 6):
        statement += (f'    Timed.ProductHistory {history} {ns}.methods[{i}] "{name}" '
                      f'{ns}.State.{src} {ns}.State.{dst} {fee} {scale} ∧\n')
    fields = " ".join(f"{ns}.State.{t}" for t in ("coinX", "coinY", "shares", "supply"))
    if pool.local:
        statement += f'    Timed.SeedHistory {history} {ns}.methods[2] "seed" {fields} ∧\n'
    for i, (side, name) in enumerate(LIQUIDITY, 3 if pool.local else 2):
        statement += f'    {pool.history} {history} {ns}.methods[{i}] "{name}" .{side} {fields} ∧\n'
    for left, right in pool.pairs:
        statement += f"    Timed.DeployedApart {ctor} {ns}.State.{left} {ns}.State.{right} ∧\n"
    return statement + f"""    funded {code} rc ic ∧
    Interfaces requests {ns}.methods ∧
    Remote.Services providerLaw roles images ∧
    Timed.BoundRoles rc {ns}.methods gc FixedRequest.slots targets images providerLaw ∧
    Timed.ThreadedRoles rc {ns}.methods gc FixedRequest.slots targets images providerLaw ∧
    Timed.BoundAnswers {code} rc {ns}.methods gc FixedRequest.slots
      (Views.ready FixedRequest.slots ic) requests targets answers ∧
    Remote.Supplies roles images ∧
    Timed.TotalWithChecks (fun world ns => Remote.pins world ns images = true)
      {ctor} FixedRequest.slots ic rc {ns}.methods gc
      (Views.ready FixedRequest.slots ic) targets
#eval IO.println ("ABI " ++ FixedRequest.abi.json.compress)
end FormalEVM.Request
"""


def _check_link(pool, package, dsl, proof, images, limits, network):
    boot, code, init, peer = map(list, images)
    expected = _expected(pool, dsl, boot, code, network)
    if (package / "Expected.lean").read_bytes() != expected.encode():
        raise ValueError("Unexpected liquidity client statement or DSL")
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
    if network:
        request = request.replace("FixedRequest.total, fun", "FixedRequest.total,\n"
                                  "    IR.Auto.Batch.Timed.FixedNetwork.deployments FixedRequest.certified,\n    fun")
    if (package / "Request.lean").read_bytes() != request.encode():
        raise ValueError("Unexpected liquidity client binding")
    extra = "import FormalEVM.IR.Auto.Remote.Sequence.RoundUp\n"
    certificate = (package / "Certificate.lean").read_bytes().decode()
    header = extra + "import Expected\n"
    lines = certificate.splitlines()
    local_ids, remote_ids, send_ids = (([0, 1], [5, 6], [2, 3, 4, 7, 8]) if pool.local
                                       else ([0], [4, 5], [1, 2, 3, 6, 7]))
    declarations = (f"def boot : Bytes := {boot}", f"def code : Bytes := {code}",
                    f"def readIds : List Nat := {local_ids}", "def writeIds : List Nat := []",
                    f"def remoteIds : List Nat := {remote_ids}", f"def sendIds : List Nat := {send_ids}")
    if not certificate.startswith(header) or any(lines.count(line) != 1 for line in declarations):
        raise ValueError("Unexpected liquidity client images or method groups")
    modules = ("RoleSeed", "RoleShares") if pool.local else ("RoleLiquidity",)
    rules = "".join(f"import FormalEVM.IR.Auto.Batch.{m}\n" for m in modules)
    imports = f"""import FormalEVM.IR.Auto.Remote.Scanned
import FormalEVM.IR.Auto.Batch.RoleValues
import FormalEVM.IR.Auto.Batch.RoleDialogue
import FormalEVM.IR.Auto.InferRoles
import FormalEVM.IR.Auto.Batch.RoleProduct
{rules}import FormalEVM.IR.Auto.Batch.Apart
import FormalEVM.IR.Auto.Batch.Funded
"""
    start = imports + extra + expected + _statement(pool, boot, code, init, peer, limits, network)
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
        raise ValueError("Missing or mismatched liquidity delivery, conditions or certificate")


def record(root, source, name="LiquidityMarket"):
    """Describe the exact claims at root/name against the Git source tree."""
    from release import FRAME_FUNDING, MARKET_PRODUCTS, TOKEN_IMAGES, market_products, network_claims, sha
    pool = Pool(name)
    folder = root / name
    package = folder / "package"
    link = folder / "RoleLink.lean"
    report = link.with_suffix(".lean.trust.json")
    paths = [link, report, *(package / f for f in PACKAGE)]
    if (folder.is_symlink() or package.is_symlink() or any(p.is_symlink() or not p.is_file() for p in paths)
            or set(folder.rglob("*")) != {*paths, package}):
        raise ValueError("Unexpected liquidity bundle layout")
    files = {p.relative_to(root).as_posix(): sha(p.read_bytes()) for p in paths}
    proof = link.read_bytes().decode()
    limits = _funding(proof)
    assumptions = _conditions(pool)
    client, linked = _facts(pool, root, files[link.relative_to(root).as_posix()], limits, assumptions)
    for filename, obj in (("assumptions.json", assumptions), ("abi.json", _abi(pool))):
        if (package / filename).read_bytes() != (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode():
            raise ValueError(f"Unexpected liquidity {filename}")

    rules = [f"token {t}" for t in pool.tokens] + [f"distinct {l} {r}" for l, r in pool.pairs]
    rules += ["product " + " ".join(row) for row in MARKET_PRODUCTS]
    lp = "shares[msg.sender]" if pool.local else "shares"
    entries = (("seed", "seed"), *LIQUIDITY) if pool.local else LIQUIDITY
    rules += [f"liquidity {side} {method} coinX coinY {lp} supply" for side, method in entries]
    if [s for s in (source / pool.rules).read_text().splitlines() if s.strip()] != rules + ["funded"]:
        raise ValueError("Unexpected liquidity rules")

    def image(path, prefix=""):
        raw = path.read_bytes()
        value = bytes.fromhex(raw.decode().removeprefix(prefix))
        if not value or raw != (prefix + value.hex() + "\n").encode():
            raise ValueError(f"Invalid liquidity image {path.name}")
        return value

    boot, code = (image(package / p) for p in ("creation.hex", "runtime.hex"))
    init, peer = (image(source / p, "0x") for p in TOKEN_IMAGES)
    if not boot.endswith(code) or not init.endswith(peer):
        raise ValueError("liquidity creation and runtime images disagree")
    _check_link(pool, package, (source / pool.source).read_bytes().decode(), proof, (boot, code, init, peer),
                limits, network_claims(source))
    token = dict(creationSha256=sha(init), runtimeSha256=sha(peer))
    result = dict(
        client=package.relative_to(root).as_posix(), proof=link.relative_to(root).as_posix(),
        report=report.relative_to(root).as_posix(), files=files, sources=_sources(pool, source, proof),
        clientImages=dict(creationSha256=sha(boot), runtimeSha256=sha(code)),
        clientAssumptions=assumptions, clientFacts={"native_decide": client},
        roles={k: token.copy() for k in pool.tokens}, policy="native", theorem=THEOREM,
        facts={"native_decide": linked}, observations="Timed.TokenThread",
        history="Timed.TokenHistory", dialogue="Timed.DialogueHistory", products=market_products(),
        distinct=[dict(property="Timed.DeployedApart", left=l, right=r) for l, r in pool.pairs],
        liquidity=[dict(property=pool.history, side=side, method=name, x="coinX", y="coinY",
                        lp=lp, supply="supply", rounding="ceiling" if side == "add" else "floor")
                   for side, name in LIQUIDITY],
        senderOnSuccess="f.sender ≠ f.owner", frameGas=limits,
        funding=FRAME_FUNDING + " Mutable calls also require a nonzero frame owner.",
        assumptions=[
            "Successful creation, a non-precompile client and direct client calls.",
            ("Both" if pool.local else "All three") + " constructor-selected token addresses must satisfy Remote.pins.",
            "Token accounting and interpreting the reserve replies require Calls.Aligned on "
            "the initial peer ledger and Calls.Separated for observed keys.",
            "Liquidity bounds concern successful add and remove transcripts, limits and supply "
            "updates relative to the two balance replies and the entry supply."],
        availability="Observed reads and transfers include rollback. Success is not guaranteed.")
    if pool.local:
        result["seed"] = dict(property="Timed.SeedHistory", method="seed", x="coinX", y="coinY", lp=lp,
                              supply="supply", initialSupply=0, minted="arg0")
        result["assumptions"].append("Zero initial share supply does not require zero token reserves.")
    return result
