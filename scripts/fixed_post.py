"""Prove a method's success relation, optionally on the supplied EVM image."""
import json
import re

import auto_trust
import fixed_property as prop

MODEL = ("DSL.Fixed.Contract", "DSL.Fixed.Declarations", "DSL.Fixed.Post", "DSL.Fixed.PostExpr", "DSL.Fixed.Json")
LINK = "IR.Auto.Batch.Post"
SENDS_MODEL = (*MODEL, "DSL.Fixed.Sends")
SENDS_LINK = "IR.Auto.Batch.Sends"
TOKEN_SENDS = "IR.Auto.Batch.TokenSends"


def inputs(method, query, *, sends=False):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", method) or len(method) > 255:
        raise ValueError("expected a single method name")
    chars = r"[A-Za-z0-9_.*+() ,\-]+" if sends else r"[A-Za-z0-9_.*+()/ =<>!&\-]+"
    if len(query) > 4096 or not re.fullmatch(chars, query):
        if sends:
            raise ValueError("expected comma-separated token.transfer or token.transferFrom calls")
        raise ValueError("expected a comparison over fields, result.field, args.name and msg.sender using Nat +, -, * and /")
    # Both are string literals. Lean resolves fields and checks the expression
    # and the unique choice of method in the actual endpoint list.
    return json.dumps(method), json.dumps(query)


def assemble(path, method, query, trust, files, *, sends=False):
    return prop.standalone(path, files, obligation(path, method, query, trust, files, sends=sends))


def obligation(path, method, query, trust, files, *, delivery="Delivery", sends=False, token_image=None, suffix=""):
    name, expr = inputs(method, query, sends=sends)
    ns = "_root_." + path.stem
    headers = list(SENDS_MODEL if sends else MODEL)
    checker = "Sends" if sends else "Post"
    tactic = "verify_fixed_sends" if sends else "verify_fixed_post"
    tactics = auto_trust.Tactics(trust)
    if tactics.solver:
        headers.append("Automation.Solver")
    extra = ""
    peer = ""
    if token_image is not None and (not sends or files is None):
        raise ValueError("token effects require ordered calls and a bytecode package")
    checked = "FixedModel.checked" + suffix
    witness = checked
    if files is not None:
        from fixed_views import MIXED
        headers.append(SENDS_LINK if sends else LINK)
        remote = "assumptions.json" in files
        if remote:
            headers.extend(MIXED)
        total = "TotalWithPeers" if remote else "Total"
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        if sends and not remote:
            raise ValueError("checking sends requires a Fixed package with outbound calls")
        consequence = f"Outgoing {code}" if sends else "Postcondition"
        extra = f""" ∧
  ∃ plan inv router groups ready,
    IR.Auto.Batch.Timed.Certified {boot} {code} plan {ns}.init slots inv router events
      {ns}.methods groups ready ∧
    IR.Auto.Batch.Timed.{total} {boot} {code} plan {ns}.init slots inv router
      {ns}.methods groups ready ∧
    IR.Auto.Batch.Timed.{consequence} router {ns}.methods groups slots ready {name} relation{suffix}"""
        witness = f"""⟨{checked}, _, _, _, _, _, FixedRequest.certified, FixedRequest.total,
    FixedRequest.certified.post {checked} (fun _ _ h => h.2.2.2)⟩"""
        if sends:
            outgoing = f"""FixedRequest.certified.outgoing {checked} (fun _ _ h => h.2.2.2)
      (by rfl) (by intro a b; cases a; cases b; simp [FixedRequest.slots])"""
            witness = f"""⟨{checked}, _, _, _, _, _, FixedRequest.certified, FixedRequest.total,
    {outgoing}⟩"""
            if token_image is not None:
                from fixed_token_link import MODULES, interfaces
                init, runtime = token_image
                headers.extend([TOKEN_SENDS, *MODULES])
                peer = f"""def tokenInit : EVM.Bytes := {init}
def tokenImage : EVM.Bytes := {runtime}
def sendInterfaces := {interfaces(ns, "FixedRequest")}"""
                extra += f""" ∧
    tokenInit = Token.init ∧ tokenImage = Token.code ∧
    IR.Auto.Batch.Timed.TokenOutgoing {code} router {ns}.methods groups slots ready {name} relation{suffix} sendInterfaces"""
                witness = f"""by
    have path := {outgoing}
    refine ⟨{checked}, _, _, _, _, _, FixedRequest.certified, FixedRequest.total,
      path, rfl, rfl, path.tokens ?_⟩
    exact IR.Auto.Batch.TokenPeer.effects (hs := sendInterfaces) (by decide +kernel)"""
    report = '' if suffix else '#eval IO.println ("ABI " ++ abi.json.compress)'
    axioms = "" if suffix else "#print axioms delivered"
    imports = "".join(f"import FormalEVM.{m}\n" for m in headers)
    # Preserve the state-only notation for definitions without a call binder.
    # Lean independently resolves method, argument names, offsets and types.
    if sends:
        relation = f"fixed_sends {ns}.State using {ns}.methods {name} from {expr}"
    elif re.search(r"\b(args|msg) *\.", query):
        relation = f"fixed_call_post {ns}.State using {ns}.methods {name} from {expr}"
    else:
        relation = f"DSL.Fixed.Post.onState <| fixed_post {ns}.State from {expr}"
    spec = f"""
namespace FormalEVM.Request
open FixedRequest
set_option maxRecDepth 64000
{peer}
def relation{suffix} := {relation}
def Transition{suffix} : Prop := DSL.Fixed.{checker}.Claim condition {ns}.methods {name} relation{suffix}
def {delivery} : Prop := Transition{suffix}{extra}
{report}
end FormalEVM.Request
"""
    proof = f"""
namespace FormalEVM.FixedModel
open FixedRequest Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem checked{suffix} : Transition{suffix} := by
  unfold Transition{suffix}
  {tactic} with [FixedRequest.condition, Request.relation{suffix}] finish {tactics.arithmetic}
end FormalEVM.FixedModel
"""
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem delivered{suffix} : {delivery} :=
  {witness}
{axioms}
end FormalEVM.Request
"""
    return imports, spec, proof, binding


def prove(source, method, query, out=None, package=None, *, trust=None, sends=False):
    inputs(method, query, sends=sends)
    model, link = (SENDS_MODEL, SENDS_LINK) if sends else (MODEL, LINK)
    qualifier = prop.check(source, out, package, trust, model, link,
                           lambda path, files: assemble(path, method, query, trust, files, sends=sends))
    if sends:
        print("Ordered direct calls with true ABI replies. Token balance changes require a peer specification.")
    print(f"Proved {query} for every successful {source.stem}.{method} transition "
          "from states satisfying the declared invariant.")
    if package is not None:
        print(f"Verified for successful calls to {method} in {qualifier}direct histories of {package}.")
