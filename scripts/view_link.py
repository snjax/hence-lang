"""Link a whitelist of uint256 views to a scalar peer under an explicit trust policy."""
from collections import Counter
import hashlib

import auto_parameter
import auto_trust
import checked
import static_forward
import verify_auto
import view_router

MODULE = "Hence.Proof.ViewRouter.Linked"
VERSION = "Hence.Proof.ViewRouter.Version"


def documents(raw, address, init, rt, base, total, source, boot, server, proof, kind=None):
    # The received peer proof has already been compared to this reconstruction.
    # Replay its reconstruction in the same certificate as the router.
    if kind in ("parameter", "batch"):
        module, parser, claim, flag = VERSION, "DSL.Source.Factory.parse", "PairedVersion", " true"
        link = f"""theorem paired : Proof.ViewRouter.Versioned source dest init rt {base} {total}
    Generated.source Generated.creation Generated.code Generated.spec Generated.layout true := by
  refine ⟨certified, .{kind} Generated.verified, by decide +kernel, by decide +kernel, ?_⟩
  simp [IR.Auto.Durable, Generated.layout] <;> repeat' first | constructor | (intro a b same; rw [same])"""
    elif kind is None:
        # Fixed peers use the deployment witness with no constructor arguments.
        module, parser, claim, flag = MODULE, "DSL.Source.parse", "Paired", ""
        link = f"""theorem paired : Proof.ViewRouter.Linked source dest init rt {base} {total}
    Generated.source Generated.creation Generated.code Generated.spec Generated.layout
    Generated.assignments :=
  ⟨certified, Generated.verified, by decide +kernel, by decide +kernel⟩"""
    else:
        raise ValueError("unknown scalar peer constructor profile")
    cert = f"""import {module}
{proof.decode()}
{view_router.client(raw, address, init, rt, base, total, linked=True)}
namespace Hence.StaticViews
{checked.SETTINGS}
{link}
end Hence.StaticViews
"""
    unique, determined = verify_auto.uniqueness(kind is not None, raw="peer", runtime=server)
    expected = f"""import {module}
import Hence.DSL.Determinism
import Hence.IR.Auto.Extension
import {view_router.REPORT}
import Hence.DSL.Source.Json
namespace Hence.Request
{checked.SETTINGS}
def raw : List Nat := {list(raw)}
def peer : List Nat := {list(source)}
def Delivery : Prop :=
  Proof.ViewRouter.{claim} raw ⟨{address},by decide +kernel⟩ {list(init)} {list(rt)} {base} {total}
    peer {list(boot)} {list(server)}{flag} ∧
  {unique}

def exportABI : IO Unit := match {parser} peer with
  | .error _ => throw (IO.userError "invalid scalar peer")
  | .ok p => IO.println ("ABI " ++ (Lean.Json.arr #[
      DSL.abiJson ((DSL.ViewRouter.description raw).contract {address}).abi,
      DSL.ViewRouter.report (DSL.ViewRouter.description raw),
      Lean.toJson (DSL.ViewRouter.description raw).target,
      p.abiJson]).compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
{checked.SETTINGS}
theorem delivered : Delivery := ⟨StaticViews.paired.paired, {determined}⟩
end Hence.Request
#print axioms Hence.Request.delivered
"""
    return cert, expected, binding


def select(views, parsed):
    """Fast diagnostics. The Lean obligation checks the same subset from bytes."""
    if parsed["ast"]["contract"]["name"] != views["peer"]:
        raise ValueError("approved scalar peer name differs from the via target")
    methods = {m["name"]: m for m in parsed["abi"] if m["type"] == "function"}
    for row in views["evidence"]:
        name = row["method"]
        m = methods.get(name)
        if not m or m["stateMutability"] not in ("pure", "view"):
            raise ValueError(f"{name} is not a pure or view method of the approved peer")
        if ([x["type"] for x in m["inputs"]] != ["uint256"] * len(row["arguments"])
                or [x["type"] for x in m["outputs"]] != ["uint256"]):
            raise ValueError(f"ABI mismatch for {name}")


def conditions(views, address, server, trust=None):
    return dict(peer=views["peer"], target=address, methods=views["evidence"],
                verification=trust or "strict", peerRuntimeSha256=hashlib.sha256(server).hexdigest(),
                theorem="Hence.Proof.ViewRouter.Linked.resolve",
                assumptions=[
                    "An ordinary frame executes the certified client runtime.",
                    "The target holds the certified peer runtime at this call.",
                    "Peer storage satisfies IR.Auto.Good for the certified layout and contract.",
                    "Transaction-original peer storage values are 256-bit words."],
                runtimeCodeCheck=False,
                effect="Successful replies are peer DSL results with the client owner as sender.",
                availability="Peer rejection, call depth and gas limits can prevent success.")


def policy(package, trust):
    """Reject incompatible requests up front. The receipt is rechecked by verify_auto.audit."""
    receipt = package / "trust.json"
    if not package.is_dir() or package.is_symlink() or receipt.is_symlink():
        raise ValueError("expected a scalar --peer-package directory with regular files")
    if trust is None:
        if receipt.exists():
            raise ValueError("expected a strict scalar package, specify the matching --trust explicitly")
        return None
    if not receipt.is_file():
        raise ValueError("--trust requires a scalar peer built with the same --trust")
    claimed = checked.loads(receipt.read_text())
    if not isinstance(claimed, dict) or claimed.get("policy") != trust:
        raise ValueError("--trust does not match the scalar peer package")
    # Client validation still uses the kernel. Only regenerated peer facts may
    # introduce native or solver dependencies into the final theorem.
    return auto_trust.Audit(trust, ("Generated",))


def compose(raw, address, views, other, boot, server, proof, abi, *, kind=None, trust=None, images=None):
    """Reconstruct the reader and all peer bindings from checked input bytes."""
    report = conditions(views, address, server, trust)
    if kind:
        constructor = next(row for row in abi if row["type"] == "constructor")
        width = 32 * len(constructor["inputs"])
        report.update(
            theorem="Hence.Proof.ViewRouter.Link.resolve",
            constructor=dict(profile=kind, argumentBytes=width,
                             arguments=[x["type"] for x in constructor["inputs"]],
                             deployment="Append ABI-encoded constructor arguments to peer-creation.hex."),
            history=dict(theorem="Hence.Proof.ViewRouter.Versioned.history",
                         scope="Storage validity follows for any successful peer deployment at the "
                               "target by a 160-bit sender and any modeled transaction history "
                               "ending with the persistent storage observed at the call."))
    package, expected, binding, total = view_router.compile_router(
        raw, address, views, report, documents, other, boot, server, proof, kind, images=images)
    package.update({
        "peer-runtime.hex": "0x" + server.hex() + "\n",
        "peer-creation.hex": "0x" + boot.hex() + "\n",
        "peer-abi.json": checked.dumps(abi),
    })
    if trust:
        binding = "import Lean\n" + binding + auto_trust.REPORT
    return package, expected, binding, total


def execute(source, folder, at, peer, views, *, peer_package=None, verify_only=False, trust=None):
    if peer is None or peer_package is None:
        raise ValueError("certified scalar views require --peer and --peer-package")
    address = static_forward.target(at)
    if int(address, 16) in range(1, 11):
        raise ValueError("the scalar peer must occupy a non-precompile address")
    audit = policy(peer_package, trust)
    raw, other = source.read_bytes(), peer.read_bytes()
    parsed = verify_auto.parse(other)
    select(views, parsed)
    # The selected verifier, never the presence of a receipt, sets the policy.
    inspect = verify_auto.audit if audit is not None else verify_auto.evidence
    boot, server, proof, _ = inspect(peer_package, other, parsed, trust=trust)
    kind = None
    if "constructor" in parsed:
        kind = "batch" if auto_parameter.batch(parsed) else "parameter"
    package, expected, binding, total = compose(
        raw, address, views, other, boot, server, proof, parsed["abi"], kind=kind, trust=trust)
    view_router.deliver(folder, views, VERSION if kind else MODULE, package, expected, binding, verify_only=verify_only,
                        audit=audit)
    if audit is not None:
        counts = Counter(row["provider"] for row in audit.report["additional"])
        print(f"Linked trusted facts  {dict(counts)}  see trust.json")
    print(f"{trust or 'Strict'} replay completed for both contracts. Target  {address}\nGas  client deployment {total}")
    print(f"Peer package matched  {peer_package}")
    if kind:
        constructor = next(row for row in parsed["abi"] if row["type"] == "constructor")
        print(f"Peer deployment  append {32 * len(constructor['inputs'])} ABI argument bytes to peer-creation.hex")
    print("Assumes installed runtimes, valid peer storage and 256-bit original values.")
    print("No runtime code check. See assumptions.json for the full conditions.")
