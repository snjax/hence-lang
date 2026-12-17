"""Verify Fixed STATICCALLs against a separately compiled Ledger's balance fields.

Both package directories are untrusted data. The Fixed source is trusted Lean;
the Ledger source is parsed as bytes. No storage-mapping assumption is needed
for the physical read. Its interpretation as a DSL balance requires LP.Represents.

For a client using readWord s.ledger "balanceOf" [msg.sender] or a declared
alias, run this command after building each package with its normal compiler.

    python3 scripts/fixed_ledger_link.py Units.lean units-dir Credits.fem credits-dir --out Joint.lean --trust native

Omit --trust for a strict client. The Ledger package always undergoes its own
strict verification. All client targets must carry the same Ledger runtime.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
from fixed_upgrade import scope, scoped_abi
import fixed_views as views
import verify_ledger

MODULES = ("IR.Auto.Remote.Scanned", "IR.Auto.Batch.LedgerPeer", "IR.Auto.InferRemote", "DSL.Fixed.Read")


def assemble(item, ledger, trust):
    imports, parts, proofs, specs, names, abi = scope([item], ["Client"], MODULES)
    (_, _, boot, code, mode), = specs
    if mode != "TotalWithPeers" or json.loads(item[2]["assumptions.json"]).get("calls"):
        raise ValueError("expected a Fixed client using only external balance reads")
    client = "_root_." + names[0]
    inputs = f"""
namespace FormalEVM.Request
open EVM DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxRecDepth 64000
namespace Provider
open DSL.Ledger
{verify_ledger.definitions(*ledger, quote_creation=True)}
end Provider
def targets (s : {client}.State) := infer_targets {client}.methods using Client.slots at s
def requests := infer_interfaces {client}.methods using Client.slots
def Delivery : Prop :=
  ∃ p inv router groups,
    Timed.Certified {boot} {code} p {client}.init Client.slots inv router
      Client.events {client}.methods groups (Views.ready Client.slots inv) ∧
    (∀ a, inv a → Client.condition a) ∧
    Proof.Ledger.Package Provider.sourceBytes Provider.scheme Provider.creation Provider.runtime ∧
    FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods ∧
    LedgerPeer.Effects requests Provider.scheme Provider.runtime ∧
    Remote.Local.Serves requests Provider.runtime ∧
    Timed.TotalWithCatalog {boot} {code} p {client}.init Client.slots inv router
      {client}.methods groups (Views.ready Client.slots inv) targets [Provider.runtime]
#eval IO.println ("ABI " ++ {scoped_abi(item[0], client, "Client")}.compress)
end FormalEVM.Request
"""
    closed = auto_trust.Tactics(trust).closed
    glue = f"""
namespace FormalEVM.LedgerLink
open EVM DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof Request Request.Provider
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000

theorem uses : FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods := by
  verify_interfaces {client}.methods with targets and requests [readWord] [readWord]

theorem matched : LedgerPeer.supports scheme requests = true := by {closed}
theorem schema : scheme.check = true := by {closed}
theorem body : table.check scheme client = true := by {closed}
theorem image : runtime = IR.Ledger.image client := by {closed}

theorem provider : Proof.Ledger.Package sourceBytes scheme «creation» runtime :=
  Proof.Ledger.certify table client (by {closed}) schema body image (by {closed})

theorem serves : Remote.Local.Serves requests runtime :=
  Remote.Local.servesAll (Remote.TotalImage.scanned (by {closed}))

theorem verified : Delivery := by
  refine ⟨_, _, _, _, Client.certified, fun _ h => h.2, provider, uses.1, uses.2,
    LedgerPeer.effects schema body image matched, serves, ?_⟩
  apply Client.certified.totalWithCatalog uses.1 uses.2
  intro other mem
  rcases List.mem_singleton.mp mem with rfl
  exact serves
end FormalEVM.LedgerLink
"""
    binding = """
namespace FormalEVM.Request
theorem delivered : Delivery := LedgerLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    return json.dumps(abi[0]), "\n".join([*imports, *parts, inputs]), "\n".join([*proofs, glue]), binding


def replay(item, ledger, trust):
    abi, expected, proof, binding = assemble(item, ledger, trust)
    with TemporaryDirectory() as folder:
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        report = auto_trust.check(files, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding,
                                  trust, ("Client", "LedgerLink"))
    return expected + proof + binding, report


def link(client, package, peer, peer_package, out=None, *, trust=None):
    auto_trust.check_output(out, trust)
    views.validate("verify", client, package, trust)
    raw = peer.read_bytes()
    ledger = verify_ledger.audit(peer_package, raw, verify_ledger.parse(raw))
    views.build_modules(*views.MIXED, *MODULES)
    program = client.read_text()
    files = views.generate_package("verify", client, package, trust, program, mixed_built=True)
    views.finish("verify", client, package, trust, files, views.replay(files, trust))
    auto_trust.publish(out, *replay((program, client.stem, files), ledger, trust))
    print("Verified Ledger balance reads. Targets must be ordinary addresses containing the "
          "verified runtime. DSL balances require a represented Ledger state at each read.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for path in ("client", "package", "peer", "peer_package"):
        parser.add_argument(path, type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--trust", choices=auto_trust.POLICIES)
    link(**vars(parser.parse_args()))
