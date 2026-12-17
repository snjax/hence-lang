"""Check provider proof rendering. Add --lean to elaborate the generated terms."""
import argparse
import unittest

import guarded_providers as gp


PROVIDERS = {
    i: gp.Provider(i, f"Provider{i}", "TestAsset", mode)
    for i, mode in ((1, " false"), (2, ""))
}
PEERS = [(1, "peer0"), (2, "peer1"), (1, "peer2")]
OTHERS = ("[(EarlierPeers.creation1, EarlierPeers.runtime1), (EarlierPeers.creation2, EarlierPeers.runtime2), "
          "(initL, implL), (initR, implR)]")
IMAGES = f"((proxyInit, runtime) :: {OTHERS})"
RECORDS = "[peer0, peer1, peer2, firstImpl, secondImpl]"
ROLES = "[(1, peer0.addr), (2, peer1.addr), (1, peer2.addr), (3, firstImpl.addr), (4, secondImpl.addr)]"
TXS = f"(ProjectReplay.ProjectSymbolic.history {IMAGES} {RECORDS} rootDeploy)"


class TestProviders(unittest.TestCase):
    def test_single(self):
        p = gp.Provider(1, "Provider1", "Provider1DSL.Asset", " false")
        self.assertEqual(p.binders, "plan1 router1 groups1 rd1 wr1")
        self.assertEqual(p.witnesses, ("Provider1.creationPlan", "Provider1.router", "Provider1.groups",
                                      "Provider1.pairReadIds", "Provider1.pairWriteIds"))
        methods = "_root_.Provider1DSL.Asset.methods"
        self.assertEqual(p.methods, methods)
        self.assertEqual(p.args(), "EarlierPeers.creation1 EarlierPeers.runtime1 plan1 _root_.Provider1DSL.Asset.init "
                         "Provider1.slots Provider1.pairBase Provider1.condition router1 Provider1.events "
                         "_root_.Provider1DSL.Asset.methods groups1 rd1 wr1 false")
        result = gp.proofs({1: p}, [(1, "asset")], "images", "txs", "[asset, v1, v2]")
        self.assertEqual(result.domains,
                         f"(ProjectReplay.ProjectSymbolic.providerDomain asset.addr {methods} rd1 wr1)")
        self.assertEqual(result.model, f"(ProjectReplay.ProjectNetwork.provider images txs 1 asset.addr {p.args()})")
        self.assertEqual(result.result, f"(ProjectReplay.ProjectNetwork.providerResult images txs 1 asset.addr {p.args()})")
        self.assertIn("Provider1.certified (fun _ => by rfl) (fun _ => clearImage1)", result.rule)
        self.assertIn(".active valid rolesMatch (.head _)", result.rule)
        self.assertIn(".providerKeys (ps := [asset, v1, v2]) (c := rootDeploy)", result.resolve)

    def test_concrete(self):
        # The final existential touches a closing parenthesis for a guarded image.
        # Unrelated local names in images and txs must remain intact.
        p = gp.Provider(12, "Nested.P", "DSL.Asset", "")
        result = gp.proofs({12: p}, [(12, "asset")], "(images plan12 rd12)", "groups12", "ps")
        self.assertEqual(result.concrete_model,
                         "(ProjectReplay.ProjectNetwork.provider (images plan12 rd12) groups12 12 asset.addr "
                         "EarlierPeers.creation12 EarlierPeers.runtime12 Nested.P.creationPlan _root_.DSL.Asset.init "
                         "Nested.P.slots Nested.P.pairBase Nested.P.Safe Nested.P.router Nested.P.events "
                         "_root_.DSL.Asset.methods Nested.P.groups Nested.P.pairReadIds Nested.P.pairWriteIds)")
        self.assertTrue(result.model.endswith("groups12 rd12 wr12)"))
        self.assertTrue(result.result.endswith("groups12 rd12 wr12)"))

    def test_repeated_image(self):
        p = gp.proofs(PROVIDERS, PEERS, IMAGES, TXS, RECORDS)
        self.assertEqual(p.model.count(".combine "), 2)
        self.assertEqual(p.concrete_model.count(".combine "), 2)
        self.assertEqual(p.rule.count(".Applies.both "), 2)
        self.assertEqual(p.rule.count("clearImage1"), 2)
        self.assertNotIn("clearImage2", p.rule)
        self.assertIn("Provider2.certified (by intro h; contradiction)", p.rule)
        self.assertEqual(p.domains.count(".merge "), 2)
        self.assertEqual(p.resolve.count(".both "), 2)
        self.assertEqual(p.resolve.count(f"(ps := {RECORDS})"), 3)
        self.assertNotIn("Impl.addr", p.domains)
        for i, role in PEERS:
            provider = PROVIDERS[i]
            self.assertIn(f".providerDomain {role}.addr {provider.methods} rd{i} wr{i}", p.domains)
            self.assertIn(f".provider {IMAGES} {TXS} {i} {role}.addr {provider.args()}", p.model)
            self.assertIn(f".provider {IMAGES} {TXS} {i} {role}.addr {provider.args(concrete=True)}", p.concrete_model)
            self.assertIn(f"(i := {i}) (x := {role}.addr) Provider{i}.certified", p.rule)

    def test_explicit_network(self):
        q = gp.proofs(PROVIDERS, PEERS, IMAGES, TXS, RECORDS,
                      network=("proxyPeers", "proxyInit", "proxyConfig.gatedRuntime"))
        scope = ".providerRule (peers := proxyPeers) (init := proxyInit) (rt := proxyConfig.gatedRuntime)"
        self.assertEqual(q.rule.count(scope), len(PEERS))
        self.assertEqual(q.model, gp.proofs(PROVIDERS, PEERS, IMAGES, TXS, RECORDS).model)

    def test_wrong_index(self):
        with self.assertRaisesRegex(ValueError, "image index 1"):
            gp.proofs({1: PROVIDERS[2]}, PEERS, IMAGES, TXS, RECORDS)

    def test_empty(self):
        with self.assertRaises(ValueError):
            gp.proofs(PROVIDERS, [], IMAGES, TXS, RECORDS)


def elaborate():
    # Bind arbitrary certificate inputs and check both sides of the existential.
    import fixed_views
    p = gp.proofs(PROVIDERS, PEERS, IMAGES, TXS, RECORDS, network=(OTHERS, "proxyInit", "runtime"))
    binders = " ".join(x.binders for x in PROVIDERS.values())
    witnesses = ", ".join(w for x in PROVIDERS.values() for w in x.witnesses)
    src = f"""import FormalEVM.IR.Auto.Batch.ProjectDirect
open FormalEVM DSL.Fixed
def TestAsset.init : Constructor Nat := ⟨[], fun _ _ => .fail⟩
def TestAsset.methods : List (Endpoint Nat) := []
namespace FormalEVM.IR.Auto.Batch
open World World.Execution ProjectReplay ProjectReplay.ProjectSymbolic
set_option maxHeartbeats 400000

structure ImagesForTest where
  creation1 : Bytes
  runtime1 : Bytes
  creation2 : Bytes
  runtime2 : Bytes

structure Evidence (boot code : Bytes) (guarded : Bool) where
  creationPlan : Timed.Plan
  slots : Nat → List Nat
  pairBase : Nat → Nat → Nat → Nat
  Safe : Nat → Prop
  condition : Nat → Prop
  safe_eq : Safe = condition
  router : Bucket.Plan
  events : List Event
  pairReadIds : List Nat
  pairWriteIds : List Nat
  certified : PairCertificate boot code creationPlan TestAsset.init slots pairBase Safe router events
    TestAsset.methods [] pairReadIds pairWriteIds guarded

def Evidence.groups {{boot code guarded}} (_ : Evidence boot code guarded) :
    List (IR.Auto.Coverage.Group Nat) := []

example (EarlierPeers : ImagesForTest) (proxyInit runtime initL implL initR implR : Bytes)
    (Provider1 : Evidence EarlierPeers.creation1 EarlierPeers.runtime1 false)
    (Provider2 : Evidence EarlierPeers.creation2 EarlierPeers.runtime2 true)
    (leaf1 : World.Execution.Coverage.localOnly EarlierPeers.runtime1 = true)
    (leaf2 : World.Execution.Coverage.localOnly EarlierPeers.runtime2 = true)
    (clearImage1 : ServiceReplay.Unlocked.image EarlierPeers.runtime1 = true)
    (rootDeploy peer0 peer1 peer2 firstImpl secondImpl : Deploy)
    (valid : Valid {IMAGES} {RECORDS} rootDeploy)
    (rolesMatch : roles {RECORDS} = {ROLES}) :
    ∃ {binders},
      ProjectNetwork.Applies proxyInit runtime {OTHERS} {ROLES} {TXS} {p.model} ∧
      ResolvesAll {p.domains} {p.model} {p.result} := by
  refine ⟨{witnesses}, ?_⟩
  rw [← Provider1.safe_eq, ← Provider2.safe_eq]
  exact ⟨show ProjectNetwork.Applies proxyInit runtime {OTHERS} {ROLES} {TXS} {p.concrete_model} from
    {p.rule}, {p.resolve}⟩
end FormalEVM.IR.Auto.Batch
"""
    fixed_views.fixed._lake("build", "FormalEVM.IR.Auto.Batch.ProjectDirect")
    fixed_views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=src)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args, rest = parser.parse_known_args()
    if args.lean:
        elaborate()
    unittest.main(argv=[__file__, *rest])
