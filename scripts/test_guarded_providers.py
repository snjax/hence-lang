"""Check provider proof rendering. Add --lean to elaborate the generated terms."""
import argparse
import unittest

import guarded_providers as gp


PROVIDERS = {
    i: (f"Provider{i}", f"boot{i} code{i} plan ctor slots pairs safe router events methods [] rd{i} wr{i}{mode}",
        mode, "methods")
    for i, mode in ((1, " false"), (2, ""))
}
PEERS = [(1, "peer0"), (2, "peer1"), (1, "peer2")]
OTHERS = "[(boot1, code1), (boot2, code2), (initL, implL), (initR, implR)]"
IMAGES = f"((proxyInit, runtime) :: {OTHERS})"
RECORDS = "[peer0, peer1, peer2, firstImpl, secondImpl]"
ROLES = "[(1, peer0.addr), (2, peer1.addr), (1, peer2.addr), (3, firstImpl.addr), (4, secondImpl.addr)]"
TXS = f"(ProjectReplay.ProjectSymbolic.history {IMAGES} {RECORDS} rootDeploy)"


class TestProviders(unittest.TestCase):
    def test_single(self):
        methods = "_root_.Provider1DSL.Asset.methods"
        inputs = {1: (*PROVIDERS[1][:3], methods)}
        result = gp.proofs(inputs, [(1, "asset")], "images", "txs", "[asset, v1, v2]")
        self.assertEqual(result.domains,
                         f"(ProjectReplay.ProjectSymbolic.providerDomain asset.addr {methods} rd1 wr1)")
        self.assertEqual(result.model, f"(ProjectReplay.ProjectNetwork.provider images txs 1 asset.addr {inputs[1][1]})")
        self.assertEqual(result.result, result.model.replace(".provider ", ".providerResult "))
        self.assertIn("Provider1.certified (fun _ => by rfl) (fun _ => clearImage1)", result.rule)
        self.assertIn(".active valid rolesMatch (.head _)", result.rule)
        self.assertIn(".providerKeys (ps := [asset, v1, v2]) (c := rootDeploy)", result.resolve)

    def test_repeated_image(self):
        p = gp.proofs(PROVIDERS, PEERS, IMAGES, TXS, RECORDS)
        self.assertEqual(p.result, p.model.replace(".provider ", ".providerResult "))
        self.assertEqual(p.model.count(".combine "), 2)
        self.assertEqual(p.rule.count(".Applies.both "), 2)
        self.assertEqual(p.rule.count("clearImage1"), 2)
        self.assertNotIn("clearImage2", p.rule)
        self.assertIn("Provider2.certified (by intro h; contradiction)", p.rule)
        self.assertEqual(p.domains.count(".merge "), 2)
        self.assertEqual(p.resolve.count(".both "), 2)
        self.assertEqual(p.resolve.count(f"(ps := {RECORDS})"), 3)
        self.assertNotIn("Impl.addr", p.domains)
        for i, role in PEERS:
            self.assertIn(f".providerDomain {role}.addr methods rd{i} wr{i}", p.domains)
            self.assertIn(f".provider {IMAGES} {TXS} {i} {role}.addr {PROVIDERS[i][1]}", p.model)
            self.assertIn(f"(i := {i}) (x := {role}.addr) Provider{i}.certified", p.rule)

    def test_empty(self):
        with self.assertRaises(ValueError):
            gp.proofs(PROVIDERS, [], IMAGES, TXS, RECORDS)


def elaborate():
    # Bind arbitrary certificate inputs. Only the generated term must combine them.
    import fixed_views
    p = gp.proofs(PROVIDERS, PEERS, IMAGES, TXS, RECORDS)
    src = f"""import FormalEVM.IR.Auto.Batch.ProjectDirect
namespace FormalEVM.IR.Auto.Batch
open World World.Execution DSL.Fixed ProjectReplay ProjectReplay.ProjectSymbolic
set_option maxHeartbeats 400000

structure Evidence (p : Prop) : Prop where
  certified : p

example {{σ : Type}} (plan : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (router : Bucket.Plan)
    (events : List Event) (methods : List (Endpoint σ))
    (rd1 wr1 rd2 wr2 : List Nat)
    (proxyInit runtime boot1 code1 boot2 code2 initL implL initR implR : Bytes)
    (Provider1 : Evidence (PairCertificate {PROVIDERS[1][1]}))
    (Provider2 : Evidence (PairCertificate {PROVIDERS[2][1]}))
    (leaf1 : World.Execution.Coverage.localOnly code1 = true)
    (leaf2 : World.Execution.Coverage.localOnly code2 = true)
    (clearImage1 : ServiceReplay.Unlocked.image code1 = true)
    (rootDeploy peer0 peer1 peer2 firstImpl secondImpl : Deploy)
    (valid : Valid {IMAGES} {RECORDS} rootDeploy)
    (rolesMatch : roles {RECORDS} = {ROLES}) :
    ProjectNetwork.Applies proxyInit runtime {OTHERS} {ROLES} {TXS} {p.model} ∧
    ResolvesAll {p.domains} {p.model} {p.result} :=
    ⟨{p.rule}, {p.resolve}⟩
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
