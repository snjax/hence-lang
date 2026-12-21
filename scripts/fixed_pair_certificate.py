"""Bind binary-table method coverage and scoped history semantics to the same image."""
import re

import fixed_source
from backend import lift


def select(pairs, reads, writes):
    """Keep original ABI indices, including for interleaved external calls."""
    result = []
    for indices, available in zip(pairs, (reads, writes), strict=True):
        ids = list(indices)
        if (any(type(i) is not int or i not in available for i in ids)
                or len(set(ids)) != len(ids)):
            raise ValueError("invalid or repeated pair method index")
        result.append(ids)
    return tuple(result)


def deployment(dsl, arithmetic):
    return f"""def Initial (s : {dsl}.State) :=
  (condition s ∧ pairBase s = fun _ _ => 0) ∧ accountBase s = fun _ => 0
theorem initial : Timed.Verified boot code creationPlan {dsl}.init scalarSlots Initial := by
  verify_constructor_core with [accountBase, pairBase, condition]
    finish (first | exact Accounts.Sum.zero.1 | rfl | {arithmetic})
theorem deployed : Timed.Verified boot code creationPlan {dsl}.init slots
    (fun s => Safe s ∧ pairBase s = fun _ _ => 0) := by
  rw [safe_eq]
  exact AddressTail.deploy (fields := scalarSlots) (balances := accountBase)
    (Safe := fun s => condition s ∧ pairBase s = fun _ _ => 0) initial"""


def coverage(dsl, out, pairs, param, projection, *, native_hashes=False):
    read_ids, write_ids = pairs
    mode = "" if out.guarded else " false"
    # WidthGuard verifies the separate or fused guards before the memory trace.
    paths = ",\n".join(lift.read_memory(out.code, lift.width_tests(out.code, out.body_pc[i])[1]) for i in read_ids)
    traces = []
    for i in write_ids:
        try:
            path = lift.guarded(out.code, out.body_pc[i], arithmetic=True, memory_arithmetic=True)
            traces.append(("inl", path))
        except ValueError:
            traces.append(("inr", lift.guarded_reason(out.code, out.body_pc[i])))
    mixed = any(tag == "inr" for tag, _ in traces)
    changes = ",\n".join(f".{tag} {tr}" if mixed else tr for tag, tr in traces)
    catalog = (f"def pairErrors : List ErrorDecl := declared_errors {dsl.removeprefix('_root_.')}\n"
               if mixed else "")
    suffix = "Trace" if mixed else ""
    errors = " errors pairErrors" if mixed else ""
    if mixed and native_hashes:
        errors += " nativeHashes"
    return f"""def pairReadIds : List Nat := {read_ids}
def pairWriteIds : List Nat := {write_ids}
def pairPaths : List Emit := [{paths}]
{catalog}def pairChanges : List {"PairWrites" if mixed else "WidthGuard"}.Trace := [{changes}]
theorem pairQueries : ∀ d ∈ pick {dsl}.methods pairReadIds, PairQuery.Linked pairBase code router d{mode} :=
  PairQuery.{"certify" if out.guarded else "certifyAt"} (indices := pairReadIds) (queries := pairPaths) pairBase entries destinations
    wired rfl (by decide +kernel) (by replay_pair_reads)
theorem pairSemantics : obligations (PairWrites.Implements{suffix} events slots pairBase)
    (pick {dsl}.methods pairWriteIds) pairChanges := by
  replay_pair_updates slots with events using [scalarSlots, accountBase, pairBase]{errors}
theorem pairUpdates : ∀ d ∈ pick {dsl}.methods pairWriteIds,
    PairWrites.Linked events slots pairBase code router d{mode} :=
  PairWrites.certify{suffix} pairWriteIds pairChanges entries destinations wired
    rfl (by {"decide +kernel" if mixed else "verify_guard_paths"}) pairSemantics
theorem boundedPairs : DSL.Fixed.Stable (fun a => ∀ x y, pairBase a x y < 2^256) {dsl}.methods := by
  verify_pair_bounds pairBase
theorem unchangedPairs : PairInvariant.Preserves pairBase
    (pick {dsl}.methods (groups.flatMap Coverage.Group.indices)) := by
  verify_pair_unchanged pairBase
theorem regular : Coverage.Proofs code router slots events {dsl}.methods groups{mode} ∧
    Coverage.Supplied ready slots groups :=
  Batch.Mixed.regular (layout := fields) (reads := readIds) (writes := writeIds){param}
    queries updates remotes calls (by {projection})
    (fun _ h => h.1) (by intro s; simp [slots, scalarSlots, EVM.modulus])
theorem certified : Batch.PairCertificate boot code creationPlan {dsl}.init slots pairBase Safe
    router events {dsl}.methods groups pairReadIds pairWriteIds{mode} :=
  ⟨deployed, ⟨rows, entries⟩, (by intro s; simp [slots, scalarSlots]), preserved, bounded,
   boundedPairs, unchangedPairs, regular.1, regular.2, pairQueries, pairUpdates, by decide⟩"""


def indices(methods, getters, updates):
    """Indices are in the declared ABI, before any dispatcher permutation."""
    reads = [i for i, name in enumerate(methods) if name in getters.pairs]
    writes = [i for i, name in enumerate(methods) if "pairBase" in updates.rows.get(name, {})]
    return reads, writes


def assumptions(remote, *, callbacks=True):
    """Publish the domain of the history theorem even on a purely local ABI."""
    requires = ["LP.Separate", "PairHistory.Covers"]
    if remote:
        requires.append("Coverage.SupportedSeries")
    return {
        "profile": "abi-only" if remote else "local",
        "totality": "PairHistory.Total",
        **({"callbacks": "PairHistory.Callbacks"} if callbacks else {}),
        "requires": requires,
        "pairScope": {
            "LP.Separate": "Distinct ordered address pairs in the scope must have distinct LP.limit "
                           "storage keys. No global hash injectivity is assumed.",
            "PairHistory.Covers": "One scope covers the address pairs of all admitted table reads "
                                  "and writes throughout the call history, including delegated spends.",
        },
    }


def no_peers(dsl, source):
    # A local require can use the same trace group as a CALL. For such
    # handlers check DSL dependencies, independently of the proposed grouping.
    if fixed_source.profile(source) or re.search(r"\brequire\b", source):
        return f"(by verify_no_peers {dsl}.methods)"
    return "IR.Auto.Coverage.NoPeers.ofLocalRows (by rfl)"


def local_claim(dsl, local, source):
    if not local:
        return "", "", ""
    return ("import Hence.IR.Auto.Batch.LocalSeries\n",
            f"IR.Auto.Coverage.NoPeers {dsl}.methods gs ∧\n    ",
            no_peers(dsl, source) + ", ")


def direct(code):
    """A proposal only. The Lean checker verifies the complete entry and local partition."""
    return code.startswith(bytes.fromhex("5f3560e01c"))


def entry_proof(code, local):
    if not direct(code):
        return "", "total"
    if not local:
        raise ValueError("direct entry requires a local pair profile")
    return " false", "localTotal (by rfl)"


def local_policy(mode):
    return "(fun _ => by rfl)" if mode else "(by intro h; contradiction)"


def network_proof(certificate, mode):
    return f"IR.Auto.Batch.PairNetwork.deployments {certificate} {local_policy(mode)}"


def obligations(source, ns, boot, code, *, allow_constructor_suffix=False, local=False, callbacks=True,
                inline_images=True):
    """Only the archive reader for pre-v3 releases omits the callback theorem."""
    from fixed_views import image_literals, abi_expression
    from fixed_upgrade import uses_errors
    abi_json = abi_expression(ns) if fixed_source.profile(source) or uses_errors(source) else "abi.json"
    if type(allow_constructor_suffix) is not bool:
        raise ValueError("expected a boolean constructor suffix mode")
    mode, total = entry_proof(code, local)
    dsl = "_root_." + ns
    declarations, images = image_literals(boot, code, inline_images)
    runtime = str(list(code)) if inline_images else "pinnedRuntime"
    inputs = f"""{images} p {dsl}.init slots pairBase condition
      router events {dsl}.methods gs reads writes{mode}"""
    imports, claim, witness = local_claim(dsl, local, source)
    if fixed_source.profile(source):
        if ns != fixed_source.NAMESPACE:
            raise ValueError("invalid source model namespace")
        claim += f"{dsl}.Bound {dsl}.raw {dsl}.model {dsl}.methods events {dsl}.errors ∧\n    "
        witness += (f"{dsl}.bindSource (by decide +kernel) rfl rfl rfl (book_factory% {dsl}.raw) "
                    f"(by decide +kernel) (by book_bodies {dsl}.raw {dsl}.methods), ")
        claim += f"Batch.PairHistory.Properties {inputs} ∧\n    "
        witness += f"IR.Auto.Batch.PairHistory.Total.properties (FixedRequest.certified.{total}), "
    module = "Reentry" if callbacks else "PairNetwork"
    isolation = f"Batch.PairHistory.Callbacks {inputs} ∧\n    " if callbacks else ""
    evidence = f"IR.Auto.Batch.PairHistory.Total.reentry (FixedRequest.certified.{total}), " if callbacks else ""
    expected = imports + f"import Hence.IR.Auto.Batch.{module}\n" + source + f"""
namespace Hence.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
{declarations}def Delivery : Prop :=
  ∃ p router gs reads writes,
    Batch.PairCertificate {inputs} ∧
    Batch.PairHistory.Total {inputs} ∧
    {isolation}Batch.PairNetwork.Deployments {inputs} ∧
    FixedEntry.Interactions {runtime} ({dsl}.methods.map Endpoint.header) ∧
    FixedEntry.TailIndependent {runtime} ({dsl}.methods.map Endpoint.header) ∧
    Batch.PairFramed {runtime} slots pairBase condition {dsl}.methods reads writes{mode} ∧
    {claim}p.allowSuffix = {str(allow_constructor_suffix).lower()}
#eval IO.println ("ABI " ++ {abi_json}.compress)
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxHeartbeats {16000000 if fixed_source.profile(source) else 4000000}
set_option maxRecDepth 64000
theorem delivered : Delivery := by
  refine ⟨FixedRequest.creationPlan, FixedRequest.router, FixedRequest.groups,
    FixedRequest.pairReadIds, FixedRequest.pairWriteIds, ?_⟩
  rw [← FixedRequest.safe_eq]
  exact ⟨FixedRequest.certified, FixedRequest.certified.{total},
    {evidence}{network_proof("FixedRequest.certified", mode)}, FixedRequest.interactions, FixedRequest.tails,
    FixedRequest.certified.frame {local_policy(mode)}
      (by intros; simp [FixedRequest.slots, FixedRequest.scalarSlots]), {witness}rfl⟩
#print axioms delivered
end Hence.Request
"""
    return expected, binding
