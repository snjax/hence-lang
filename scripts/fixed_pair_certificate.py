"""Generate method coverage for a mixed ABI with a binary address table.

The table needs a cell agreement premise that ordinary Fixed groups do not
carry. Keep its coverage distinct from a certificate for entire histories.
"""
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


def coverage(dsl, out, pairs, param, projection):
    read_ids, write_ids = pairs
    # WidthGuard verifies both 9-byte address checks before the memory trace.
    paths = ",\n".join(lift.read_memory(out.code, out.body_pc[i] + 18) for i in read_ids)
    changes = ",\n".join(lift.guarded(out.code, out.body_pc[i], arithmetic=True,
                                      memory_arithmetic=True) for i in write_ids)
    return f"""def pairReadIds : List Nat := {read_ids}
def pairWriteIds : List Nat := {write_ids}
def pairPaths : List Emit := [{paths}]
def pairChanges : List WidthGuard.Trace := [{changes}]
theorem pairQueries : ∀ d ∈ pick {dsl}.methods pairReadIds, PairQuery.Linked pairBase code router d :=
  PairQuery.certify (indices := pairReadIds) (queries := pairPaths) pairBase entries destinations
    wired rfl (by decide +kernel) (by replay_pair_reads)
theorem pairSemantics : obligations (PairWrites.Implements events slots pairBase)
    (pick {dsl}.methods pairWriteIds) pairChanges := by
  replay_pair_updates slots with events using [scalarSlots, accountBase, pairBase]
theorem pairUpdates : ∀ d ∈ pick {dsl}.methods pairWriteIds,
    PairWrites.Linked events slots pairBase code router d :=
  PairWrites.certify pairWriteIds pairChanges entries destinations wired
    rfl (by verify_guard_paths) pairSemantics
theorem boundedPairs : DSL.Fixed.Stable (fun a => ∀ x y, pairBase a x y < 2^256) {dsl}.methods := by
  verify_pair_bounds pairBase
theorem unchangedPairs : PairInvariant.Preserves pairBase
    (pick {dsl}.methods (groups.flatMap Coverage.Group.indices)) := by
  verify_pair_unchanged pairBase
theorem regular : Coverage.Proofs code router slots events {dsl}.methods groups ∧
    Coverage.Supplied ready slots groups :=
  Batch.Mixed.regular (layout := fields) (reads := readIds) (writes := writeIds){param}
    queries updates remotes calls (by {projection})
    (fun _ h => h.1) (by intro s; simp [slots, scalarSlots, EVM.modulus])
theorem certified : Batch.PairCertificate boot code creationPlan {dsl}.init slots pairBase Safe
    router events {dsl}.methods groups pairReadIds pairWriteIds :=
  ⟨deployed, ⟨rows, entries⟩, (by intro s; simp [slots, scalarSlots]), preserved, bounded,
   boundedPairs, unchangedPairs, regular.1, regular.2, pairQueries, pairUpdates, by decide⟩"""


def indices(methods, getters, updates):
    """Indices are in the declared ABI, before any dispatcher permutation."""
    reads = [i for i, name in enumerate(methods) if name in getters.pairs]
    writes = [i for i, name in enumerate(methods) if "pairBase" in updates.rows.get(name, {})]
    return reads, writes


def obligations(source, ns, boot, code, *, allow_constructor_suffix=False):
    """A method-coverage test. It deliberately cannot discharge Timed.TotalWithPeers."""
    if type(allow_constructor_suffix) is not bool:
        raise ValueError("expected a boolean constructor suffix mode")
    dsl = "_root_." + ns
    expected = "import FormalEVM.IR.Auto.Batch.PairCertificate\n" + source + f"""
namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def Delivery : Prop :=
  ∃ p router gs reads writes,
    Batch.PairCertificate {list(boot)} {list(code)} p {dsl}.init slots pairBase condition
      router events {dsl}.methods gs reads writes ∧ p.allowSuffix = {str(allow_constructor_suffix).lower()}
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000
theorem delivered : Delivery := by
  refine ⟨FixedRequest.creationPlan, FixedRequest.router, FixedRequest.groups,
    FixedRequest.pairReadIds, FixedRequest.pairWriteIds, ?_, rfl⟩
  rw [← FixedRequest.safe_eq]
  exact FixedRequest.certified
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding
