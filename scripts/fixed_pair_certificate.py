"""Bind binary-table method coverage and scoped history semantics to the same image."""
import re

import fixed_source
from backend import fixed_updates, lift


def select(pairs, reads, writes):
    """Keep original ABI indices, including for interleaved external calls."""
    result = []
    groups = (reads, writes)
    if len(pairs) == 4:
        groups += ([i for i in writes if i not in pairs[1]], pairs[1])
    for indices, available in zip(pairs, groups, strict=True):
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


def delayed_coverage(dsl, out, indices, *, table, native_hashes):
    """Trace every path up to the first effect with the actual static flag."""
    prefix = "delayedPair" if table else "delayed"
    flag = str(table).lower()
    mode = "" if out.guarded else " false"
    traces = ",\n".join(lift.guarded_reason(out.code, out.body_pc[i], delayed=True) for i in indices)
    replay = (f"replay_pair_updates slots with events using [scalarSlots, accountBase, pairBase, "
              f"{dsl}.barrier, {dsl}.Row.barrier, {dsl}.model, List.find?, List.take] errors pairErrors"
              + (" nativeHashes" if native_hashes else "") if indices else "exact True.intro")
    barrier = f"({dsl}.barrier {dsl}.model)"
    return f"""def {prefix}Paths : List Deferred.Trace := [{traces}]
theorem {prefix}Semantics : obligations (PairWrites.DeferredBody {flag} {barrier} events slots pairBase)
    (pick {dsl}.methods {prefix}Ids) {prefix}Paths := by
  {replay}
theorem {prefix}Updates : ∀ d ∈ pick {dsl}.methods {prefix}Ids,
    PairWrites.Delayed {flag} {barrier} events slots pairBase code router d{mode} :=
  PairWrites.certifyDeferred {prefix}Ids {prefix}Paths entries destinations wired
    rfl (by decide +kernel) {prefix}Semantics
"""


def coverage(dsl, out, pairs, param, projection, *, native_hashes=False):
    mode = "" if out.guarded else " false"
    read_ids, write_ids = pairs[:2]
    source = dsl == "_root_." + fixed_source.NAMESPACE
    if len(pairs) > 2 and not source:
        raise ValueError("deferred guards require a source book")
    early, spends = pairs[2:] if len(pairs) > 2 else ([], [])
    plain = [i for i in write_ids if i not in spends]
    basic = "basicGroups" if source else "groups"
    ordinary = "ordinaryPairIds" if source else "pairWriteIds"
    index_defs = f"def pairWriteIds : List Nat := {write_ids}"
    evidence = """(fun g hg d hd => .inl (regular.1.member hg d hd)), regular.2, pairQueries,
   (fun d hd => .inl (pairUpdates d hd))"""
    extra = ""
    if source:
        index_defs = f"""def ordinaryPairIds : List Nat := {plain}
def delayedPairIds : List Nat := {spends}
def pairWriteIds : List Nat := ordinaryPairIds ++ delayedPairIds"""
        extra = delayed_coverage(dsl, out, early, table=False, native_hashes=native_hashes)
        extra += delayed_coverage(dsl, out, spends, table=True, native_hashes=native_hashes)
        extra += f"""theorem noPairSpend : ∀ d ∈ pick {dsl}.methods delayedIds, Accounts.spends d.header = false := by
  have ok : (pick {dsl}.methods delayedIds).all (fun d => !Accounts.spends d.header) = true := by decide +kernel
  simpa using List.all_eq_true.mp ok
theorem staticPaths : PairWrites.StaticPaths ({dsl}.barrier {dsl}.model) events slots pairBase Safe
    code router {dsl}.methods{mode} := by
  refine ⟨readIds ++ pairReadIds,writeIds,ordinaryPairIds,delayedIds,delayedPairIds,
    by decide,by decide +kernel,?_,updates.2,pairUpdates,delayedUpdates,delayedPairUpdates⟩
  repeat' first | exact True.intro | refine ⟨(by intros; rfl),?_⟩
"""
        evidence = """(by
     intro g hg d hd
     rcases List.mem_cons.mp hg with rfl | tail
     · exact .inr ⟨rfl,noPairSpend d hd,_,delayedUpdates d hd⟩
     · exact .inl (regular.1.member tail d hd)),
   Coverage.Supplied.cons (fun a s h => ⟨h.1,trivial⟩) regular.2, pairQueries,
   (by
     intro d hd
     simp only [pairWriteIds,pick,List.filterMap_append,List.mem_append] at hd
     rcases hd with hd|hd
     · exact .inl (pairUpdates d hd)
     · exact .inr ⟨_,delayedPairUpdates d hd⟩)"""
    # WidthGuard verifies the separate or fused guards before the memory trace.
    paths = ",\n".join(lift.read_memory(out.code, lift.width_tests(out.code, out.body_pc[i])[1]) for i in read_ids)
    traces = []
    for i in plain:
        try:
            path = lift.guarded(out.code, out.body_pc[i], arithmetic=True, memory_arithmetic=True)
            traces.append(("inl", path))
        except ValueError:
            traces.append(("inr", lift.guarded_reason(out.code, out.body_pc[i])))
    mixed = any(tag == "inr" for tag, _ in traces)
    changes = ",\n".join(f".{tag} {tr}" if mixed else tr for tag, tr in traces)
    catalog = (f"def pairErrors : List ErrorDecl := declared_errors {dsl.removeprefix('_root_.')}\n"
               if mixed or early or spends else "")
    suffix = "Trace" if mixed else ""
    errors = " errors pairErrors" if mixed else ""
    if mixed and native_hashes:
        errors += " nativeHashes"
    return f"""def pairReadIds : List Nat := {read_ids}
{index_defs}
def pairPaths : List Emit := [{paths}]
{catalog}def pairChanges : List {"PairWrites" if mixed else "WidthGuard"}.Trace := [{changes}]
theorem pairQueries : ∀ d ∈ pick {dsl}.methods pairReadIds, PairQuery.Linked pairBase code router d{mode} :=
  PairQuery.{"certify" if out.guarded else "certifyAt"} (indices := pairReadIds) (queries := pairPaths) pairBase entries destinations
    wired rfl (by decide +kernel) (by replay_pair_reads)
theorem pairSemantics : obligations (PairWrites.Implements{suffix} events slots pairBase)
    (pick {dsl}.methods {ordinary}) pairChanges := by
  replay_pair_updates slots with events using [scalarSlots, accountBase, pairBase]{errors}
theorem pairUpdates : ∀ d ∈ pick {dsl}.methods {ordinary},
    PairWrites.Linked events slots pairBase code router d{mode} :=
  PairWrites.certify{suffix} {ordinary} pairChanges entries destinations wired
    rfl (by {"decide +kernel" if mixed else "verify_guard_paths"}) pairSemantics
{extra}theorem boundedPairs : DSL.Fixed.Stable (fun a => ∀ x y, pairBase a x y < 2^256) {dsl}.methods := by
  verify_pair_bounds pairBase
theorem unchangedPairs : PairInvariant.Preserves pairBase
    (pick {dsl}.methods (groups.flatMap Coverage.Group.indices)) := by
  verify_pair_unchanged pairBase
theorem regular : Coverage.Proofs code router slots events {dsl}.methods {basic}{mode} ∧
    Coverage.Supplied ready slots {basic} :=
  Batch.Mixed.regular (layout := fields) (reads := readIds) (writes := writeIds){param}
    queries updates remotes calls (by {projection})
    (fun _ h => h.1) (by intro s; simp [slots, scalarSlots, EVM.modulus])
theorem certified : Batch.PairCertificate boot code creationPlan {dsl}.init slots pairBase Safe
    router events {dsl}.methods groups pairReadIds pairWriteIds{mode} :=
  ⟨deployed, ⟨rows, entries⟩, (by intro s; simp [slots, scalarSlots]), preserved, bounded,
   boundedPairs, unchangedPairs, {evidence}, by decide⟩"""


def indices(methods, getters, updates, out=None):
    """Indices are in the declared ABI, before any dispatcher permutation."""
    reads = [i for i, name in enumerate(methods) if name in getters.pairs]
    writes = [i for i, name in enumerate(methods) if "pairBase" in updates.rows.get(name, {})]
    # The replay gets no optimizer settings. Read the actual barrier
    # position after the width checks, then certify every path from bytes.
    probes = []
    for i, name in enumerate(methods):
        row = updates.rows.get(name)
        if not row:
            continue
        if "probe" in row:
            probes.append(i)
        elif out is not None and fixed_updates.move_amount_offset(row) is not None:
            _, pc = lift.width_tests(out.code, out.body_pc[i])
            if not out.code.startswith((lift.LOCAL, lift.ACQUIRE), pc):
                probes.append(i)
    if probes:
        return reads, writes, [i for i in probes if i not in writes], [i for i in probes if i in writes]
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
        claim += (f"(∃ factory, (DSL.Source.Factory.parse {dsl}.raw).toOption = some factory ∧\n"
                  f"      {dsl}.Statics {dsl}.model factory.program.contract factory.program.contract.methods {dsl}.methods) ∧\n"
                  f"    Batch.PairWrites.StaticPaths ({dsl}.barrier {dsl}.model) events slots pairBase condition\n"
                  f"      {runtime} router {dsl}.methods{mode} ∧\n    ")
        witness += (f"⟨book_factory% {dsl}.raw, by decide +kernel, "
                    f"by book_bodies {dsl}.raw {dsl}.methods static {dsl}.model⟩, FixedRequest.staticPaths, ")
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
