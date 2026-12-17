import FormalEVM.DSL.Protected
import FormalEVM.IR.Auto.Batch.JournalABI

namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution
open DSL.Fixed (Header)

/-- Check every catalog entry reachable by one of the allowed selectors.
    A collision must satisfy the same restriction on both methods. -/
def protectedHeaders (spec : DSL.Contract) (field : String) (entries hs : List Header)
    (auth : Bool) : Bool :=
  let tags := hs.map fun h => EVM.methodID h.canonical
  entries.all fun h =>
    spec.protects field h.name auth || decide (EVM.methodID h.canonical ∉ tags)

variable {scope : Type} {c : Leaf.Catalog scope} {hs : List Header} {field : String}
    {f : Frame} {live : scope} {j : State} {o : Outcome} {s t : DSL.State} {auth : Bool}

private theorem protectsResponse {h : Header} {ctx : DSL.Context}
    {ans : Leaf.Result} {out : Nat → Bytes}
    (ok : c.profile.spec.protects field h.name auth = true)
    (sender : auth = true → ctx.sender ≠ ctx.read (.scalar field))
    (reply : c.response h ctx ans out) : ans.2 (.scalar field) = ctx.read (.scalar field) := by
  rcases reply with ⟨_, _, admitted⟩ | ⟨r, _, _, admitted⟩
  · exact DSL.Contract.protected_eq ok sender admitted
  unfold Leaf.ResultABI.admits at admitted
  split at admitted
  · exact DSL.Contract.protected_eq ok sender admitted.2
  · exact DSL.Contract.protected_eq ok sender admitted.2
  · obtain ⟨_, ⟨_, _, _, same⟩, _⟩ := admitted
    exact congrFun same _

theorem protectedEntry
    (pass : protectedHeaders c.profile.spec field c.entries hs auth = true)
    (hit : allows hs f)
    (sender : auth = true → f.sender.val ≠ s (.scalar field))
    (applied : c.applied live j f o s t) : t (.scalar field) = s (.scalar field) := by
  obtain ⟨h, mem, matched, _, ans, out, reply, _, rfl⟩ := applied
  split
  · obtain ⟨other, entry, allowed⟩ := hit
    simp only [Leaf.matchesHeader, decide_eq_true_eq] at matched allowed
    have same := allowed.2.2.1.symm.trans matched.2.2.1
    have ok := Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass h mem)
    exact protectsResponse (ok.resolve_right fun excluded =>
      of_decide_eq_true excluded (List.mem_map.mpr ⟨other, entry, same⟩)) sender reply
  · rfl

end FormalEVM.IR.Auto.Batch.JournalReplay
