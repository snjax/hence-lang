import FormalEVM.IR.Auto.Batch.PairScope

/-! One separation check for a code change. Decode the same sample against
both method tables so a key first used after replacement is tracked from
the start, even if its selector was previously unknown. -/
namespace FormalEVM.IR.Auto.Batch.PairScope
open DSL.Fixed

variable {α β : Type}

def shared (earlier : List (Endpoint α)) (re we : List Nat)
    (later : List (Endpoint β)) (rl wl : List Nat) (qs : List Request) : List Key :=
  let calls := qs.map probe
  collect earlier re we calls ++ collect later rl wl calls

/-- Either version may access any key from the combined sample. The two
histories use the same scope across the storage-preserving code switch. -/
def Both (earlier : List (Endpoint α)) (re we : List Nat)
    (later : List (Endpoint β)) (rl wl : List Nat) (qs : List Request) : Prop :=
  let entries := shared earlier re we later rl wl qs
  ∃ live, LP.Separate live ∧
    (∀ f, keys earlier re we f ⊆ entries → PairHistory.Covers earlier re we live f) ∧
    (∀ f, keys later rl wl f ⊆ entries → PairHistory.Covers later rl wl live f)

variable {earlier : List (Endpoint α)} {later : List (Endpoint β)}
  {re we rl wl : List Nat} {qs : List Request}

theorem both (h : check (fun k => LP.limit k.1 k.2) (shared earlier re we later rl wl qs) = true) :
    Both earlier re we later rl wl qs :=
  ⟨_,separate h,fun _ inside => includes inside,fun _ inside => includes inside⟩

/-- Existing single-version membership proofs also suffice. -/
theorem Both.within (h : Both earlier re we later rl wl qs) :
    ∃ live, LP.Separate live ∧
      (∀ f, Within earlier re we qs f → PairHistory.Covers earlier re we live f) ∧
      (∀ f, Within later rl wl qs f → PairHistory.Covers later rl wl live f) := by
  obtain ⟨live,sep,old,new⟩ := h
  exact ⟨live,sep,
    fun f inside => old f fun _ used => List.mem_append_left _ (inside used),
    fun f inside => new f fun _ used => List.mem_append_right _ (inside used)⟩

end FormalEVM.IR.Auto.Batch.PairScope
