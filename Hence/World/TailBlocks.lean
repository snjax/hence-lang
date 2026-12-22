import Hence.World.TailGraph
import Hence.IR.Auto.Offset

/-! Block certificates for kernel-only verification of a fixed image.

The worklist proposes the entry stacks once. The kernel checks the start
point and each proposed block against the original code. We follow each
fallthrough directly inside a block, so only jumps and the next JUMPDEST
need a table lookup. Neither a complete list of JUMPDESTs nor a sound
worklist implementation is assumed. -/
namespace Hence.World.Execution.Tail.Blocks
open Graph EVM.TailCheck

abbrev Rows := List Point
abbrev Plan := List (Nat × Nat × Rows)

def propose (jump : Shortcut) (code : EVM.Bytes) (sites : List (Nat × Nat)) : Plan :=
  sites.map fun (n,i) => (n,i,labels jump code n i)

def contains (rows : Rows) (pc : Nat) (xs : Stack) : Bool :=
  rows.any fun q => pc == q.1 && xs == q.2

def walk (code : EVM.Bytes) (jump : Shortcut) (size : Nat) (rows : Rows) :
    Nat → EVM.Bytes → Nat → Stack → Bool
  | 0, _, _, _ => false
  | fuel+1, b, pc, xs =>
    let op := (b.head?.getD 0).toNat
    if op == 0x36 then
      match jump code pc with
      | some dest => decide (0 < size) && contains rows dest.1 (dest.2.map some ++ xs)
      | none => false
    else
      forward id (fun x y => x && y ()) (fun _ => b.tail) size pc op xs fun n ys =>
        let next := b.tail.drop (EVM.width op)
        if n = pc + 1 + EVM.width op ∧ next.head?.getD 0 ≠ 0x5b then
          walk code jump size rows fuel next n ys
        else contains rows n ys

def valid (code : EVM.Bytes) (jump : Shortcut) (size pc : Nat) (rows : Rows) : Bool :=
  contains rows pc [] && rows.all fun (i,xs) =>
    walk code jump size rows 768 (IR.Auto.Offset.suffix code i) i xs

variable {code : EVM.Bytes} {jump : Shortcut} {size pc : Nat} {rows : Rows}

theorem checked (sound : Sound jump) (ok : valid code jump size pc rows = true) :
    Body code size pc := by
  obtain ⟨root,all⟩ := Bool.and_eq_true_iff.mp ok
  let good := fun i xs => ∃ fuel, walk code jump size rows fuel (code.drop i) i xs = true
  have mem (i xs) (pass : contains rows i xs = true) : good i xs := by
    obtain ⟨⟨k,ys⟩,entry,eq⟩ := List.any_eq_true.mp pass
    obtain ⟨rfl,rfl⟩ : i = k ∧ xs = ys := by simpa using eq
    refine ⟨768,?_⟩
    exact IR.Auto.Offset.suffix_eq code i ▸ List.all_eq_true.mp all _ entry
  apply Graph.closed sound good (mem _ _ root)
  rintro i xs ⟨_|fuel,h⟩
  · contradiction
  rw [walk] at h
  dsimp only at h
  split at h
  · split at h
    · rename_i dest found
      obtain ⟨pos,pass⟩ := Bool.and_eq_true_iff.mp h
      exact .inl ⟨_,found,of_decide_eq_true pos,mem _ _ pass⟩
    contradiction
  right
  simp only [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.tail_drop] at h
  unfold accepts branch successors
  refine ⟨_,h,?_⟩
  intro n ys test
  split at test
  · rename_i next
    refine ⟨fuel,?_⟩
    rw [List.drop_drop,← next.1] at test
    exact test
  exact mem _ _ test

def Cert (code : EVM.Bytes) (jump : Shortcut) : Plan → Prop
  | [] => True
  | (n,i,r)::rs => valid code jump n i r = true ∧ Cert code jump rs

def points (plan : Plan) := plan.map fun (n,i,_) => (n,i)

theorem bodies {sites : List (Nat × Nat)} (sound : Sound jump)
    (plan : Plan) (same : points plan = sites) (ok : Cert code jump plan) :
    ∀ row ∈ sites, Body code row.1 row.2 := by
  subst sites
  induction plan with
  | nil => simp [points]
  | cons p ps ih =>
    rcases p with ⟨n,i,r⟩
    rw [Cert] at ok
    intro row mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact checked sound ok.1
    exact ih ok.2 _ h

end Hence.World.Execution.Tail.Blocks
