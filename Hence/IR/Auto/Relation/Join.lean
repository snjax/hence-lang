import Hence.IR.Auto.Relation.Mixed
import Hence.IR.Auto.Relation.Blocks

/-! A checked join point for a guarded debit. The shared continuation below the
    branch can ignore three residual words on either path, so it needs only one proof. -/
namespace Hence.IR.Auto.Relation
open EVM
set_option maxRecDepth 12000

theorem joinedCosted {i : Input} {e : Storage.Env} {origin : Storage.State}
    {x y n gap pc deny : Nat} {spec : DSL.Contract} {layout : Layout} {relationName : String}
    {capacity : Nat} {c : Bytes}
    (u : Addr x) (v : Addr y) (amount : n < modulus)
    (initial : Sound spec layout relationName capacity origin)
    (bound : confined layout = true)
    (inv : ∀ n, spec.invariant (assigned (decode layout relationName origin) relationName x y n))
    (p : Reached c i e origin gap ⟨pc,[y,x,n],[]⟩ origin)
    (readOps : readForUpdate c pc = true)
    (branchOps : skipMaximum c (pc+20) (pc+39) = true)
    (debitOps : charge c (pc+27) deny true = true) :
    let a := decode layout relationName origin
    let old := table relationName a x y
    (old ≠ modulus - 1 ∧ ((e.static = true ∧ ∀ gas, Storage.run c i e gas origin = (.exception,origin)) ∨
        (e.static = false ∧ old < n ∧ Finished c i e origin (gap+26395) true [] origin))) ∨
      (n ≤ old ∧ ∃ (s : Storage.State) (r1 r2 r3 : Nat),
       decode layout relationName s = assigned a relationName x y (if old = modulus - 1 then old else old - n) ∧
       Sound spec layout relationName capacity s ∧ Writes capacity relationName origin s (decode layout relationName s) ∧
       state layout s = state layout origin ∧ s.logs = origin.logs ∧
       Reached c i e origin (gap+26395) ⟨pc+39,[r1,r2,r3],[]⟩ s) := by
  dsimp only
  have p := readForUpdate.run p readOps (by simp) u v initial.registry
  have width := initial.registry.width _ _ u v
  rcases skipMaximum.run (next := pc+39) p branchOps (by simp) width with ⟨maximum,p⟩ | ⟨active,p⟩
  · let t := (origin.touch (index y)).touch (slot (origin.current (index y)) x)
    have unchanged : t.current = origin.current := rfl
    obtain ⟨same,next⟩ := initial.same unchanged (ordinary bound (fun _ _ => rfl))
    refine Or.inr ⟨by omega,t,_,_,_,?_,next,Or.inl rfl,ordinary bound (fun _ _ => rfl),rfl,p.relax (by omega)⟩
    rw [same,ite_eq_left maximum]
    funext k
    by_cases key : k = DSL.Key.relation relationName x y
    · rw [key]; simp [assigned,table]
    simp [assigned,key]
  have proceed := charge.general (retain := true) (deny := deny) p debitOps (by simp) u v initial.registry
  rcases proceed with ⟨ro,halt⟩ | ⟨yes,proceed⟩
  · left; exact ⟨active,.inl ⟨ro,halt⟩⟩
  rcases proceed with ⟨short,halt⟩ | ⟨funded,s,done,logs,p⟩
  · left; exact ⟨active,.inr ⟨yes,short,halt⟩⟩
  have low : state layout s = state layout origin := by
    apply ordinary bound
    exact fun _ small => below initial u v (Nat.lt_of_le_of_lt (Nat.sub_le _ _) width) done small
  obtain ⟨matchState,ready,frame⟩ := stored initial u v
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) width) done low (inv _)
  refine Or.inr ⟨funded,s,_,_,_,?_,ready,frame,low,logs,p.relax (by simp)⟩
  rw [ite_eq_right active]
  exact matchState

theorem joined {i : Input} {e : Storage.Env} {origin : Storage.State}
    {x y n gap pc deny : Nat} {spec : DSL.Contract} {layout : Layout} {relationName : String}
    {capacity : Nat} {c : Bytes}
    (u : Addr x) (v : Addr y) (amount : n < modulus)
    (initial : Sound spec layout relationName capacity origin)
    (bound : confined layout = true)
    (inv : ∀ n, spec.invariant (assigned (decode layout relationName origin) relationName x y n))
    (p : Reached c i e origin gap ⟨pc,[y,x,n],[]⟩ origin)
    (readOps : readForUpdate c pc = true)
    (branchOps : skipMaximum c (pc+20) (pc+39) = true)
    (debitOps : charge c (pc+27) deny true = true) :
    let a := decode layout relationName origin
    let old := table relationName a x y
    (old ≠ modulus - 1 ∧ ((e.static = true ∧ ∀ gas, Storage.run c i e gas origin = (.exception,origin)) ∨
        (e.static = false ∧ old < n ∧ ∃ gas, Finished c i e origin gas true [] origin))) ∨
      (n ≤ old ∧ ∃ (s : Storage.State) (r1 r2 r3 : Nat),
       decode layout relationName s = assigned a relationName x y (if old = modulus - 1 then old else old - n) ∧
       Sound spec layout relationName capacity s ∧ Writes capacity relationName origin s (decode layout relationName s) ∧
       state layout s = state layout origin ∧ s.logs = origin.logs ∧
       Reached c i e origin (gap+26395) ⟨pc+39,[r1,r2,r3],[]⟩ s) := by
  have h := joinedCosted u v amount initial bound inv p readOps branchOps debitOps
  rcases h with ⟨active,ro | ⟨yes,short,halt⟩⟩ | ok
  · exact .inl ⟨active,.inl ro⟩
  · exact .inl ⟨active,.inr ⟨yes,short,_,halt⟩⟩
  · exact .inr ok

end Hence.IR.Auto.Relation
