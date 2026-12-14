import FormalEVM.Proof.Inventory.Complement.Boot
import FormalEVM.Proof.Inventory.Complement.Read
import FormalEVM.Proof.Inventory.Complement.Write

namespace FormalEVM.Proof.Inventory.Complement
open EVM IR.Region
open DSL.Inventory (Scheme Entry moveOutcome after)

variable {d : Scheme} {kept : String} {c : Bytes} {i : Input} {pc paid fail : Nat}

theorem handleMove {name x y : String} (valid : d.Valid) (pair : Pair d kept)
    (h : Accepts d i ⟨name,.move x y⟩) (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bad : reject c fail = true)
    (ok : moveCode c pc fail d.total (decide (x ≠ kept)) = true) :
    Handles d (rep d kept) c i ⟨name,.move x y⟩ := by
  intro e s st ev model
  obtain ⟨hx,hy,sep⟩ := valid.supported _ h.1
  have eq := projection pair model hx
  have agreed : ∀ o t, d.contract.admits name (context i e st ⟨name,.move x y⟩) [] o t ↔
      o = moveOutcome (DSL.Inventory.get st x) (amount i) e.static ∧
      t = after st x y (amount i) e.static :=
    fun _ _ => DSL.Inventory.move valid h.1 ev.1 model.2.1 (read_lt 32 _)
  have actual := execute (e := e) ok bad (bound pair model) valid.bound p
  let other := decide (x ≠ kept)
  by_cases funded : amount i ≤ DSL.Inventory.get st x
  · cases mode : e.static
    · simp only [moveOutcome,after,funded,mode,Bool.false_eq_true,↓reduceIte] at agreed
      obtain ⟨next,unchanged⟩ := preserve valid pair model hx hy sep funded e
      refine ⟨_,_,_,writeBudget s e paid d.total other (amount i),
        agreed,next,unchanged,rfl,affordable,Or.inl ⟨0,rfl⟩,?_⟩
      intro gas
      rw [actual]
      simp only [response,eq,funded,mode,Bool.false_eq_true,↓reduceIte]
      rfl
    · simp only [moveOutcome,after,funded,mode,↓reduceIte] at agreed
      refine ⟨_,_,s,⟨0,0⟩,agreed,model,⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,
        Or.inr ⟨Or.inr ⟨mode,rfl⟩,rfl,rfl⟩,?_⟩
      intro gas
      rw [actual]
      simp only [response,eq,funded,mode,↓reduceIte]
      simp [settle]
  · simp only [moveOutcome,after,ite_eq_right funded] at agreed
    let fee := questionFee s paid d.total other + 5
    refine ⟨_,_,s,⟨fee,fee⟩,agreed,model,⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,
      Or.inr ⟨Or.inl rfl,rfl,rfl⟩,?_⟩
    intro gas
    rw [actual]
    simp only [response,eq,ite_eq_right funded]
    rfl

/-- No per-method proof. The router supplies exactly one accepted ABI entry
    and the path to its gated body. A selector of either kind is retained. -/
theorem handler (valid : d.Valid) (pair : Pair d kept) (m : Entry) (i : Input)
    (h : Accepts d i m) (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bad : reject c fail = true) (ok : body d kept c pc fail m = true) :
    Handles d (rep d kept) c i m := by
  obtain ⟨name,op⟩ := m
  cases op with
  | read field => exact handleRead valid pair h p ok
  | move x y => exact handleMove valid pair h p bad ok

end FormalEVM.Proof.Inventory.Complement
