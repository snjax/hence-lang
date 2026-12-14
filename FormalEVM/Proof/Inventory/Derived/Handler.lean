import FormalEVM.Proof.Inventory.Derived.Read
import FormalEVM.Proof.Inventory.Derived.Preserve

namespace FormalEVM.Proof.Inventory.Derived
open EVM IR.Region
open DSL.Inventory (Scheme Entry moveOutcome after)

def body (d : Scheme) (cfg : Config) (c : Bytes) (pc fail : Nat) (m : Entry) :=
  match m.op with
  | .read x =>
    if x = cfg.hidden then readCode c pc d.total (keys d cfg)
    else fmt.viewCode c pc (cfg.slot x)
  | .move x y =>
    if x = cfg.hidden then moveCode c pc fail d.total (cfg.slot y) (rest d cfg y) true
    else if y = cfg.hidden then moveCode c pc fail d.total (cfg.slot x) [] false
    else fmt.transfer c pc (cfg.slot x) (cfg.slot y) fail

variable {d : Scheme} {cfg : Config} {c : Bytes} {i : Input} {pc paid fail : Nat}

theorem handleMove {name first x y : String} {ks : List Nat} {other : Bool}
    (ok : d.Valid) (valid : Valid d cfg)
    (hf : first ∈ (physical d cfg).slots) (dir : Single d cfg first x y ks other)
    (h : Accepts d i ⟨name,.move x y⟩) (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bad : reject c fail = true)
    (bytes : moveCode c pc fail d.total (cfg.slot first) ks other = true) :
    Handles d (rep d cfg) c i ⟨name,.move x y⟩ := by
  intro e s st ev model
  obtain ⟨hx,hy,sep⟩ := ok.supported _ h.1
  obtain ⟨bound,eq⟩ := funding valid model hf dir
  have agreed : ∀ o t, d.contract.admits name (context i e st ⟨name,.move x y⟩) [] o t ↔
      o = moveOutcome (DSL.Inventory.get st x) (amount i) e.static ∧
      t = after st x y (amount i) e.static :=
    fun _ _ => DSL.Inventory.move ok h.1 ev.1 model.2.1 (read_lt 32 _)
  have actual := execute (e := e) bytes bad bound ok.bound dir.simple p
  by_cases funded : amount i ≤ DSL.Inventory.get st x
  · cases mode : e.static
    · simp only [moveOutcome,after,funded,mode,Bool.false_eq_true,↓reduceIte] at agreed
      obtain ⟨next,unchanged⟩ := preserve ok valid model hf dir hx hy sep funded e
      refine ⟨_,_,_,writeBudget s e paid d.total (cfg.slot first) ks other (amount i),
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
    let fee := questionFee s paid d.total (cfg.slot first) ks other + 5
    refine ⟨_,_,s,⟨fee,fee⟩,agreed,model,⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,
      Or.inr ⟨Or.inl rfl,rfl,rfl⟩,?_⟩
    intro gas
    rw [actual]
    simp only [response,eq,ite_eq_right funded]
    rfl

theorem handler (ok : d.Valid) (valid : Valid d cfg) (m : Entry) (i : Input)
    (h : Accepts d i m) (p : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bad : reject c fail = true) (bytes : body d cfg c pc fail m = true) :
    Handles d (rep d cfg) c i m := by
  obtain ⟨name,op⟩ := m
  cases op with
  | read x =>
    simp only [body] at bytes
    by_cases hidden : x = cfg.hidden
    · subst x
      rw [ite_eq_left rfl] at bytes
      exact handleRead ok valid h p bytes
    rw [ite_eq_right hidden] at bytes
    have live := (stored (cfg := cfg) ok).mpr ⟨hidden,ok.supported _ h.1⟩
    exact viewWithin (slot := cfg.slot) (paid := paid) live fmt ok h.1 fun _ _ =>
      Encoding.view bytes (Storage.Path.ofPure p)
  | move x y =>
    obtain ⟨hx,hy,sep⟩ := ok.supported _ h.1
    simp only [body] at bytes
    by_cases src : x = cfg.hidden
    · subst x
      rw [ite_eq_left rfl] at bytes
      exact handleMove ok valid ((stored ok).mpr ⟨Ne.symm sep,hy⟩) .credit h p bad bytes
    rw [ite_eq_right src] at bytes
    have a := (stored (cfg := cfg) ok).mpr ⟨src,hx⟩
    by_cases dst : y = cfg.hidden
    · subst y
      rw [ite_eq_left rfl] at bytes
      exact handleMove ok valid a .debit h p bad bytes
    rw [ite_eq_right dst] at bytes
    have b := (stored (cfg := cfg) ok).mpr ⟨dst,hy⟩
    exact moveWithin (paid := paid) a b fmt ok valid.2 h.1 fun _ _ fit sep room =>
      Encoding.execute bytes bad fit sep room (Storage.Path.ofPure p)

end FormalEVM.Proof.Inventory.Derived
