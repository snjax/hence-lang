import FormalEVM.Exchange.Prepare

namespace FormalEVM.Exchange
open World World.Execution
open DSL.Exchange (Direction Exact)
open Token (arg)
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

def preparationCost (j : State) (f : Frame) :=
  amountCost (Pure.input f) + 17 + 2 + reserveFee (project j f.owner)

def staged (j : State) (f : Frame) (gas n r : Nat) : Process :=
  let s := project j f.owner
  { env := {f with gas := gas}
    cpu := gasFrame f.owner (s.current 0) n r
    journal := patch j f.owner (s.touch 0) }

def prepared (j : State) (f : Frame) (r : Nat) :=
  staged j f (f.gas - preparationCost j f) (arg (Pure.input f) 4) r

variable {j : State} {f : Frame} {d : Direction} {t : Exact} {target : Address}

theorem preparationBound (j : State) (f : Frame) : preparationCost j f ≤ 2415 := by
  have h := amountBound (Pure.input f)
  unfold preparationCost reserveFee EVM.Storage.sloadCost
  split <;> omega

private theorem balanceSite {p : Process} {n r : Nat} (img : image p = code)
    (cpu : p.cpu = gasFrame p.env.owner target.val n r) :
    Balance.Site p target [n,r] := by
  constructor
  · rw [opcode,img,cpu]
    exact (show (code[939]?.getD 0).toNat = 0x5a from by decide +kernel)
  · rw [img,cpu]
    exact (show code[940]? = some 0xfa from by decide +kernel)
  · rw [cpu]; rfl
  · rw [cpu]; rfl
  · simp

theorem stagedSite (img : j.ledger.code f.codeAt = code)
    (slot : (project j f.owner).current 0 = target.val) (gas n r : Nat) :
    Balance.Site (staged j f gas n r) target [n,r] := by
  refine balanceSite (p := staged j f gas n r) ?_ ?_
  · exact img
  · rw [← slot]
    rfl

theorem preparedSite (img : j.ledger.code f.codeAt = code)
    (slot : (project j f.owner).current 0 = target.val) (r : Nat) :
    Balance.Site (prepared j f r) target [arg (Pure.input f) 4,r] :=
  stagedSite (j := j) (f := f) img slot (f.gas - preparationCost j f) (arg (Pure.input f) 4) r

private theorem stageAux (img : j.ledger.code f.codeAt = code) {fee n r : Nat}
    (before : EVM.Storage.Plain code (Pure.input f) (context j f) {} (project j f.owner) fee
        ⟨927,[n,r],headWord⟩ (project j f.owner)) :
    eval j (start j f) =
      if f.gas < fee + 2 + reserveFee (project j f.owner) then some ⟨j,.exception,0,[]⟩
      else eval j (staged j f (f.gas - (fee + 2 + reserveFee (project j f.owner))) n r) := by
  let s := project j f.owner
  let b : EVM.Frame := ⟨927,[n,r],headWord⟩
  let p := next (start j f) fee b j
  let q := next p 2 (queryFrame f.owner n r) j
  have first : EVM.Storage.Plain (image (start j f)) (Pure.input f) (context j f) {} s fee b s := by
    rw [show image (start j f) = code from img]
    exact before
  by_cases low : f.gas < fee
  · rw [ite_eq_left (by omega)]
    exact storage_short (p := start j f) first low j
  have enter : eval j (start j f) = eval j p := by
    have h := eval_storage (p := start j f) first (Nat.le_of_not_lt low) j
    simpa only [p,next,applyStorage,s,start,patch_project] using h
  rw [enter]
  have op : opcode p = 0x30 := by
    rw [opcode,show image p = code from img]
    exact (show (code[927]?.getD 0).toNat = 0x30 from by decide +kernel)
  have act := step_address op
  by_cases tiny : f.gas - fee < 2
  · rw [ite_eq_left (by omega)]
    exact short act tiny j
  have same : eval j p = eval j q :=
    eval_advance act (by decide) (Nat.le_of_not_lt tiny) (Nat.zero_le _) (by simp [p,next,b]) j
  rw [same]
  have tail : EVM.Storage.Plain (image q) (Pure.input q.env) (context q.journal q.env)
      q.cpu (project q.journal q.env.owner) (reserveFee s)
      (gasFrame f.owner (s.current 0) n r) (s.touch 0) := by
    rw [show image q = code from img]
    exact encodeAndLoad _ _ _ _ _ _
  split
  · exact storage_short (p := q) tail (by change f.gas - fee - 2 < reserveFee (project j f.owner); omega) j
  · have h := eval_storage (p := q) tail (by change reserveFee (project j f.owner) ≤ f.gas - fee - 2; omega) j
    simpa only [applyStorage,q,p,next,start,staged,Nat.sub_sub,s] using h

/-- Before GAS there are no child calls. Insufficient gas anywhere up to
    that instruction rolls back exactly to the frame entry journal. -/
theorem prepare (img : j.ledger.code f.codeAt = code)
    (ok : Decodes (quoteMethod d t) (Pure.input f)) (pos : arg (Pure.input f) 4 ≠ 0) :
    eval j (start j f) =
      if f.gas < preparationCost j f then some ⟨j,.exception,0,[]⟩
      else eval j (prepared j f (landing d t)) := by
  exact stageAux img (queryStart ok (context j f) (project j f.owner) pos)

end FormalEVM.Exchange
