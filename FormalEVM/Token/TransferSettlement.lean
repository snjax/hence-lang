import FormalEVM.Token.TransferCall
import FormalEVM.Token.BalanceCall

/-! The parent continuation after GAS and CALL. Depth refusal, out of gas
    and token errors leave the current logical token state in place. -/
namespace FormalEVM.Token.Fixed
open World World.Execution World.Execution.Transfer
set_option maxRecDepth 16000
set_option maxHeartbeats 460000
attribute [local irreducible] EVM.keccak EVM.methodID

def TransferBill.afterCall (bill : TransferBill) (p : Process) (token : Address) (r : Request)
    (rest : List Nat) : Process :=
  if p.journal.depth+1 > 1024 then declined p token r rest
  else finish p token r rest (bill.answer p token (grant p token))

def TransferBill.state (bill : TransferBill) (p : Process) (token : Address)
    (s next : DSL.State) : DSL.State :=
  if p.journal.depth+1 > 1024 ∨ grant p token < bill.need then s else next

def TransferBill.budget (bill : TransferBill) (p : Process) (token : Address) :=
  Transfer.fee p token + bill.need + (bill.need - 1) / 63

theorem TransferBill.budget_iff (bill : TransferBill) (p : Process) (token : Address) :
    bill.budget p token ≤ p.env.gas ↔
      Transfer.fee p token ≤ p.env.gas ∧ bill.need ≤ grant p token :=
  balanceBudget_iff _ _ _

variable {p : Process} {token : Address} {r : Request} {keys : Scope} {rest : List Nat}
  {spec : DSL.Contract} {s next : DSL.State} {out : DSL.Outcome} {bill : TransferBill}

namespace TransferReport

variable (h : TransferReport spec keys p token r s out next bill)
include h

theorem call :
    run (Transfer.entry p token) (child p token r) =
      some (bill.answer p token (grant p token)) := h.executes _

theorem execute (site : Site p token r rest) (j : State) :
    eval j p = if p.env.gas < Transfer.fee p token then some ⟨j,.exception,0,p.observations⟩
      else eval j (bill.afterCall p token r rest) := by
  rw [site.execute,h.call,TransferBill.afterCall]
  split
  · rfl
  split <;> rfl

theorem steps (site : Site p token r rest) (paid : Transfer.fee p token ≤ p.env.gas) :
    Path p (bill.afterCall p token r rest) := by
  rw [TransferBill.afterCall]
  split
  · exact site.deep paid (by assumption)
  · exact site.returned paid (by omega) h.call

theorem accepted (rest : List Nat) :
    Transfer.accepted (bill.afterCall p token r rest) ↔
      p.journal.depth+1 ≤ 1024 ∧ bill.need ≤ grant p token ∧ out.result = .success 1 := by
  rw [TransferBill.afterCall]
  split
  next deep => simp [declined_not_accepted,Nat.not_le_of_lt deep]
  next depth =>
    rw [accepted_iff,TransferBill.answer]
    split
    next low => simp [Wire.decode,Nat.not_le_of_lt low]
    next enough =>
      rw [and_iff_right (Nat.le_of_not_lt depth),and_iff_right (Nat.le_of_not_lt enough)]
      cases h.effect with
      | commit =>
        have good : Wire.decode .bool (.returned (EVM.write 32 1)) = .value 1 := by
          simpa only [Wire.pack,List.append_nil] using Wire.bool_true []
        exact iff_of_true good rfl
      | _ => simp [Wire.decode]

/-- The gas bound includes the EIP-150 reserve. A complete budget and
    positive ABI response are both necessary for a successful payment. -/
theorem accepted_iff (rest : List Nat) :
    (Transfer.fee p token ≤ p.env.gas ∧ Transfer.accepted (bill.afterCall p token r rest)) ↔
      p.journal.depth+1 ≤ 1024 ∧ bill.budget p token ≤ p.env.gas ∧ out.result = .success 1 := by
  rw [h.accepted,bill.budget_iff]
  exact ⟨fun ⟨f,d,g,o⟩ => ⟨d,⟨f,g⟩,o⟩,fun ⟨d,⟨f,g⟩,o⟩ => ⟨f,d,g,o⟩⟩

theorem journal (rest : List Nat) :
    (bill.afterCall p token r rest).journal =
      if p.journal.depth+1 > 1024 ∨ grant p token < bill.need then p.journal.touch token
      else patch (p.journal.touch token) token bill.post := by
  rw [TransferBill.afterCall]
  split
  next deep => rw [ite_eq_left (Or.inl deep),declined_journal]
  next depth =>
    rw [TransferBill.answer]
    split
    next low => rw [ite_eq_left (Or.inr low),rollback rfl]
    next high =>
      rw [ite_eq_right (not_or_intro depth high)]
      cases h.effect with
      | commit => rw [committed rfl]; rfl
      | _ =>
        rw [rollback rfl]
        exact (patch_project (p.journal.touch token) token).symm

theorem preserves (valid : Reachable spec s) (rep : Represents keys (project p.journal token) s)
    (rest : List Nat) :
    Reachable spec (bill.state p token s next) ∧
      Represents keys (project (bill.afterCall p token r rest).journal token)
        (bill.state p token s next) := by
  rw [h.journal,TransferBill.state]
  split
  · exact ⟨valid,rep⟩
  · rw [project_patch]
    have accepted := (h.rule out next).mpr ⟨rfl,rfl⟩
    refine ⟨.call valid accepted,?_⟩
    cases h.effect with
    | commit _ matchPost _ _ => exact matchPost
    | _ => exact rep

theorem frame (rest : List Nat) (k : Nat) (outside : ¬TransferWrites p r k) :
    (bill.afterCall p token r rest).journal.ledger.state.current token k =
      p.journal.ledger.state.current token k := by
  rw [h.journal]
  split
  · rfl
  · have unchanged : bill.post.current k = p.journal.ledger.state.current token k := by
      cases h.effect with
      | commit _ _ keeps _ => exact keeps k outside
      | _ => rfl
    simp [patch,unchanged]

theorem other (rest : List Nat) {addr : Address} (away : addr ≠ token) :
    (bill.afterCall p token r rest).journal.ledger.state.current addr =
      p.journal.ledger.state.current addr ∧
    (bill.afterCall p token r rest).journal.warmSlot addr = p.journal.warmSlot addr := by
  rw [h.journal]
  split <;> simp [patch,away,Calls.Journal.touch]

theorem unchanged (rest : List Nat) :
    let j := (bill.afterCall p token r rest).journal
    j.ledger.code = p.journal.ledger.code ∧
    j.ledger.balance = p.journal.ledger.balance ∧
    j.ledger.nonce = p.journal.ledger.nonce ∧
    j.ledger.state.original = p.journal.ledger.state.original ∧
    j.ledger.state.transient = p.journal.ledger.state.transient ∧
    j.ledger.state.timestamp = p.journal.ledger.state.timestamp ∧
    j.depth = p.journal.depth := by
  rw [h.journal]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem spent (rest : List Nat) :
    (bill.afterCall p token r rest).env.gas =
      if p.journal.depth+1 > 1024 then p.env.gas - Transfer.fee p token
      else p.env.gas - (Transfer.fee p token +
        (grant p token - (bill.answer p token (grant p token)).gasLeft)) := by
  rw [TransferBill.afterCall]
  split
  · exact declined_gas ..
  · exact exactGas h.call _

theorem failed (no : Transfer.accepted (bill.afterCall p token r rest) → False) :
    (bill.afterCall p token r rest).journal = p.journal.touch token ∧
      bill.state p token s next = s := by
  rw [h.journal,TransferBill.state]
  split
  · exact ⟨rfl,rfl⟩
  next ready =>
    have bad : out.result ≠ .success 1 :=
      fun eq => no ((h.accepted rest).mpr ⟨by omega,by omega,eq⟩)
    cases h.effect with
    | commit => exact False.elim (bad rfl)
    | _ => exact ⟨patch_project (p.journal.touch token) token,rfl⟩

theorem paid (ok : Transfer.accepted (bill.afterCall p token r rest)) :
    let q := bill.afterCall p token r rest
    q.returnData = EVM.write 32 1 ∧
    q.env.gas = p.env.gas - (Transfer.fee p token + bill.cost) ∧
    q.journal = patch (p.journal.touch token) token bill.post ∧
    bill.state p token s next = next ∧
    Trace (transferEnv p token) (project p.journal token) out.trace q.journal.ledger.state.logs := by
  obtain ⟨depth,enough,ok⟩ := (h.accepted rest).mp ok
  have deep := Nat.not_lt_of_ge depth
  have low := Nat.not_lt_of_ge enough
  dsimp only
  rw [h.spent,h.journal,TransferBill.state,ite_eq_right (not_or_intro deep low),
    ite_eq_right (not_or_intro deep low),ite_eq_right deep]
  rw [TransferBill.afterCall,ite_eq_right deep,Transfer.returnData,TransferBill.answer,ite_eq_right low]
  cases h.effect with
  | commit logs _ _ price =>
    refine ⟨rfl,?_,rfl,rfl,logs⟩
    simp only [reduceCtorEq,↓reduceIte] at enough ⊢
    omega
  | _ => contradiction

omit h in
theorem leaf (rest : List Nat) :
    let a := bill.answer p token (grant p token)
    (bill.afterCall p token r rest).observations =
      if p.journal.depth+1 > 1024 then p.observations
      else p.observations ++ [⟨.call 0,child p token r,a.exit,a.gasLeft⟩] := by
  have leaf : (bill.answer p token (grant p token)).observed = [] := by
    rw [TransferBill.answer]; split <;> rfl
  dsimp only
  rw [TransferBill.afterCall]
  split
  · rfl
  · rw [Transfer.observed,leaf]

end TransferReport

end FormalEVM.Token.Fixed
