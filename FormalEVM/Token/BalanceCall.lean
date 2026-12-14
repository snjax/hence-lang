import FormalEVM.World.BalanceCall
import FormalEVM.World.ExecutionStorage
import FormalEVM.Token.Fixed
import FormalEVM.DSL.TokenSource.Model

/-! Instantiate the untrusted balanceOf call boundary with a certified token.
    The only memory correspondence needed is for the requesting account.
    Generic runtime certificates give an exact but existential gas threshold.
    The literal token also has a closed price for warm and cold balance slots. -/
namespace FormalEVM.Token.Fixed
open World World.Execution World.Execution.Balance
open DSL.TokenSource
set_option maxRecDepth 18000
set_option maxHeartbeats 160000
attribute [local irreducible] EVM.keccak EVM.methodID arg

variable {p : Process} {token : Address} {rest : List Nat}
  {params : Parameters} {s : DSL.State}
  {value cost need : Nat} {post : EVM.Storage.State}

def balance (p : Process) (s : DSL.State) := s (.field "balance" p.env.owner.val)

def ReadsBalance (spec : DSL.Contract) (p : Process) (s : DSL.State) : Prop :=
  ∀ out next, spec.admits "balanceOf"
    {args := [p.env.owner.val],sender := p.env.owner.val,static := true,read := s} [] out next ↔
    out = {result := .success (balance p s)} ∧ next = s

def reply (p : Process) (token : Address) (value cost need : Nat)
    (post : EVM.Storage.State) (gas : Nat) : Outcome :=
  if gas < need then ⟨Balance.entry p token,.exception,0,[]⟩
  else ⟨patch (Balance.entry p token) token post,.returned (EVM.write 32 value),gas-cost,[]⟩

structure BalanceRead (p : Process) (token : Address) (value cost need : Nat)
    (post : EVM.Storage.State) : Prop where
  fits : value < 2^256
  priced : cost ≤ need
  executes : ∀ gas, run (Balance.entry p token) {child p token with gas} =
    some (reply p token value cost need post gas)

theorem balanceDecoded (p : Process) (token : Address) :
    Decodes .balanceOf (Pure.input (child p token)) := by
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · rw [← (binding .balanceOf).2.1]
    change 36 ≤ (query p.env.owner).length
    rw [query_length]; exact Nat.le_refl _
  · rw [← (binding .balanceOf).1]
    exact selector _
  · have owner : arg (Pure.input (child p token)) 4 = p.env.owner.val := by
      unfold arg
      exact Balance.account _
    rw [arguments,owner]
    change (DSL.Ty.address.fits p.env.owner.val && true) = true
    simp [DSL.Ty.fits,p.env.owner.isLt]

private theorem realizes_read
    (native : Calls.precompile token = false) (fit : value < 2^256) (priced : cost ≤ need)
    (exec : ∀ gas, EVM.Storage.run (p.journal.ledger.code token) (Pure.input (child p token))
      (context (Balance.entry p token) (child p token)) gas (project p.journal token) =
        if gas < need then (.exception,project p.journal token)
        else (.done false (EVM.write 32 value) (gas-cost),post)) :
    BalanceRead p token value cost need post := by
  refine ⟨fit,priced,?_⟩
  intro gas
  refine (of_storage (f := {child p token with gas}) (j := Balance.entry p token)
      native (exec gas) ?_).1
  rw [reply]
  split
  · change observe (Balance.entry p token) token (.exception,project (Balance.entry p token) token) = _
    simp [observe,Pure.observed]
  · rfl

private theorem result_of_read {out : DSL.Outcome} {next : DSL.State}
    (step : (model params).admits "balanceOf"
      {args := [p.env.owner.val],sender := p.env.owner.val,static := true,read := s} [] out next) :
    out = DSL.Outcome.ofValue
      (if DSL.Ty.uint.fits (balance p s) then some (balance p s) else none) ∧ next = s := by
  have args : (method .balanceOf).toSignature.accepts [p.env.owner.val] = true := by
    change (DSL.Ty.address.fits p.env.owner.val && true) = true
    simp [DSL.Ty.fits,p.env.owner.isLt]
  exact (DSL.Contract.admits_pure_iff (m := method .balanceOf)
    step.1 rfl rfl args step.2.1 step.2.2.1).mp step

/-- Runtime certification and a single matching balance cell suffice.
    If the balance were out of range, the DSL would require an empty error,
    which no typed token receipt permits for this valid read. -/
theorem balanceOf
    (cert : Runtime (model params) (p.journal.ledger.code token))
    (native : Calls.precompile token = false)
    (valid : Reachable (model params) s)
    (matchCell : (Cell.balance p.env.owner.val).Matches (project p.journal token) s) :
    ReadsBalance (model params) p s ∧
      ∃ cost need post, BalanceRead p token (balance p s) cost need post := by
  let keys : Scope := fun k => k = .balance p.env.owner.val
  have rep : Represents keys (project p.journal token) s := by
    intro k h
    change k = _ at h
    rw [h]
    exact matchCell
  let i := Pure.input (child p token)
  let e := context (Balance.entry p token) (child p token)
  have ok := balanceDecoded p token
  have owner : arg i 4 = p.env.owner.val := by unfold arg; exact Balance.account _
  have scope : ∀ m, Decodes m i → Covers keys i e m := by
    intro m accepts
    rw [unambiguous accepts ok,Covers,owner]
  rcases cert keys i e _ s valid p.env.owner.isLt rep scope with
    ⟨bad,_⟩ | ⟨m,decoded,_,out,next,rule,receipt⟩
  · exact False.elim (bad _ ok)
  obtain rfl := unambiguous ok decoded
  unfold Admits at rule
  rw [arguments,owner] at rule
  have admitted := (rule out next).mpr ⟨rfl,rfl⟩
  obtain ⟨eq,postEq⟩ := result_of_read (p := p) admitted
  subst next
  subst out
  change ReceiptFor _ _ .uint _ _ _ _ _ _ at receipt
  split at receipt
  · next h =>
      rw [ite_eq_left h] at rule
      refine ⟨rule,?_⟩
      change ReceiptFor _ _ .uint _ _ _ _ ⟨.success (balance p s),[]⟩ _ at receipt
      cases receipt with
      | commit wire _ _ _ priced exec =>
        cases wire with
        | uint fits => exact ⟨_,_,_,realizes_read native fits priced exec⟩
  · change ReceiptFor _ _ .uint _ _ _ _ ⟨.failure .empty,[]⟩ _ at receipt
    cases receipt with
    | revert wire => cases wire

theorem BalanceRead.call (h : BalanceRead p token value cost need post) :
    run (Balance.entry p token) (child p token) =
      some (reply p token value cost need post (grant p token)) := h.executes _

theorem BalanceRead.execute (h : BalanceRead p token value cost need post)
    (site : Site p token rest) (j : State) :
    eval j p = if p.env.gas < Balance.fee p token then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then eval j (declined p token rest)
      else eval j (finish p token rest (reply p token value cost need post (grant p token))) := by
  rw [site.execute,h.call]
  rfl

theorem BalanceRead.short (h : BalanceRead p token value cost need post)
    (low : grant p token < need) :
    run (Balance.entry p token) (child p token) = some ⟨Balance.entry p token,.exception,0,[]⟩ := by
  rw [h.call,reply,ite_eq_left low]

theorem BalanceRead.paid (h : BalanceRead p token value cost need post)
    (enough : need ≤ grant p token) :
    run (Balance.entry p token) (child p token) = some
      ⟨patch (Balance.entry p token) token post,.returned (EVM.write 32 value),grant p token - cost,[]⟩ := by
  rw [h.call,reply,ite_eq_right (Nat.not_lt_of_ge enough)]

theorem BalanceRead.succeeds (h : BalanceRead p token value cost need post)
    (enough : need ≤ grant p token) (rest : List Nat) :
    let q := finish p token rest (reply p token value cost need post (grant p token))
    q.cpu.stack = 1::rest ∧ q.returnData = EVM.write 32 value ∧
    EVM.read 32 q.cpu.memory = value ∧
    q.env.gas = p.env.gas - (Balance.fee p token + cost) ∧
    q.journal.ledger = p.journal.ledger := by
  dsimp only
  rw [reply,ite_eq_right (Nat.not_lt_of_ge enough)]
  refine ⟨rfl,rfl,?_,?_,Balance.ledger (h.paid enough) rest⟩
  · rw [Balance.mload (bs := EVM.write 32 value) rfl (by rw [EVM.write_length]; exact Nat.le_refl _)]
    rw [EVM.read_write,Nat.mod_eq_of_lt h.fits]
  · rw [Balance.exactGas (h.paid enough)]
    dsimp only
    have := h.priced
    omega

/-- Minimum gas at GAS which both pays for the two opcodes and leaves
    at least the child's threshold after EIP-150 rounding. -/
def balanceBudget (p : Process) (token : Address) (need : Nat) :=
  Balance.fee p token + need + (need - 1) / 63

theorem balanceBudget_iff (p : Process) (token : Address) (need : Nat) :
    balanceBudget p token need ≤ p.env.gas ↔
    Balance.fee p token ≤ p.env.gas ∧ need ≤ grant p token := by
  have := Balance.fee_pos p token
  unfold balanceBudget grant Calls.forwarded
  omega

theorem BalanceRead.exhausted (h : BalanceRead p token value cost need post)
    (low : grant p token < need) (rest : List Nat) :
    let q := finish p token rest (reply p token value cost need post (grant p token))
    q.cpu.stack = 0::rest ∧ q.returnData = [] ∧
    q.env.gas = p.env.gas - (Balance.fee p token + grant p token) ∧
    q.journal = p.journal.touch token := by
  dsimp only
  rw [reply,ite_eq_left low]
  refine ⟨rfl,rfl,?_,Balance.rollback rfl⟩
  exact Balance.exactGas (h.short low) rest

def balancePrice (p : Process) (token : Address) : Nat :=
  173 + EVM.Storage.sloadCost (p.journal.warmSlot token (balanceSlot p.env.owner.val))

/-- Specialization to the canonical token, including the physical SLOAD
    and the warm set of the suspended caller. -/
theorem literalBalanceOf (installed : p.journal.ledger.code token = code)
    (native : Calls.precompile token = false)
    (valid : DSL.Examples.Token.Reachable s)
    (matchCell : (Cell.balance p.env.owner.val).Matches (project p.journal token) s) :
    ReadsBalance DSL.Examples.Token p s ∧
      BalanceRead p token (balance p s) (balancePrice p token) (balancePrice p token)
        ((project p.journal token).touch (balanceSlot p.env.owner.val)) := by
  have fit : balance p s < 2^256 :=
    Nat.lt_of_le_of_lt ((DSL.Examples.Token.invariant_iff.mp valid.valid.1).bound _) (by decide)
  have ok := balanceDecoded p token
  let i := Pure.input (child p token)
  have owner : arg i 4 = p.env.owner.val := by unfold arg; exact Balance.account _
  let e := context (Balance.entry p token) (child p token)
  have mem : (project p.journal token).current (balanceSlot (arg i 4)) =
      s (DSL.Examples.Token.bal (arg i 4)) := by rw [owner]; exact matchCell
  obtain ⟨spec,body⟩ := balanceOfCertified (i := i) ok e _ s valid p.env.owner.isLt mem
  rw [arguments,owner] at spec
  refine ⟨spec,realizes_read native fit (Nat.le_refl _) ?_⟩
  intro gas
  rw [installed]
  specialize body gas
  rw [owner] at body
  exact body

/-- Once GAS and the account access have been paid, an exact continuation
    exists, with success determined solely by depth and the forwarding cap.
    Rejected and failed children roll back the journal except for token access. -/
theorem BalanceRead.resolve (h : BalanceRead p token value cost need post)
    (site : Site p token rest) (paid : Balance.fee p token ≤ p.env.gas) :
    ∃ q : Process, (∀ j, eval j p = eval j q) ∧ q.cpu.pc = p.cpu.pc + 2 ∧
      q.journal.ledger = p.journal.ledger ∧
      if p.journal.depth + 1 ≤ 1024 ∧ balanceBudget p token need ≤ p.env.gas then
        q.cpu.stack = 1::rest ∧ q.returnData = EVM.write 32 value ∧
        EVM.read 32 q.cpu.memory = value ∧ q.env.gas = p.env.gas - (Balance.fee p token + cost)
      else
        q.cpu.stack = 0::rest ∧ q.returnData = [] ∧ q.journal = p.journal.touch token ∧
        q.env.gas = p.env.gas -
          (Balance.fee p token + if p.journal.depth + 1 > 1024 then 0 else grant p token) := by
  by_cases depth : p.journal.depth + 1 > 1024
  · refine ⟨_,site.refusal paid depth,rfl,rfl,?_⟩
    rw [ite_eq_right (by omega),ite_eq_left depth]
    exact ⟨rfl,rfl,declined_journal _ _ _,declined_gas _ _ _⟩
  refine ⟨_,site.received paid (Nat.le_of_not_lt depth) h.call,rfl,Balance.ledger h.call rest,?_⟩
  simp only [balanceBudget_iff]
  split
  · next ok =>
      have good := h.succeeds ok.2.2 rest
      exact ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1⟩
  · next bad =>
      have failed := h.exhausted (by omega) rest
      exact ⟨failed.1,failed.2.1,failed.2.2.2,failed.2.2.1⟩

/-- Minimum gas (left before GAS) and actual charge on a successful call
    of the literal token. Account and storage slot warmth are independent. -/
theorem literalBudgets (p : Process) (token : Address) :
    let warm := p.journal.warmSlot token (balanceSlot p.env.owner.val)
    (balanceBudget p token (balancePrice p token),Balance.fee p token + balancePrice p token) =
      if p.journal.warm token then
        if warm then (379,375) else (2411,2375)
      else
        if warm then (2879,2875) else (4911,4875) := by
  dsimp only [balanceBudget,balancePrice,Balance.fee]
  cases p.journal.warm token <;>
    cases p.journal.warmSlot token (balanceSlot p.env.owner.val) <;> decide

end FormalEVM.Token.Fixed
