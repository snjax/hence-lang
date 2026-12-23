import Hence.IR.Auto.Batch.TokenBudget
import Hence.IR.Auto.Remote.Sequence.CallBudget

/-! Backwards funding rule for the two verified ERC-20 transfers. Logical
eligibility at the current token state is necessary: additional gas cannot
make an unauthorized transfer legal. The parent need not know warmth,
refunds, the alias pattern of the arguments or the allowance branch. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open Remote (calldata fund)
open Remote.Sequence (Accepted moveBack)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Conservative threshold at GAS for a transfer with space already
allocated by the parent. The verified child bound includes the EIP-2200
stipend guard. Unused gas is returned before paying the acknowledgement. -/
def moveBudget (mode : AbiCall.Ack) (tail : Nat) :=
  Remote.Reserve.call 2602 Token.MaxGas.reserve Token.MaxGas.reserve
    (mode.price (.returned (write 32 1))) tail

def IsTransferMethod (m : Token.Method) := m = .transfer ∨ m = .transferFrom

/-- A condition solely on the token DSL, not on the actual child run. -/
def Eligible (m : Token.Method) (owner : World.Address) (args : List Nat) (s : DSL.State) :=
  ∃ effects next, DSL.Examples.Token.admits (Token.method m).name
    {args, sender := owner.val, read := s} [] {result := .success 1,trace := effects} next

variable {j : State} {f : World.Frame} {s : DSL.State} {keys : Token.Scope}
    {m : Token.Method} {p : Process} {target : World.Address} {req : Request}
    {mode : AbiCall.Ack} {reserve pc d ret : Nat} {xs scratch : List Nat}

/-- Discharge the gas part of any certified token profile directly from
its complete transfer theorem and its all-budgets receipt. -/
theorem moveChildResult (config : Token.External.Configured keys s j f)
    (method : IsTransferMethod m) (decoded : Token.Decodes m (World.Pure.input f))
    (sender : f.sender.val ≠ 0) (mutable : f.readOnly = false)
    (eligible : Eligible m f.sender (Token.arguments m (World.Pure.input f)) s) :
    ∃ a, World.Execution.run j f = some a ∧ Token.External.Summary keys s j f a ∧
      ((Token.External.Success keys s j f m a ∧ f.gas - a.gasLeft ≤ Token.MaxGas.reserve) ∨
        (f.gas < Token.MaxGas.reserve ∧ a.exit = .exception ∧ a.gasLeft = 0)) := by
  have covers := config.covers m decoded
  have complete : Token.External.Complete (j.ledger.code f.codeAt) (World.Pure.input f)
      (context j f) (project j f.owner) := by
    rcases method with rfl | rfl
    · exact config.installed.transfer decoded _ sender mutable
    · apply config.installed.transferFrom decoded _ sender mutable
      have eq := config.rep _ covers.2.1
      simp only [Token.Cell.Matches,Token.Cell.key,Token.Cell.slot] at eq
      rw [eq]
      exact (config.valid.valid.2 _ _).1
  have bool : (Token.method m).output = .bool := by rcases method with rfl | rfl <;> rfl
  obtain ⟨a,ran,summary⟩ := config.exec
  obtain ⟨out,next,unique,receipt⟩ := config.installed.methodCorrect m decoded config.valid
    (e := context j f) f.sender.isLt config.rep covers bool
  obtain ⟨effects,t,spec⟩ := eligible
  have actual : Token.Admits m (World.Pure.input f) (context j f) s
      ⟨.success 1,effects⟩ t := by
    rw [Token.Admits,show (context j f).static = false from mutable]
    exact spec
  obtain ⟨rfl,rfl⟩ := (unique _ _).mp actual
  rw [bool] at receipt
  cases receipt with
  | @commit _ _ _ _ post cost need wire _ _ _ le billed =>
    cases wire
    have limit : need ≤ Token.MaxGas.reserve := by
      apply Nat.le_of_not_gt
      intro low
      unfold Token.External.Complete at complete
      rw [billed,ite_eq_left low] at complete
      exact complete rfl
    have obs := summary.physical
    unfold localRun at obs
    rw [billed] at obs
    split at obs
    next low =>
      cases Option.some.inj obs
      exact ⟨_,ran,summary,.inr ⟨Nat.lt_of_lt_of_le low limit,rfl,rfl⟩⟩
    next =>
      cases Option.some.inj obs
      refine ⟨_,ran,summary,.inl ⟨summary.success decoded bool rfl,?_⟩⟩
      change f.gas - (f.gas - cost) ≤ _
      omega

theorem moveChild (config : Token.External.Configured keys s j f)
    (method : IsTransferMethod m) (decoded : Token.Decodes m (World.Pure.input f))
    (sender : f.sender.val ≠ 0) (mutable : f.readOnly = false)
    (eligible : Eligible m f.sender (Token.arguments m (World.Pure.input f)) s)
    (paid : Token.MaxGas.reserve ≤ f.gas) :
    ∃ a, World.Execution.run j f = some a ∧ Token.External.Summary keys s j f a ∧
      Token.External.Success keys s j f m a ∧ f.gas - a.gasLeft ≤ Token.MaxGas.reserve := by
  obtain ⟨a,ran,summary,reply⟩ := moveChildResult config method decoded sender mutable eligible
  exact ⟨a,ran,summary,reply.resolve_right (fun h => (Nat.not_lt.mpr paid) h.1)⟩

/-- A successful nested call with a verified state transition. Its
post-state is part of `success.transition`, for funding subsequent calls. -/
structure Moved (p : Process) (target : World.Address) (req : Request)
    (mode : AbiCall.Ack) (ret : Nat) (xs : List Nat) (keys : Token.Scope)
    (s : DSL.State) (m : Token.Method) (reserve : Nat) (a : Outcome) : Prop
    extends Accepted p target req ret xs mode a where
  summary : Token.External.Summary keys s (AbiCall.entry p target)
    (AbiCall.child p target (calldata req)) a
  success : Token.External.Success keys s (AbiCall.entry p target)
    (AbiCall.child p target (calldata req)) m a
  remaining : reserve ≤ (moveBack p target req ret xs mode a).env.gas

/-- A backwards rule for all four generated boolean-reply guards. The
premises for touched cells agree with `Calls.Covered`. The encoded calldata
and the outcome of the actual call are derived, never assumed. -/
theorem moveRuns {success : Bool} {Q : Outcome → Prop}
    (site : Remote.Token.Site p req mode pc d ret xs scratch)
    (address : req.target = target.val) (method : IsTransferMethod m)
    (tag : req.method = TokenPeer.interface m)
    (depth : p.journal.depth+1 ≤ 1024) (native : World.Calls.precompile target = false)
    (code : Token.External.Profile (p.journal.ledger.code target))
    (reach : DSL.Examples.Token.Reachable s) (rep : Token.Represents keys (project p.journal target) s)
    (scope : ∀ i (e : Storage.Env), Token.arguments m i = req.args → e.caller = p.env.owner.val →
      Token.Covers keys i e m)
    (sender : p.env.owner.val ≠ 0) (mutable : p.env.readOnly = false)
    (eligible : Eligible m p.env.owner req.args s)
    (next : ∀ g a, Moved (fund p g) target req mode ret xs keys s m reserve a →
      Remote.Reserve.Runs (Remote.payment j (moveBack (fund p g) target req ret xs mode a))
        reserve Q success) :
    Remote.Reserve.Runs (Remote.payment j p) (moveBudget mode reserve) Q success := by
  rw [Remote.Sequence.moveBill.eq j site,show (⟨req.target,site.bound⟩ : World.Address) = target
    from Fin.ext address]
  intro g budget
  let q := fund p g
  let t := AbiCall.entry q target
  let f := AbiCall.child q target (calldata req)
  have child : Remote.Child p.journal.ledger.code p.env.owner req t f :=
    ⟨rfl,Nat.zero_lt_succ _,depth,by
      change (target == target || p.journal.warm target) = true
      simp,address,rfl,rfl,rfl,rfl,by rw [tag]; rcases method with rfl | rfl <;> nofun⟩
  have valid := site.typed
  simp only [Remote.Token.valid,Bool.and_eq_true] at valid
  have known : m ∈ TokenPeer.entries := by rcases method with rfl|rfl <;> decide
  obtain ⟨dec,args⟩ := TokenPeer.decode known tag child valid.1.1.2
  have config : Token.External.Configured keys s t f :=
    ⟨native,code,reach,rep,fun _ other => Token.unambiguous dec other ▸ scope _ _ args rfl⟩
  have funded := Remote.Reserve.sufficient (Remote.Reserve.cold q target)
    (threshold := Token.MaxGas.reserve) (spend := Token.MaxGas.reserve)
    (guardFee := mode.price (.returned (write 32 1))) (tail := reserve) budget
  obtain ⟨a,ran,summary,success,spent⟩ := moveChild config method dec sender mutable
    (by rw [args]; exact eligible) funded.1
  have remaining : mode.price a.exit + reserve ≤
      (AbiCall.finish q target (calldata req) (mode.rest req.target ret xs) a).env.gas := by
    rw [success.data,AbiCall.exactGas ran]
    change AbiCall.grant q target - a.gasLeft ≤ _ at spent
    simp only [AbiCall.grant, AbiCall.fee] at spent ⊢
    omega
  have accepted : Accepted q target req ret xs mode a :=
    ⟨by unfold AbiCall.fee; omega,depth,ran,by rw [success.data]; cases mode <;> rfl,by omega⟩
  have moved : Moved q target req mode ret xs keys s m reserve a :=
    ⟨accepted,summary,success,by
      change reserve ≤
        (AbiCall.finish q target (calldata req) (mode.rest req.target ret xs) a).env.gas -
          mode.price a.exit
      omega⟩
  rw [accepted.bill]
  exact next g a moved _ moved.remaining

end Hence.IR.Auto.Batch.Timed.Calls
