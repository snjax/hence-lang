import FormalEVM.IR.Auto.Remote.Sequence.CallBudget
import FormalEVM.IR.Auto.Remote.Sequence.Move
import FormalEVM.IR.Auto.Remote.Sequence.Read
import FormalEVM.IR.Auto.Remote.Sequence.Reason

/-! One induction and one billing rule for alternating static and mutable
requests. The anchor follows the actual child journal. The state used by
debit and every failure path is instead the frame's fixed entry snapshot. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {σ : Type} {init j : State} {f : World.Frame} {Q : Postcondition σ}
  {p : Process} {pc d ret : Nat} {xs ws scratch : List Nat} {t : Storage.State} {req : Request}
  {resume : Reply → DSL.Fixed.Flow (Result σ)} {prog : DSL.Fixed.Flow (Result σ)}
  {obs : List Observation} {pay : Payment} {cost need : Nat} {mode : AbiCall.Ack}

/-- A concrete GAS instruction, with its continuation and the encoding
that is checked against the actual stack, memory and code. -/
structure Call where
  kind : Kind
  p : Process
  target : Address
  req : Request
  ret : StaticRead.Resume
  xs : List Nat

def Call.verified (c : Call) (j : State) (f : World.Frame) : Prop :=
  match c.kind with
  | .read => Checkpoint j f true c.p c.target c.req c.ret c.xs
  | .move mode =>
    c.req.target = c.target.val ∧ Gate.locked c.p.journal c.p.env.owner ∧
    ∃ pc d scratch t,
      Point j f true pc (Token.stack c.req mode c.ret.pc c.xs) (Token.words c.req scratch) t c.p ∧
      Token.Site c.p c.req mode pc d c.ret.pc c.xs scratch

def Call.bill (c : Call) (init : State) : Payment :=
  match c.kind with
  | .read => readBill init c.p c.target c.req c.ret c.xs
  | .move mode => moveBill init c.p c.target c.req c.ret.pc c.xs mode

def Call.accepted (c : Call) (gas : Nat) (a : Outcome) : Prop :=
  match c.kind with
  | .read => Continued (fund c.p gas) c.target c.req c.ret c.xs a
  | .move mode => Accepted (fund c.p gas) c.target c.req c.ret.pc c.xs mode a

def Call.back (c : Call) (gas : Nat) (a : Outcome) : Process :=
  match c.kind with
  | .read => resumed (fund c.p gas) c.target c.req c.ret c.xs a
  | .move mode => moveBack (fund c.p gas) c.target c.req c.ret.pc c.xs mode a

/-- Every price and SSTORE threshold is established as an equation at
*all* budgets. A continuation is required only when the child ran and
its result was accepted with enough gas left to enter the next region. -/
inductive Tariff (init : State) (f : World.Frame) (Q : Postcondition σ) :
    State → List Observation → DSL.Fixed.Flow (Result σ) → Payment → Prop where
  | returned {raw : EVM.Bytes} {j post : State} {obs : List Observation} {cost need : Nat}
      {r : Result σ} {t : Storage.State} (price : cost ≤ need) (ok : Q r t raw) :
      Tariff init f Q j obs (.done r)
        (debit init obs cost need (fun gas => some ⟨post,.returned raw,gas,obs⟩))
  | denied {j : State} {obs : List Observation} {cost need : Nat} (price : cost ≤ need) :
      Tariff init f Q j obs .fail
        (debit init obs cost need (fun gas => some ⟨init,.reverted [],gas,obs⟩))
  | explained {j : State} {obs : List Observation} {cost need : Nat} {msg : Reason}
      (price : cost ≤ need) :
      Tariff init f Q j obs (.reason msg)
        (debit init obs cost need (fun gas => some ⟨init,.reverted (reasonData msg),gas,obs⟩))
  | call {j : State} {cost need : Nat} {c : Call} {resume : Reply → DSL.Fixed.Flow (Result σ)}
      (price : cost ≤ need) (site : c.verified j f)
      (denied : resume .reverted = .fail) (bad : resume .malformed = .fail)
      (tail : ∀ gas a, c.accepted gas a →
        let q := c.back gas a
        Tariff init f Q (c.kind.after j f a) q.observations
          (resume (c.kind.reply a.exit)) (payment init q)) :
      Tariff init f Q j c.p.observations (.call c.req resume)
        (debit init c.p.observations cost need (c.bill init))

theorem Tariff.prepend (ok : cost ≤ need) (h : Tariff init f Q j obs prog pay) :
    Tariff init f Q j obs prog (debit init obs cost need pay) := by
  cases h with
  | returned _ value => rw [debit.join ok]; exact .returned (by omega) value
  | denied => rw [debit.join ok]; exact .denied (by omega)
  | explained => rw [debit.join ok]; exact .explained (by omega)
  | call _ site denied bad tail =>
    rw [debit.join ok]
    exact .call (by omega) site denied bad tail

def priced (init j : State) (f : World.Frame) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Relay where
  entry := init
  holds p := Handles init f Q j p.observations prog (eval init p) ∧
    Tariff init f Q j p.observations prog (payment init p)
  prepend := by
    intro p q cost need ok gas obs eq h
    refine ⟨(transport init j f Q prog).relay.prepend ok gas obs eq h.1,?_⟩
    rw [eq,←obs]
    exact h.2.prepend ok

abbrev Priced (init j : State) (f : World.Frame) (Q : Postcondition σ)
    (pc : Nat) (xs ws : List Nat) (t : Storage.State) (prog : DSL.Fixed.Flow (Result σ)) :=
  Through j f true (priced init j f Q prog) pc xs ws t

theorem forgetPrice (h : Priced init j f Q pc xs ws t prog) : At init j f Q pc xs ws t prog :=
  fun p pt stage => (h p pt stage).1

theorem pricedInvoke {ret : StaticRead.Resume} (ready : Ready j f true) (journal : t.logs = j.ledger.state.logs)
    (abi : readOK req)
    (ok : checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (reverted : resume .reverted = .fail) (malformed : resume .malformed = .fail)
    (cont : ∀ n, n < 2^256 → ∀ warm,
      Priced init j f Q ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} (resume (.returned [n]))) :
    Priced init j f Q pc (argsFor req ret xs) (encoded req ++ scratch) t (.call req resume) := by
  intro p h staged
  refine ⟨invoke ready journal abi ok small room reverted malformed
    (fun n hn w => forgetPrice (cont n hn w)) p h staged,?_⟩
  obtain ⟨instructions,guard⟩ := Bool.and_eq_true_iff.mp ok
  let target : Address := ⟨req.target,abi.2.2.2⟩
  let c : Call := ⟨.read,p,target,req,ret,xs⟩
  have point : Checkpoint j f true p target req ret xs := by
    refine ⟨abi,rfl,h.env,h.depth,?_,h.callSite instructions abi.2.2.2 room,?_,d,?_⟩
    · rw [ite_eq_left rfl,←h.owner]; exact (h.protected ready rfl).1
    · rw [h.cpu]; simp only [payload_size]; exact small
    · rw [h.code,h.cpu]; exact guard
  rw [point.bill init,← debit.zero (pay:=readBill init p target req ret xs)
    (entry:=init) (obs:=p.observations)]
  refine Tariff.call (c:=c) (Nat.le_refl _) point reverted malformed ?_
  intro gas a good
  change Continued (fund p gas) target req ret xs a at good
  obtain ⟨_,pt,stage⟩ := (h.fund gas).resumed staged good.ran good.size
  have answer : c.kind.reply a.exit = .returned [EVM.read 32 (Calls.data a.exit)] := by
    simp only [c,Kind.reply,decode,good.ok,good.size,ite_true]
  rw [answer]
  exact (cont _ (EVM.read_lt 32 _) _ _ pt stage).2

theorem pricedMove (ready : Ready j f true) (journal : t.logs = j.ledger.state.logs)
    (abi : Token.valid req = true)
    (ok : Token.check mode (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (room : (mode.rest req.target ret xs).length ≤ 1017)
    (policy : resume = Token.resume mode.compat (resume (.returned [1])))
    (cont : ∀ k, Ready k f true → k.ledger.code f.codeAt = j.ledger.code f.codeAt →
      context k f = context j f → ∀ v u, u.current = t.current → u.logs = k.ledger.state.logs →
      Priced init k f Q ret xs (v::(req.args++scratch)) u (resume (.returned [1]))) :
    Priced init j f Q pc (Token.stack req mode ret xs) (Token.words req scratch) t (.call req resume) := by
  intro p h staged
  refine ⟨move ready journal abi ok room policy
    (fun k r i ctx v u s l => forgetPrice (cont k r i ctx v u s l)) p h staged,?_⟩
  have site : Token.Site p req mode pc d ret xs scratch := ⟨by rw [h.code];exact ok,abi,h.cpu,room⟩
  let target : Address := ⟨req.target,site.bound⟩
  let c : Call := ⟨.move mode,p,target,req,.jump ret,xs⟩
  obtain ⟨locked,cut,gate⟩ := h.protected ready rfl
  have point : c.verified j f := by
    exact ⟨rfl,locked,pc,d,scratch,t,h,site⟩
  rw [moveBill.eq init site,← debit.zero (pay:=moveBill init p target req ret xs mode)
    (entry:=init) (obs:=p.observations)]
  refine Tariff.call (c:=c) (Nat.le_refl _) point (by rw [policy];rfl) (by rw [policy];rfl) ?_
  intro gas a good
  change Accepted (fund p gas) target req ret xs mode a at good
  have hp : Token.Site (fund p gas) req mode pc d ret xs scratch :=
    ⟨site.code,site.typed,site.cpu,site.room⟩
  have ans := hp.answer gate locked rfl ⟨good.paid,good.depth⟩ good.ran good.allowed good.budget
  obtain ⟨ready',img,ctx,slots,pt⟩ := rebase (h.fund gas) ready ans
  have answer : resume (c.kind.reply a.exit) = resume (.returned [1]) := by
    change resume (Token.decode a.exit) = _
    conv => lhs; rw [policy,Token.resume_eq,ite_eq_left good.allowed]
  rw [answer]
  exact (cont _ ready' img ctx _ _ slots
    (by simp [Kind.after,writeTransient,project,ans.pending]) _ pt (fun bad => by contradiction)).2

theorem pricedExplain {off len : Nat} {msg : Reason}
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xfd)
    (fits : off + len ≤ 32*ws.length)
    (data : EVM.slice (payload ws) off len = reasonData msg) :
    Priced init j f Q pc (off::len::xs) ws t (.reason msg) := by
  intro p h stage
  refine ⟨explain op fits data p h stage,?_⟩
  have eq : payment init p = debit init p.observations 0 0
      (fun gas => some ⟨init,.reverted (reasonData msg),gas,p.observations⟩) := by
    rw [debit.zero]
    funext gas
    exact halt (halt_pure (explainStep (h.fund gas) op fits data) (Nat.zero_le _)) init
  rw [eq]
  exact .explained (Nat.le_refl _)

theorem pricedDone {raw : EVM.Bytes} {res : Result σ} (ready : Ready j f true)
    (release : Gate.Release (j.ledger.code f.codeAt) pc)
    (op : Ending (j.ledger.code f.codeAt) pc xs ws raw)
    (width : xs.length ≤ 1022)
    (logs : t.logs = j.ledger.state.logs ++ res.logs.map (Eventful.encodeLog f.owner.val))
    (ok : Q res t raw) : Priced init j f Q pc xs ws t (.done res) := by
  intro p h stage
  refine ⟨Through.done (transport:=transport init j f Q (.done res)) ready release op width
    (fun _ _ _ hd eq => Handles.returned hd eq logs ok) p h stage,?_⟩
  rw [h.billDone init ready release op width]
  exact .returned (Nat.le_refl _) ok

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
