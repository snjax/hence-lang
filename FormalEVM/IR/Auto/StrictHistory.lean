import FormalEVM.IR.Auto.Classification
import FormalEVM.IR.Auto.History
import FormalEVM.IR.Auto.Remote.Sequence.Fault

/-! In addition to rollback and successful transitions, retain why failed
calls were possible. No unsupported execution counts as a failure or a step. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop} {addr : World.Address}
    {a b : σ} {j final : State} {f : World.Frame} {o : Outcome} {raw : Bytes}
    {d : Endpoint σ} {r : DSL.Fixed.Result σ}

/-- Underfunding has a testable witness. The same call does finish if funded. -/
def Insufficient (j : State) (f : World.Frame) :=
  ∃ t exit cost need, exit ≠ .exception ∧ Charge j f t exit cost need ∧ f.gas < need

/-- Coarse classification retained for users that require only local gas bounds. -/
def ExceptionCause (ds : List (Endpoint σ)) (gs : List (Group σ)) (j : State) (f : World.Frame) :=
  Insufficient j f ∨ (¬ Gate.locked j f.owner ∧ ∃ d ∈ ds, Hit f d ∧ Allows f d ∧
    ∃ g ∈ gs, d ∈ pick ds g.indices ∧
      (g.mode.calls = true ∨ (g.mode.localWrite = true ∧ f.readOnly = true)))

/-- Child code may branch on gas. In either convention the witness follows
    the actual child budgets and identifies a checked shortfall along that
    path, unless a static frame forbids acquiring the write lock. -/
def Mode.callFault (j : State) (f : World.Frame) (d : Endpoint σ) : Mode σ → Prop
  | .sequence _ => f.readOnly = true ∨
      Remote.Sequence.Short j f j (fun gas => run j {f with gas}) f.gas
  | .remote _ => ((!d.header.view) = true ∧ f.readOnly = true) ∨
      Remote.Short j f (!d.header.view) (fun gas => run j {f with gas}) f.gas
  | _ => False

def ExactCause (ds : List (Endpoint σ)) (gs : List (Group σ)) (j : State) (f : World.Frame) :=
  Insufficient j f ∨ (¬ Gate.locked j f.owner ∧ ∃ d ∈ ds, Hit f d ∧ Allows f d ∧
    ∃ g ∈ gs, d ∈ pick ds g.indices ∧
      (g.mode.callFault j f d ∨ (g.mode.localWrite = true ∧ f.readOnly = true)))

theorem ExactCause.forget (cause : ExactCause ds gs j f) : ExceptionCause ds gs j f := by
  rcases cause with low | ⟨free,d,mem,hit,allow,g,group,member,cause⟩
  · exact .inl low
  refine .inr ⟨free,d,mem,hit,allow,g,group,member,cause.imp_left ?_⟩
  cases g.mode <;> simp [Mode.callFault,Mode.calls]

theorem Charge.exhausted {t : State} {exit : World.Exit} {cost need : Nat}
    (bill : Charge j f t exit cost need) (normal : exit ≠ .exception)
    (actual : run j f = some o) (ex : o.exit = .exception) :
    o.gasLeft = 0 ∧ Insufficient j f := by
  rcases bill.current actual with ⟨low,rfl⟩ | ⟨_,rfl⟩
  · exact ⟨rfl,t,exit,cost,need,normal,bill,low⟩
  · contradiction

theorem Classification.exactException (h : Classification p ds gs encode j a f guarded)
    (actual : run j f = some o) (ex : o.exit = .exception) :
    o.gasLeft = 0 ∧ ExactCause ds gs j f := by
  have under : o.gasLeft = 0 ∧ Insufficient j f →
      o.gasLeft = 0 ∧ ExactCause ds gs j f := fun ⟨left,right⟩ => ⟨left,.inl right⟩
  cases h with
  | busy _ bill | unknown _ _ bill | malformed _ _ _ _ bill =>
    exact under (bill.exhausted (by simp) actual ex)
  | @selected free d mem hit allow g group member checked =>
    cases calls : g.mode.calls with
    | true =>
      have fault : g.mode.callFault j f d := by
        generalize g.mode = mode at calls checked ⊢
        cases mode with
        | remote _ => exact Remote.PricedReceipt.exception checked actual ex
        | sequence _ => exact Remote.Sequence.PricedReceipt.exception checked actual ex
        | _ => contradiction
      refine ⟨?_,.inr ⟨free,d,mem,hit,allow,g,group,member,.inl fault⟩⟩
      cases checked.settlement actual with
      | completed ok => rw [ex] at ok; contradiction
      | rejected _ _ _ eq => rw [ex] at eq; contradiction
      | exceptional _ spent => exact spent
    | false =>
      have priced := checked.metered calls
      generalize Remote.program d a j f = prog at priced
      cases priced with
      | staticViolation writes ro fail =>
        cases Option.some.inj (actual.symm.trans fail)
        exact ⟨rfl,.inr ⟨free,d,mem,hit,allow,g,group,member,.inr ⟨writes,ro⟩⟩⟩
      | rejected bill | explained _ bill | returned _ _ bill =>
        obtain ⟨_,_,charge⟩ := bill
        exact under (charge.exhausted (by simp) actual ex)

theorem Classification.exception (h : Classification p ds gs encode j a f guarded)
    (actual : run j f = some o) (ex : o.exit = .exception) :
    o.gasLeft = 0 ∧ ExceptionCause ds gs j f :=
  (h.exactException actual ex).imp_right ExactCause.forget

structure StrictStep (p : Bucket.Plan) (ds : List (Endpoint σ)) (gs : List (Group σ))
    (encode : σ → List Nat) (j : State) (a : σ) (f : World.Frame) (o : Outcome) (b : σ) : Prop where
  actual : run j f = some o
  step : Step ds encode j a f o b
  classified : Classification p ds gs encode j a f

theorem StrictStep.rejection (h : StrictStep p ds gs encode j a f o b)
    (revert : o.exit = .reverted raw) : Rejection ds j a f raw :=
  h.classified.rejection h.actual revert

theorem StrictStep.exception (h : StrictStep p ds gs encode j a f o b)
    (ex : o.exit = .exception) : o.gasLeft = 0 ∧ ExceptionCause ds gs j f :=
  h.classified.exception h.actual ex

theorem StrictStep.exactException (h : StrictStep p ds gs encode j a f o b)
    (ex : o.exit = .exception) : o.gasLeft = 0 ∧ ExactCause ds gs j f :=
  h.classified.exactException h.actual ex

theorem StrictStep.noRevert (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs) (free : ¬Gate.locked j f.owner)
    (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d)
    (safe : ∀ tr reason, (Remote.program d a j f).replay tr ≠ some (.revert reason)) :
    o.exit ≠ .reverted raw := by
  intro rev
  obtain ⟨tr,reason,path,_⟩ := (h.rejection rev).selected ok free mem hit allow
  exact safe tr reason path

theorem StrictStep.accepted (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs) (free : ¬Gate.locked j f.owner)
    (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d)
    (done : Remote.program d a j f = .done r) : o.exit ≠ .reverted raw := by
  apply h.noRevert ok free mem hit allow
  intro tr reason
  rw [done]
  cases tr <;> simp [DSL.Fixed.Flow.replay]

theorem Complete.strictStep (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (fits : Fits encode a (project j f.owner))
    (actual : run j f = some o) : ∃ b, StrictStep p ds gs encode j a f o b := by
  have native : World.Calls.precompile f.codeAt = false := by
    cases h : World.Calls.precompile f.codeAt
    · rfl
    · simp [World.Execution.run,h] at actual
  obtain ⟨b,step⟩ := ok.step supply image direct initial fits actual
  exact ⟨b,actual,step,ok.classify supply image native direct initial⟩

theorem Complete.strictNext (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (closed : Closed ready encode ds)
    (initial : Online addr c ready j a) (direct : Direct addr f)
    (actual : run j f = some o) :
    ∃ b, StrictStep p ds gs encode j a f o b ∧ Online addr c ready o.pending b := by
  obtain ⟨image,own⟩ := direct
  rw [← own] at image initial ⊢
  obtain ⟨img,pre⟩ := initial
  have post := (watchRun (protect := fun _ _ _ => True)
    (fun _ _ => trivial) rfl actual).2.2
  obtain ⟨b,step⟩ := ok.strictStep supply (by rw [image,img]) image pre (closed.fits pre) actual
  refine ⟨b,step,(congrFun post _).trans img,?_⟩
  cases step.step with
  | abort _ rollback => exact rollback.symm ▸ pre
  | commit mem _ _ _ _ _ path _ change _ =>
    exact (closed.post mem pre).success path change

theorem Complete.strictHistory (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (closed : Closed ready encode ds)
    {calls : List Invocation} {receipts : List Outcome}
    (initial : Online addr c ready j a)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (actual : series calls j = some (receipts,final)) :
    ∃ b, Explains (Online addr c ready) (StrictStep p ds gs encode) calls j a receipts final b ∧
      Online addr c ready final b :=
  explainSupported (fun h _ => ⟨h.1,closed.openTxn h.2 rfl⟩)
    (ok.strictNext supply closed) initial direct actual

end FormalEVM.IR.Auto.Coverage
