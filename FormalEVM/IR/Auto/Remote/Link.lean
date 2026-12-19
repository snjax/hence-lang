import FormalEVM.IR.Auto.Remote.Trace

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {σ : Type} {j : State} {f : World.Frame} {c : EVM.Bytes}
  {d : Endpoint σ} {a : σ} {encode : σ → List Nat} {pre : σ → Storage.State → Prop}
  {pc extra : Nat} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
  {labels : List Nat} {tr : Trace} {held : Bool} {Q : Postcondition σ}
  {prog : DSL.Fixed.Flow (Result σ)} {h : Header}

def Agrees (encode : σ → List Nat) (h : Header) (s : Storage.State) : Postcondition σ :=
  fun res t raw => accepts (h.outputs.flatMap Field.layout) res.values = true ∧
    raw = payload res.values ∧ res.logs = [] ∧ t.logs = s.logs ∧
    t.current = overlay (encode res.state) s.current

def program (d : Endpoint σ) (a : σ) (j : State) (f : World.Frame) :=
  d.admit a (Surface.message j f) (Surface.params d.header (Pure.input f))

def Implements (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (tr : Trace) :=
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), pre a s →
    Models j f (!d.header.view) (Agrees encode d.header s) tr [] s [] (program d a j f)

def Receipt (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) :=
  ∀ gas, Handles j f held Q [] prog (run j {f with gas})

theorem Receipt.guarded {gas : Nat} {out : Outcome} (receipt : Receipt j f true Q prog)
    (strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (actual : run j {f with gas} = some out) :
    ∀ o ∈ out.observed, Gate.Blocked f.owner o := by
  have h := receipt gas
  rw [actual] at h
  exact h.guarded strict (by simp)

theorem fromPrefix (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false)
    (suffix : ∀ gas, Handles j f held Q [] prog (eval j (proc f ⟨pc,[],[]⟩ j gas))) :
    Receipt j f held Q prog := by
  intro gas
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change Handles _ _ _ _ _ _ (eval j (proc f {} j gas))
  by_cases low : gas < FixedEntry.fee p f h + extra
  · rw [(path gas).low low]
    exact .exhausted
  rw [(path gas).paid (Nat.le_of_not_gt low)]
  exact suffix _

theorem withoutLock (tail : At j f false Q pc [] [] (project j f.owner) prog)
    (gas : Nat) : Handles j f false Q [] prog (eval j (proc f ⟨pc,[],[]⟩ j gas)) := by
  refine tail (proc f ⟨pc,[],[]⟩ j gas) ?_ ?_
  · exact ⟨rfl,rfl,(congrArg (·.ledger) (patch_project j f.owner)).symm,rfl,rfl⟩
  · exact fun _ => rfl

theorem acquire (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (tail : f.readOnly = false → At j f true Q (pc+4) [] [] (project j f.owner) prog)
    (gas : Nat) : Handles j f true Q [] prog (eval j (proc f ⟨pc,[],[]⟩ j gas)) := by
  let p := proc f ⟨pc,[],[]⟩ j gas
  cases rw : f.readOnly
  · have path := Gate.Acquire.path_rw (p := p) lock (by simp [p,proc]) rw
    by_cases low : gas < 105
    · rw [path.low low]
      exact .exhausted
    rw [path.paid (Nat.le_of_not_gt low)]
    refine tail rw (Gate.acquire p) ?_ ?_
    · exact ⟨rfl,rfl,(congrArg (·.ledger)
        (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩
    · exact fun bad => by contradiction
  · rw [Gate.Acquire.static (p := p) lock (by simp [p,proc]) rw j]
    exact .exhausted

/-- A mutable method called statically stops at the prefix or the lock.
Otherwise the dispatch price composes with the first local region. -/
structure PricedReceipt (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Prop where
  strict : held = true → ∃ dest, Gate.Installed (j.ledger.code f.owner) dest
  receipt : Receipt j f held Q prog
  tariff : (held = true ∧ f.readOnly = true ∧ ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩) ∨
    ((held = false ∨ f.readOnly = false) ∧ Schedule j f held Q [] prog (fun gas => run j {f with gas}))

instance : CoeFun (PricedReceipt j f held Q prog) (fun _ => Receipt j f held Q prog) :=
  ⟨PricedReceipt.receipt⟩

theorem invoice (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false) :
    (fun gas => run j {f with gas}) =
      debit j [] (FixedEntry.fee p f h + extra) (FixedEntry.fee p f h + extra)
        (payment j (proc f ⟨pc,[],[]⟩ j 0)) := by
  funext gas
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte,debit]
  split
  · exact (path gas).low (by assumption) _
  · exact (path gas).paid (Nat.le_of_not_lt (by assumption)) _

theorem pricedView (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false)
    (tail : Priced j f false Q pc [] [] (project j f.owner) prog) :
    PricedReceipt j f false Q prog := by
  refine ⟨by simp,fromPrefix path native (withoutLock (forgetPrice tail)),.inr ⟨.inl rfl,?_⟩⟩
  rw [invoice path native]
  exact (tail (proc f ⟨pc,[],[]⟩ j 0)
    ⟨rfl,rfl,(congrArg (·.ledger) (patch_project j f.owner)).symm,rfl,rfl⟩
    (fun _ => rfl)).2.prepend (Nat.le_refl _)

theorem acquireBill (lock : Gate.Acquire (j.ledger.code f.codeAt) pc) (rw : f.readOnly = false) :
    let start := proc f ⟨pc,[],[]⟩ j
    payment j (start 0) = debit j [] 105 105 (payment j (Gate.acquire (start 0))) := by
  intro start
  funext gas
  have hp := Gate.Acquire.path_rw (p:=start gas) lock (by simp [start,proc]) rw
  simp only [debit]
  split
  · exact hp.low (by assumption) _
  · exact hp.paid (Nat.le_of_not_lt (by assumption)) _

theorem acquireStatic (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc) (ro : f.readOnly = true) (gas : Nat) :
    run j {f with gas} = some ⟨j,.exception,0,[]⟩ := by
  rw [congrFun (invoice path native) gas,debit]
  split
  · rfl
  · exact Gate.Acquire.static (p:=proc f ⟨pc,[],[]⟩ j (gas-(FixedEntry.fee p f h + extra))) lock
      (by simp [proc]) ro j

theorem pricedAction (strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (tail : f.readOnly = false → Priced j f true Q (pc+4) [] [] (project j f.owner) prog) :
    PricedReceipt j f true Q prog := by
  refine ⟨fun _ => strict,fromPrefix path native (acquire lock fun rw => forgetPrice (tail rw)),?_⟩
  let start := proc f ⟨pc,[],[]⟩ j
  by_cases rw : f.readOnly = false
  · refine .inr ⟨.inr rw,?_⟩
    have eq := acquireBill lock rw
    rw [invoice path native,eq]
    have hp := tail rw (Gate.acquire (start 0))
      ⟨rfl,rfl,(congrArg (·.ledger)
        (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩ (fun bad => by contradiction)
    exact (hp.2.prepend (Nat.le_refl _)).prepend (Nat.le_refl _)
  · have ro : f.readOnly = true := by simpa using rw
    refine .inl ⟨rfl,ro,?_⟩
    exact acquireStatic path native lock ro

def check (c : EVM.Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat)
    (view : Bool) (tr : Trace) :=
  p.methods.any fun m =>
    let atPC := Bucket.body m.pc size
    decide (m.tag = tag) && Bucket.gate c m.pc size (GatedBucket.rejectPC p) &&
    if view then tr.check c labels atPC else guards c atPC && tr.check c labels (atPC+4)

/-- For writes the code at the storage owner must include the entry gate.
    This is automatic for direct calls and explicit for delegated frames. -/
def Linked (c : EVM.Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) :=
  ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false →
    (d.header.view = false → ∃ dest, Gate.Installed (j.ledger.code f.owner) dest) →
    Region.sig (Pure.input f) = FixedEntry.tag d.header →
    pre a (project j f.owner) →
    (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (Pure.input f) then
        PricedReceipt j f (!d.header.view) (Agrees encode d.header (project j f.owner)) (program d a j f)
      else run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩)

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : check c p labels tag d.header.size d.header.view tr = true)
    (model : Implements pre encode d tr) : Linked c p pre encode d := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨eq,gate⟩,valid⟩ := code
  intro j f a img native gateAtOwner hit rep
  have installed := GatedBucket.installed ok.router
  constructor
  · intro busy
    exact (show Gate.Installed (j.ledger.code f.codeAt) _ from img.symm ▸ installed).run_locked native busy
  intro unlocked
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction unlocked
  split
  next allow =>
    have route := dispatch ok img free member gate (hit.trans (sig.trans eq.symm)) allow
    have proof := model j f a _ rep
    cases view : d.header.view <;> simp only [view,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at valid proof ⊢
    · have lock := acquireOf valid.1
      rw [← img] at lock
      exact pricedAction (gateAtOwner view) route native lock fun rw => Trace.pricedSound img scan ⟨free,fun _ => rw,fun _ => Gate.screenOf (gateAtOwner view)⟩ valid.2 proof
    · exact pricedView route native (Trace.pricedSound img scan ⟨free,by simp,by simp⟩ valid proof)
  next bad => exact ok.malformed img native free mem hit bad

end FormalEVM.IR.Auto.FrameProof.Remote
