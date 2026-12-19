import FormalEVM.IR.Auto.Remote.Sequence.Trace
import FormalEVM.IR.Auto.Remote.Link

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {σ : Type} {j : State} {f : World.Frame} {c : EVM.Bytes}
  {d : Endpoint σ} {a : σ} {encode : σ → List Nat} {pre : σ → Storage.State → Prop}
  {pc extra : Nat} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
  {labels : List Nat} {tr : Trace}  {Q : Postcondition σ}
  {prog : DSL.Fixed.Flow (Result σ)} {h : Header}

/-- An event must be a valid fixed-width ABI event and its arguments must
    fit their declared types. Identity and order come from the DSL result. -/
def wellFormed (l : DSL.Fixed.Log) :=
  l.event.valid && accepts (l.event.inputs.flatMap (·.1.layout)) l.values

def Agrees (encode : σ → List Nat) (h : Header) (s : Storage.State) : Postcondition σ :=
  fun res t raw => accepts (h.outputs.flatMap Field.layout) res.values = true ∧
    raw = payload res.values ∧ res.logs.all wellFormed = true ∧
    t.current = overlay (encode res.state) s.current

def Implements (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (tr : Trace) :=
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), s.logs = j.ledger.state.logs → pre a s →
    Models j f (Agrees encode d.header s) tr [] s [] (program d a j f)

def Receipt (j : State) (f : World.Frame)  (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) :=
  ∀ gas, Handles j f Q j [] prog (run j {f with gas})

theorem Receipt.guarded {gas : Nat} {out : Outcome} (receipt : Receipt j f Q prog)
    (strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (actual : run j {f with gas} = some out) :
    ∀ o ∈ out.observed, Gate.Blocked f.owner o := by
  have h := receipt gas
  rw [actual] at h
  exact h.guarded strict (by simp)

theorem fromPrefix (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false)
    (suffix : ∀ gas, Handles j f Q j [] prog (eval j (proc f ⟨pc,[],[]⟩ j gas))) :
    Receipt j f Q prog := by
  intro gas
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change Handles _ _ _ _ _ _ (eval j (proc f {} j gas))
  by_cases low : gas < FixedEntry.fee p f h + extra
  · rw [(path gas).low low]
    exact .exhausted
  rw [(path gas).paid (Nat.le_of_not_gt low)]
  exact suffix _

theorem acquire (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (tail : f.readOnly = false → At j j f Q (pc+4) [] [] (project j f.owner) prog)
    (gas : Nat) : Handles j f Q j [] prog (eval j (proc f ⟨pc,[],[]⟩ j gas)) := by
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

/-- The semantic receipt applies for every budget, including static
violations. For a writable frame its tariff follows each accepted reply. -/
structure PricedReceipt (j : State) (f : World.Frame) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Prop where
  strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest
  receipt : Receipt j f Q prog
  tariff : (f.readOnly = true ∧ ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩) ∨
    (f.readOnly = false ∧ Tariff j f Q j [] prog (fun gas => run j {f with gas}))

instance : CoeFun (PricedReceipt j f Q prog) (fun _ => Receipt j f Q prog) :=
  ⟨PricedReceipt.receipt⟩

theorem pricedAction (strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (path : Prefix p h pc j f extra)
    (native : Calls.precompile f.codeAt = false)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (tail : f.readOnly = false → Priced j j f Q (pc+4) [] [] (project j f.owner) prog) :
    PricedReceipt j f Q prog := by
  refine ⟨strict,fromPrefix path native (acquire lock fun rw => forgetPrice (tail rw)),?_⟩
  by_cases rw : f.readOnly = false
  · refine .inr ⟨rw,?_⟩
    rw [invoice path native,acquireBill lock rw]
    have hp := tail rw (Gate.acquire (proc f ⟨pc,[],[]⟩ j 0))
      ⟨rfl,rfl,(congrArg (·.ledger)
        (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩ (fun bad => by contradiction)
    exact (hp.2.prepend (Nat.le_refl _)).prepend (Nat.le_refl _)
  · exact .inl ⟨by simpa using rw,acquireStatic path native lock (by simpa using rw)⟩

def check (c : EVM.Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat)
    (tr : Trace) :=
  p.methods.any fun m =>
    let atPC := Bucket.body m.pc size
    decide (m.tag = tag) && Bucket.gate c m.pc size (GatedBucket.rejectPC p) &&
    guards c atPC && tr.check c labels (atPC+4)

/-- For writes the code at the storage owner must include the entry gate.
    This is automatic for direct calls and explicit for delegated frames. -/
def Linked (c : EVM.Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) :=
  d.header.view = false ∧ ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false →
    (∃ dest, Gate.Installed (j.ledger.code f.owner) dest) →
    Region.sig (Pure.input f) = FixedEntry.tag d.header →
    pre a (project j f.owner) →
    (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (Pure.input f) then
        PricedReceipt j f (Agrees encode d.header (project j f.owner)) (program d a j f)
      else run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩)

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (view : d.header.view = false) (code : check c p labels tag d.header.size tr = true)
    (model : Implements pre encode d tr) : Linked c p pre encode d := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨⟨eq,gate⟩,lock⟩,valid⟩ := code
  refine ⟨view,?_⟩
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
    have proof := model j f a _ rfl rep
    have acq := acquireOf lock
    rw [←img] at acq
    exact pricedAction gateAtOwner route native acq fun rw => Trace.pricedSound img scan ⟨free,fun _ => rw,fun _ => Gate.screenOf gateAtOwner⟩ valid proof
  next bad => exact ok.malformed img native free mem hit bad

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
