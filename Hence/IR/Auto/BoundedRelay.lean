import Hence.IR.Auto.ProxyPrepare
import Hence.IR.Auto.ProxyJournal

/-! Certify an installed bounded forwarding path. The checker reads the
    actual relay instructions and destinations, leaving the administrative
    body (including migrations) to its own verifier. -/
namespace Hence.IR.Auto.BoundedRelay
open World World.Execution Proof.Account.Proxy ProxyWidths Region
attribute [local irreducible] run eval drive
set_option maxHeartbeats 85000
set_option maxRecDepth 2000

def delegatePC (t : Table) (base : Nat) := Prepare.delegatePC base (some t)
def rejectPC (t : Table) (base : Nat) := delegatePC t base + 8
def failurePC (d : Config) (t : Table) (base : Nat) :=
  if d.wide then rejectPC t base + 40 else rejectPC t base

def body (d : Config) (t : Table) (c : Bytes) (base : Nat) :=
  Prepare.check d (some t) c base &&
  Return.check d c (delegatePC t base + 1,failurePC d t base)

def gate (c : Bytes) (fail : Nat) :=
  sees c 0 [.op 0x5f,.op 0x5c,.lit 1 fail,.op 0x57] && reject c fail

def check (d : Config) (t : Table) (gated : Bool) (c : Bytes) :=
  if gated then gate c (rejectPC t 5) && body d t c 5 else body d t c 0

/-- At equal copy lengths DUP1 replaces two CALLDATASIZEs. -/
def extra (t : Table) := Block.fee t - 1

/-- Equivalent input to the existing route model, after paying the gate.
    Only delegated code sees forwarded bytes. The parent retains f.data. -/
def model (t : Table) (f : Frame) : Frame :=
  {f with data := t.forward f.data, gas := f.gas - extra t}

def relay (d : Config) (t : Table) (j : State) (f : Frame) : Option Outcome :=
  let g := model t f
  if EVM.read 4 g.data = selector then none
  else (ProxyJournal.route d j g).map (fun r => r.result d j g)

/-- Unsupported child execution, oversized return buffers and an open
    administrative branch yield no prediction. A locked gate runs first. -/
def play (d : Config) (t : Table) (gated : Bool) (j : State) (f : Frame) : Option Outcome :=
  if gated then
    if j.ledger.state.transient f.owner 0 ≠ 0 then some (Gate.refusal j f.gas)
    else if f.gas < 115 then some ⟨j,.exception,0,[]⟩
    else relay d t j {f with gas := f.gas-115}
  else relay d t j f

variable {d : Config} {t : Table} {c : Bytes} {base fail : Nat} {gated : Bool}
  {j : State} {f : Frame} {o : Outcome} {a b : DSL.Contract}

theorem installed (ok : gate c fail = true) : Gate.Installed c fail := by
  simp only [gate,reject,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨z,l,⟨p,n⟩,jump,_⟩,⟨label,off,size,rev,_⟩,dest⟩ := ok
  exact ⟨⟨z,l,p,n,jump,dest⟩,⟨label,off,size,rev⟩⟩

theorem cost (j : State) (f : Frame) (t : Table) :
    Prepare.price j f (some t) = prepareFee j (model t f) + extra t := by
  simp only [Prepare.price,Prepare.charge,prepareFee,model,extra,Block.fee]
  omega

attribute [local irreducible] ProxyJournal.route ProxyJournal.Route.result EVM.read Table.forward

theorem forwards (code : body d t c base = true) (loaded : j.ledger.code f.codeAt = c)
    (valid : t.check a b = true) (h : relay d t j f = some o) :
    eval j (Prepare.entry j f base) = some o := by
  unfold relay at h
  dsimp only at h
  split at h
  · contradiction
  next ordinary =>
    obtain ⟨r,chosen,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp code
    have raw : EVM.read 4 f.data ≠ selector := by
      rw [←Table.selector valid f.data]
      exact ordinary
    have setup := Prepare.certify head loaded raw
    rw [cost] at setup
    refine ProxyJournal.forward (d := d) (f := model t f) (pc := delegatePC t base)
      (raw := f.data) (extra := extra t) loaded ordinary
      ?_ rfl rfl ?_ tail chosen
    · have left : f.gas - (prepareFee j (model t f) + extra t) =
          (model t f).gas - prepareFee j (model t f) := by
        rw [Nat.add_comm,←Nat.sub_sub]
        rfl
      simp only [Prepare.result,left] at setup
      exact setup
    · rw [opcode,show image (Delegate.site d j (model t f) (delegatePC t base) f.data) = c from loaded]
      exact Prepare.delegate head

theorem runs (code : check d t gated c = true) (loaded : j.ledger.code f.codeAt = c)
    (native : Calls.precompile f.codeAt = false) (valid : t.check a b = true)
    (h : play d t gated j f = some o) : run j f = some o := by
  cases gated
  · simp only [play,check,Bool.false_eq_true,↓reduceIte] at code h
    exact run_of_path native (.refl _) (forwards code loaded valid h)
  simp only [play,check,↓reduceIte,Bool.and_eq_true] at code h
  have gateOK : Gate.Installed (j.ledger.code f.codeAt) (rejectPC t 5) := by
    rw [loaded]
    exact installed code.1
  split at h
  next busy => exact (gateOK.run_locked native busy).trans h
  next free =>
    rw [gateOK.run_open native (by omega)]
    split at h
    next low => rw [ite_eq_left low]; exact h
    next enough =>
      rw [ite_eq_right enough]
      exact forwards (f := {f with gas := f.gas-115}) code.2 loaded valid h

/-- A complete known method can carry any suffix at the same entry gas.
    The entire Outcome, including child frames, observations, rollback,
    transient state and gas left, is the same whenever play succeeds. -/
theorem suffix {m : DSL.Method}
    (code : check d t gated c = true) (loaded : j.ledger.code f.codeAt = c)
    (native : Calls.precompile f.codeAt = false) (valid : t.check a b = true)
    (mem : m ∈ a.methods ∨ m ∈ b.methods)
    (hit : EVM.read 4 f.data = EVM.methodID m.toSignature.canonical)
    (full : StaticABI.size m ≤ f.data.length)
    (h : play d t gated j f = some o) (ys : Bytes) :
    run j f = some o ∧ run j {f with data := f.data ++ ys} = some o := by
  refine ⟨runs code loaded native valid h, runs (f := {f with data := f.data ++ ys})
    code loaded native valid ?_⟩
  simp only [play,relay,model,Table.complete valid mem hit full ys] at h ⊢
  exact h

end Hence.IR.Auto.BoundedRelay
