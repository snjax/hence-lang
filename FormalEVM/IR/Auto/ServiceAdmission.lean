import FormalEVM.IR.Auto.ServiceReplay
import FormalEVM.DSL.Service.Conjunction
import FormalEVM.DSL.Service.Payment
import FormalEVM.World.ReadPath.Blocks
import FormalEVM.IR.BucketGate

/-! Replay each service entry through the first conditional branch. A leading
    timestamp check can be fused into the ABI minimum-length test. Address
    cleaning, later business guards and any writes lie past this cut. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution ServiceRoute

structure Header where
  name : String
  pc : Nat
  width : Nat
  payable : Bool
  before : Option Nat
  body : Nat
  gas : Nat

/-- A deadline may be selected anywhere in the initial conjunction. Never
    move it across a state change, interaction, typed error or conditional. -/
def firstGuard (p : Program) (name : String) (idx : Nat) : Bool :=
  match p.method name with
  | none => false
  | some m =>
    let pre := match m.body with
      | .branch xs .. | .finish xs .. => xs
    decide (idx < m.inputs.length ∧
      (.rule ⟨[],.require (.lt (.scalar "$timestamp") (.arg idx)) none⟩ none) ∈
        pre.takeWhile Conjunction.plain)

def Header.matchesSource (h : Header) (p : Program) (ts : Targets) (e : Endpoint) :=
  decide (h.name = e.name ∧ h.pc = (arm ts e).pc ∧ h.width = 4 + 32*e.types.length ∧
    h.payable = p.payable e.name) && match h.before with
  | none => true
  | some i => firstGuard p h.name i

def headers (raw : List Nat) (deps : Imports) (ts : Targets) (hs : List Header) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide (hs.length = p.endpoints.length ∧ (hs.map Header.name).Nodup) &&
      p.endpoints.all fun e => hs.any fun h => h.matchesSource p ts e

def Header.accepts (h : Header) (d : Snapshot) : Bool :=
  decide (h.width ≤ d.input.data.length ∧ (h.payable = true ∨ d.input.value = 0)) &&
  match h.before with
  | none => true
  | some i => decide (d.time < read 32 (d.input.data.drop (4+32*i)))

def Header.Checked (h : Header) (code : Bytes) (reject : Nat) :=
  ∀ (d : Snapshot) (sig : Nat), 4 ≤ d.input.data.length →
    ReadPath code d ⟨h.pc,[sig],[]⟩ h.gas
      ⟨if h.accepts d then h.body else reject,[],[]⟩

def basic (c : Bytes) (reject : Nat) (h : Header) :=
  decide (h.payable = false ∧ h.before = none ∧ h.body = Bucket.body h.pc h.width ∧
    h.gas = Bucket.gateCost h.width) && Bucket.gate c h.pc h.width reject

theorem basic_sound {c : Bytes} {reject : Nat} {h : Header}
    (bad : Region.reject c reject = true) (ok : basic c reject h = true) :
    h.Checked c reject := by
  obtain ⟨facts,gate⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pay,t,body,gas⟩ := of_decide_eq_true facts
  intro d sig long
  rw [body,gas]
  simpa [Header.accepts,pay,t,Region.allowed,and_comm] using
    (ReadPath.pure (d := d) (Bucket.guarded (tag := sig) gate bad long))

structure Admission (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) : Prop where
  router : Certificate raw deps code q ts receiver
  matched : headers raw deps ts hs = true
  distinct : hs.all (fun h => decide (h.body ≠ GatedBucket.rejectPC q ∧ h.body < code.length)) = true
  paths : ∀ h ∈ hs, h.Checked code (GatedBucket.rejectPC q)

theorem Admission.enter {raw : List Nat} {deps : Imports} {code : Bytes}
    {q : Bucket.Plan} {ts : Targets} {receiver : Nat} {hs : List Header}
    (a : Admission raw deps code q ts receiver hs)
    {p : Program} (parsed : Translation raw deps p) {e : Endpoint} (member : e ∈ p.endpoints)
    (d : Snapshot) (hit : Region.sig d.input = tag e) :
    ∃ h ∈ hs, h.matchesSource p ts e = true ∧
      ReadPath code d ⟨5,[],[]⟩ (GatedBucket.cost q d.input + h.gas)
        ⟨if h.accepts d then h.body else GatedBucket.rejectPC q,[],[]⟩ := by
  have src := a.matched
  unfold headers at src
  split at src
  · contradiction
  rename_i r eq
  cases Translation.unique parsed (show Translation raw deps r from ⟨by rw [eq]; rfl⟩)
  replace src := (Bool.and_eq_true_iff.mp src).2
  obtain ⟨h,m,matchOK⟩ := List.any_eq_true.mp (List.all_eq_true.mp src e member)
  refine ⟨h,m,matchOK,?_⟩
  have pc := (of_decide_eq_true (Bool.and_eq_true_iff.mp matchOK).1).2.1
  obtain ⟨s,ok,_,_,_,perm,_⟩ := a.router.elaborated
  cases Translation.unique parsed ok
  have mem := perm.mem_iff.mp (List.mem_map_of_mem (f := arm ts) member)
  have chosen := (GatedBucket.selected (i := d.input) a.router.checked).mpr ⟨mem,hit⟩
  have post := a.paths h m d (tag e) (GatedBucket.longEnough a.router.checked chosen)
  rw [pc] at post
  exact (ReadPath.pure (a.router.endpoint parsed member d.input hit).2).trans post

end FormalEVM.IR.Auto.ServiceReplay
