import FormalEVM.Flash.ClientPay
import FormalEVM.Flash.ClientProbe

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {k : Token.Scope} {s : DSL.State} {z n b : Nat} {p : Process}
  {f : Frame} {j : State} {c : Route}

abbrev Authorized (f : Frame) :=
  EVM.methodID Examples.Flash.onFlash.method.canonical = EVM.read 4 f.data ∧
  68 ≤ f.data.length ∧ f.value = 0 ∧ f.sender.val = 256

theorem gate (j : State) (f : Frame) :
    EVM.Storage.Plain code (Pure.input f) (context j f) ⟨0,[],[]⟩ (project j f.owner) 57
      ⟨if Authorized f then 27 else 118,[],[]⟩ (project j f.owner) := by
  have op := Block.auth (Pure.input f) (context j f) (project j f.owner)
  simp only [show EVM.read 4 (code.drop 18) =
    EVM.methodID Examples.Flash.onFlash.method.canonical by decide +kernel,
    List.drop_zero,EVM.selector,Nat.or_eq_zero_iff,Proof.xor_zero,
    Proof.flag_zero,Nat.not_lt] at op
  exact op

def authenticated (j : State) (f : Frame) : Process :=
  next (start j f) 57 ⟨27,[],[]⟩ j

theorem auth (h : image (start j f) = code) (sender : Authorized f) :
    Straight (start j f) 57 (authenticated j f) := by
  apply Straight.unchanged
  rw [h]
  have op := gate j f
  rw [ite_eq_left sender] at op
  exact op

theorem blocked (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (no : ¬ Authorized f) : Refused j f := by
  let p := next (start j f) 57 ⟨118,[],[]⟩ j
  let q := next p 5 ⟨121,[0,0],[]⟩ j
  have a : Straight (start j f) 57 p := Straight.unchanged (by
    rw [show image (start j f) = code from installed]
    have op := gate j f
    rw [ite_eq_right no] at op
    exact op)
  have b : Straight p 5 q := Straight.unchanged (by
    rw [show image p = code from installed]; exact Block.deny _ _ _ _)
  by_cases low : f.gas < 57+5
  · exact .inl (run_of_path native (.refl _) ((a.trans b).low low j))
  have stop := halt_pure (p := q) (revert := true) (cost := 0) (data := [])
    (by rw [show image q = code from installed]; rfl) (Nat.zero_le _)
  have done := run_of_path native ((a.trans b).path (Nat.le_of_not_gt low)) (halt stop j)
  refine .inr ⟨57+5,Nat.le_of_not_gt low,?_⟩
  simpa only [close,Exit.success,q,p,next,start,Nat.sub_sub,Nat.sub_zero,
    Bool.false_eq_true,↓reduceIte] using done

def prepare (c : Route) (p : Process) := next p 37 c.gasFrame p.journal

theorem callGas (installed : image p = code)
    (body : EVM.Storage.Plain code (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) 35 c.gasFrame (project p.journal p.env.owner)) :
    Straight p 37 (c.atCall (prepare c p)) := by
  let q := next p 35 c.gasFrame p.journal
  have path : Straight p 35 q := Straight.unchanged (by rw [installed]; exact body)
  have paid := c.gas q installed rfl
  simpa only [q,next,prepare,Nat.sub_sub] using path.trans paid

theorem beginRead (h : image (start j f) = code) (sender : Authorized f) :
    Straight (start j f) 94 (probe.atCall (prepare probe (authenticated j f))) := by
  refine (auth h sender).trans (callGas (c := probe) h ?_)
  have op := Block.probe (Pure.input f) (context j f) (project j f.owner)
  rw [show EVM.read 4 (code.drop 28) = Flash.id .fees by decide +kernel] at op
  exact op

theorem first (h : image p = code) (cpu : p.cpu = ⟨52,[],probe.memory⟩)
    (amount : arg (Pure.input p.env) 4 = n) :
    Straight p 37 ((Route.principal n).atCall (prepare (.principal n) p)) := by
  apply callGas h
  rw [cpu]
  have op := Block.principal (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) probe.selector probe.amount
  unfold arg at amount
  rw [show EVM.read 4 (code.drop 53) = Flash.id .repay by decide +kernel,amount] at op
  exact op

variable [ClientSite]

theorem second (h : Ready k s z p) (cpu : p.cpu = ⟨81,[],(Route.principal n).memory⟩)
    (amount : arg (Pure.input p.env) 36 = b) :
    Straight p 37 ((Route.premium b).atCall (prepare (.premium b) p)) := by
  apply callGas h.program
  rw [cpu]
  have op := Block.fee (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) (Route.principal n).selector n
  unfold arg at amount
  rw [show EVM.read 4 (code.drop 82) = Flash.id .repay by decide +kernel,amount] at op
  exact op

theorem doneExact (h : Ready k s z p) (cpu : p.cpu = ⟨110,[],(Route.premium b).memory⟩) :
    (p.env.gas < 13 ∧ V1.Abort p) ∨ ∀ j, eval j p = some ⟨p.journal,.returned (EVM.write 32 1),
      p.env.gas-13,p.observations⟩ := by
  let q := next p 13 ⟨117,[0,32],scratch [1,b]⟩ p.journal
  have path : Straight p 13 q := Straight.unchanged (by
    rw [h.program,cpu]
    exact Block.done _ _ _ _ _)
  by_cases low : p.env.gas < 13
  · exact .inl ⟨low,.exception (path.low low)⟩
  have tail := path.path (Nat.le_of_not_gt low)
  have fits : 0 + 32 ≤ (scratch [1,b]).length := by simp
  have ret := halt_pure (p := q) (revert := false) (cost := 0) (data := EVM.write 32 1) (by
    rw [show image q = code from h.program]
    change EVM.Action.halt (EVM.expand (scratch [1,b]) 0 32) false (EVM.slice (scratch [1,b]) 0 32) = _
    rw [EVM.paidMemory fits,EVM.sliceTaken fits]
    rfl) (Nat.zero_le _)
  exact .inr (fun j => tail j _ (halt ret j))

theorem done (h : Ready k s z p) (cpu : p.cpu = ⟨110,[],(Route.premium b).memory⟩) :
    V1.Abort p ∨ ∀ j, eval j p = some ⟨p.journal,.returned (EVM.write 32 1),
      p.env.gas-13,p.observations⟩ := by
  exact (doneExact h cpu).imp_left And.right

end FormalEVM.Flash.Client
