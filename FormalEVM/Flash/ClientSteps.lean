import FormalEVM.Flash.ClientPay
import FormalEVM.Flash.ClientProbe

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {k : Token.Scope} {s : DSL.State} {z n b : Nat} {p : Process}
  {f : Frame} {j : State} {c : Route}

def authenticated (j : State) (f : Frame) : Process :=
  next (start j f) 21 ⟨8,[],[]⟩ j

theorem auth (h : Ready k s z (start j f)) (sender : f.sender = 256) :
    Straight (start j f) 21 (authenticated j f) := by
  apply Straight.unchanged
  rw [h.program]
  have op := Block.auth (Pure.input f) (context j f) (project j f.owner)
  rw [show (context j f).caller = 256 from congrArg Fin.val sender,ite_eq_left (by rfl)] at op
  exact op

def prepare (c : Route) (p : Process) := next p 37 c.gasFrame p.journal

theorem callGas (installed : image p = code)
    (body : EVM.Storage.Plain code (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) 35 c.gasFrame (project p.journal p.env.owner)) :
    Straight p 37 (c.atCall (prepare c p)) := by
  let q := next p 35 c.gasFrame p.journal
  have path : Straight p 35 q := Straight.unchanged (by rw [installed]; exact body)
  have paid := c.gas q installed rfl
  simpa only [q,next,prepare,Nat.sub_sub] using path.trans paid

theorem beginRead (h : Ready k s z (start j f)) (sender : f.sender = 256) :
    Straight (start j f) 58 (probe.atCall (prepare probe (authenticated j f))) := by
  refine (auth h sender).trans (callGas (c := probe) h.program ?_)
  have op := Block.probe (Pure.input f) (context j f) (project j f.owner)
  rw [show EVM.read 4 (code.drop 9) = Flash.id .fees by decide +kernel] at op
  exact op

theorem first (h : Ready k s z p) (cpu : p.cpu = ⟨33,[],probe.memory⟩)
    (amount : arg (Pure.input p.env) 4 = n) :
    Straight p 37 ((Route.principal n).atCall (prepare (.principal n) p)) := by
  apply callGas h.program
  rw [cpu]
  have op := Block.principal (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) probe.selector probe.amount
  unfold arg at amount
  rw [show EVM.read 4 (code.drop 34) = Flash.id .repay by decide +kernel,amount] at op
  exact op

theorem second (h : Ready k s z p) (cpu : p.cpu = ⟨62,[],(Route.principal n).memory⟩)
    (amount : arg (Pure.input p.env) 36 = b) :
    Straight p 37 ((Route.premium b).atCall (prepare (.premium b) p)) := by
  apply callGas h.program
  rw [cpu]
  have op := Block.fee (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) (Route.principal n).selector n
  unfold arg at amount
  rw [show EVM.read 4 (code.drop 63) = Flash.id .repay by decide +kernel,amount] at op
  exact op

theorem doneExact (h : Ready k s z p) (cpu : p.cpu = ⟨91,[],(Route.premium b).memory⟩) :
    (p.env.gas < 13 ∧ V1.Abort p) ∨ ∀ j, eval j p = some ⟨p.journal,.returned (EVM.write 32 1),
      p.env.gas-13,p.observations⟩ := by
  let q := next p 13 ⟨98,[0,32],scratch [1,b]⟩ p.journal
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

theorem done (h : Ready k s z p) (cpu : p.cpu = ⟨91,[],(Route.premium b).memory⟩) :
    V1.Abort p ∨ ∀ j, eval j p = some ⟨p.journal,.returned (EVM.write 32 1),
      p.env.gas-13,p.observations⟩ := by
  exact (doneExact h cpu).imp_left And.right

end FormalEVM.Flash.Client
