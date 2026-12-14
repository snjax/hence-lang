import FormalEVM.V1.Call
import FormalEVM.Token.ExternalBool

namespace FormalEVM.V1.Site
open World World.Execution World.Calls
set_option maxRecDepth 12000

/-- Every token call requires the live account's actual code, representation
    and collision side conditions. This hypothesis permits cold or warm access. -/
structure Enabled (keys : Token.Scope) (s : DSL.State) (c : Site) (p : Process) : Prop where
  native : precompile c.target = false
  installed : Token.External.Profile (p.journal.ledger.code c.target)
  valid : DSL.Examples.Token.Reachable s
  rep : Token.Represents keys (project p.journal c.target) s
  fits : c.packet.amount < EVM.modulus
  covers : Token.Covers keys c.packet.input (context p.journal (c.child p)) c.packet.method

variable {keys : Token.Scope} {s : DSL.State} {p : Process} {c : Site} {a : Outcome}

theorem Enabled.configured (h : c.Enabled keys s p) :
    Token.External.Configured keys s (c.ticket p).entry (c.child p) := by
  rw [c.entry]
  refine ⟨h.native,h.installed,h.valid,h.rep,?_⟩
  intro m decode
  rw [Token.unambiguous (i := c.packet.input) decode (c.packet.decodes h.fits)]
  exact h.covers

private theorem step_call (op : opcode p = 0xf1) :
    step p = match beginCall p with
     | .exception => .halt .exception 0
     | .refused q => .next q
     | .entered t => .enter t
     | .unsupported => .unsupported := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op]
  rfl

theorem unaffordable (op : opcode (c.atCall p) = 0xf1) (low : p.env.gas < c.fee p) (j : State) :
    eval j (c.atCall p) = some ⟨j,.exception,0,p.observations⟩ := by
  have act := step_call op
  rw [c.begin p op,ite_eq_left low] at act
  exact halt act j

theorem too_deep (op : opcode (c.atCall p) = 0xf1) (enough : c.fee p ≤ p.env.gas)
    (depth : p.journal.depth + 1 > 1024) : Path (c.atCall p) (c.refused p) := by
  have act := step_call op
  rw [c.begin p op,ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_left depth] at act
  apply Path.one act
  change c.budget p - c.offer p + c.offer p < p.env.gas
  rw [c.forwarded_exact p]
  have fee : 0 < c.fee p := by unfold fee; split <;> decide
  unfold budget
  omega

/-- A successful checked transfer produces a canonical true word and a DSL
    transition with exactly the logged effects. Failed calls remain visible. -/
structure Result (keys : Token.Scope) (s : DSL.State) (c : Site) (p : Process) (a : Outcome) : Prop where
  summary : Token.External.Summary keys s (c.ticket p).entry (c.child p) a
  arguments : Token.arguments c.packet.method (Pure.input (c.child p)) = c.packet.args
  success : a.exit.success = true →
    Token.External.Success keys s (c.ticket p).entry (c.child p) c.packet.method a

theorem executed (op : opcode (c.atCall p) = 0xf1) (enough : c.fee p ≤ p.env.gas)
    (depth : p.journal.depth + 1 ≤ 1024)
    (cert : c.Enabled keys s p) :
    ∃ a, c.Result keys s p a ∧ Path (c.atCall p) (resume (c.ticket p) a) := by
  have entered : beginCall (c.atCall p) = .entered (c.ticket p) := by
    rw [c.begin p op,ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_right (Nat.not_lt_of_ge depth)]
  obtain ⟨a,info,path⟩ := Token.External.Profile.entered entered cert.configured
  refine ⟨a,⟨info,c.packet.amount_args cert.fits,?_⟩,path⟩
  refine info.success (c.packet.decodes cert.fits) ?_
  unfold Packet.method
  split <;> rfl

theorem Result.unchanged (h : c.Result keys s p a) :
    a.pending.ledger.code = p.journal.ledger.code ∧
    a.pending.ledger.state.transient = p.journal.ledger.state.transient ∧
    a.pending.ledger.state.original = p.journal.ledger.state.original ∧
    a.pending.ledger.balance = p.journal.ledger.balance ∧
    ∀ other, other ≠ c.target →
      a.pending.ledger.state.current other = p.journal.ledger.state.current other ∧
      a.pending.warmSlot other = p.journal.warmSlot other := by
  rw [h.summary.isolated,c.entry]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro other different
  simp [patch,child,Journal.touch,different]

theorem Result.resumeGas (h : c.Result keys s p a) :
    (resume (c.ticket p) a).env.gas = c.budget p - (c.offer p - a.gasLeft) := by
  change c.budget p - c.offer p + a.gasLeft = _
  have m : a.gasLeft ≤ c.offer p := h.summary.metered
  rw [c.forwarded_exact p] at m ⊢
  omega

end FormalEVM.V1.Site
