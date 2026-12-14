import FormalEVM.Market.Baseline
import FormalEVM.Market.QuoteState
import FormalEVM.Exchange.Retention

namespace FormalEVM.Market
open World World.Execution IR
open Exchange (retain ambient Represents)
open DSL.Exchange.Full (program)
set_option maxRecDepth 32000
set_option maxHeartbeats 450000

def request (f : Frame) (s : DSL.State) (xs : List Nat) : DSL.Context :=
  {args:=xs,sender:=f.sender.val,read:=s,static:=f.readOnly}

/-- A retained effect must come from the declared method of this exact
    request, with the same sender, arguments, value, static bit and result. -/
def Applied (j : State) (f : Frame) (s : DSL.State) (a : Outcome) (t : DSL.State) :=
  ∃ target xs guard rs ns tr,
    ServiceRoute.route program (Pure.input f) = (target,xs) ∧
    program.guardedAdmits false guard target (ambient j f) (request f s xs) rs
      ⟨.success ns,tr⟩ t ∧ a.exit = .returned (ns.flatMap (EVM.write 32))

def Explains (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (a : Outcome)
    (keep : Bool) (t : DSL.State) :=
  (((retain j a keep).ledger = j.ledger ∧ t = s) ∨ (keep = true ∧ Applied j f s a t)) ∧
    Exchange.Ready live (retain j a keep) f.owner t

def Advances (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (a : Outcome)
    (keep : Bool) := ∃ t, Explains live j f s a keep t

variable {live : LP.Scope} {j : State} {f : Frame} {s t : DSL.State} {a : Outcome}
  {xs : List Nat} {target : DSL.Service.Target} {guard : Bool}
  {rs : List DSL.Service.Answer} {ns : List Nat} {tr : List DSL.Service.Effect}

theorem Ready.initial (h : Ready live j f s) : Exchange.Ready live j f.owner s :=
  ⟨h.valid,h.clean,h.rep⟩

theorem Ready.unchanged (h : Ready live j f s) (same : a.pending.ledger = j.ledger)
    (keep : Bool) : Advances live j f s a keep := by
  have eq : (retain j a keep).ledger = j.ledger := by
    unfold retain Attempt.finish
    split
    · split <;> first | assumption | rfl
    · rfl
  exact ⟨s,.inl ⟨eq,rfl⟩,h.initial.preserve (by rw [eq])⟩

theorem Ready.stopped (h : Ready live j f s) (ran : run j f = some a)
    (stop : ∃ b, run j f = some b ∧ b.pending.ledger = j.ledger)
    (keep : Bool) : Advances live j f s a keep := by
  obtain ⟨b,eq,same⟩ := stop
  rw [ran] at eq
  cases eq
  exact h.unchanged same keep

theorem Ready.success (h : Ready live j f s) (routed : ServiceRoute.route program (Pure.input f) = (target,xs))
    (spec : program.guardedAdmits false guard target (ambient j f) (request f s xs) rs ⟨.success ns,tr⟩ t)
    (exit : a.exit = .returned (ns.flatMap (EVM.write 32)))
    (valid : DSL.Exchange.Valid t) (rep : Represents live (project a.pending f.owner) t)
    (keep : Bool) : Advances live j f s a keep := by
  cases keep
  · exact ⟨s,.inl ⟨rfl,rfl⟩,h.initial⟩
  have clean : DSL.Ambient.Clean t := by
    unfold DSL.Service.Program.guardedAdmits at spec
    simp only [Bool.false_eq_true,↓reduceIte] at spec
    split at spec
    · cases spec.2.1
    · exact spec.2.2.2.1
  refine ⟨t,.inr ⟨rfl,target,xs,guard,rs,ns,tr,routed,spec,exit⟩,valid,clean,?_⟩
  have retained : retain j a true = a.pending := by simp [retain,Attempt.finish,exit,Exit.success]
  rw [retained]
  exact rep

end FormalEVM.Market
