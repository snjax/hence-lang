import FormalEVM.Upgrade.Third.Rebase
import FormalEVM.Upgrade.Third.Parity

namespace FormalEVM.Upgrade.Third
open World World.Calls World.Execution World.Examples.Quota
open Proxy (Addresses Linked stored)
set_option maxRecDepth 5000

variable {d : Addresses} {j : State} {f : Frame} {creator addr : Address} {s : DSL.State}
  {a : Outcome} {b : Bool} {spent : Nat → Nat} {r : Request}

/-- Observers derive the phase and the cost to each user from the call
    history alone, independently of stored values or DSL execution. -/
def phase (b : Bool) (f : Frame) (a : Outcome) : Bool :=
  if a.exit.success ∧ Third.dispatch (Pure.input f) = .ok .rebase then true else b

def charge (f : Frame) (a : Outcome) (user : Nat) : Nat :=
  if a.exit.success ∧ Third.dispatch (Pure.input f) = .ok (.legacy .consume) ∧ user = f.sender.val
  then arg (Pure.input f) 0 else 0

structure Held (d : Addresses) (j : State) (addr creator : Address) (basis : DSL.State)
    (b : Bool) (spent : Nat → Nat) : Prop extends Live d j addr creator where
  exactState : ∃ t, Valid creator t b ∧ Represents (project j addr) (encode b t) ∧
    t version = 2 ∧ (∀ u, t (limit u) = basis (limit u)) ∧ (∀ u, t (used u) = spent u)

theorem Ready.holds (h : Ready d j f creator s b)
    (hit : Hits (.legacy .upgrade) (Pure.input f)) (trace : Execution.run j f = some a)
    (ok : a.exit.success = true) :
    Held d a.pending f.owner creator s false (fun _ => 0) := by
  obtain ⟨r,post,done,eq,_⟩ := h.applied trace ok
  cases Third.unique done.hit hit
  have one : s version = 1 := done.allowed.2.1
  obtain ⟨_,carry,_⟩ := migrate h.valid.reach one
  cases h.valid.first one
  refine ⟨h.next trace,?_⟩
  rw [eq,stored]
  exact ⟨_,done.valid,done.model,carry.1,fun _ => rfl,carry.2.2⟩

theorem Held.step (prev : Held d j f.owner creator s b spent) (active : f.codeAt = f.owner)
    (trace : Execution.run j f = some a) :
    Held d a.pending f.owner creator s (phase b f a) (fun u => spent u + charge f a u) := by
  obtain ⟨t,valid,rep,two,caps,debits⟩ := prev.exactState
  have h : Ready d j f creator t b := ⟨prev.toLinked,active,prev.originals,valid,rep⟩
  refine ⟨h.next trace,?_⟩
  cases ok : a.exit.success with
  | false =>
    rw [h.rollback trace ok]
    simp only [phase,charge,ok,Bool.false_eq_true,false_and,↓reduceIte,Nat.add_zero]
    exact ⟨_,valid,rep,two,caps,debits⟩
  | true =>
    obtain ⟨r,_,done,eq,_⟩ := h.applied trace ok
    have live : r.live := by
      have allowed := done.allowed
      cases r with
      | legacy m =>
        cases m <;> simp [Permitted,Allowed,Request.live,two] at allowed ⊢
      | _ => trivial
    have route := (Third.dispatch_iff _ _).mpr ⟨done.hit,live⟩
    have flag : phase b f a = flagAfter b r := by cases r <;> simp [phase,flagAfter,ok,route]
    rw [eq,stored,flag]
    refine ⟨_,done.valid,done.model,?_⟩
    cases r with
    | rebase | report => exact ⟨two,caps,fun u => by simp [Third.next,charge,route,debits]⟩
    | legacy m =>
      cases m with
      | setLimit | upgrade => exact False.elim live
      | available => exact ⟨two,caps,fun u => by simp [Third.next,effect,charge,route,debits]⟩
      | consume =>
        refine ⟨two,fun u => caps u,?_⟩
        intro u
        by_cases same : u = f.sender.val
        · subst u
          simp [Third.next,effect,DSL.replace,Execution.context,charge,ok,route,debits]
        · have diff := Ne.symm same
          simp [Third.next,effect,DSL.replace,Execution.context,charge,ok,route,same,diff,used]
          exact debits u

theorem Held.refresh {k : State} (prev : Held d j addr creator s b spent)
    (linked : Linked d k addr Third.code)
    (same : k.ledger.state.current addr = j.ledger.state.current addr)
    (orig : ∀ i, i < EVM.modulus → k.ledger.state.original addr i < EVM.modulus) :
    Held d k addr creator s b spent := by
  obtain ⟨t,valid,rep,rest⟩ := prev.exactState
  have next := preserved same rep
  exact ⟨⟨linked,orig,t,b,valid,next⟩,t,valid,next,rest⟩

/-- Start at the first successful upgrade, so every later report covers
    consumption that occurred *before* rebase as well as subsequent calls. -/
inductive After (d : Addresses) (addr creator : Address) (basis : DSL.State) :
    State → Bool → (Nat → Nat) → Prop where
  | upgrade {j : State} {f : Frame} {a : Outcome}
      (owner : f.owner = addr) (ready : Ready d j f creator basis false)
      (hit : Hits (.legacy .upgrade) (Pure.input f)) (trace : Execution.run j f = some a)
      (ok : a.exit.success = true) : After d addr creator basis a.pending false (fun _ => 0)
  | call {j : State} {f : Frame} {a : Outcome} {b : Bool} {spent : Nat → Nat}
      (prev : After d addr creator basis j b spent)
      (owner : f.owner = addr) (active : f.codeAt = f.owner)
      (trace : Execution.run j f = some a) :
      After d addr creator basis a.pending (phase b f a) (fun u => spent u + charge f a u)
  | refresh {j k : State} {b : Bool} {spent : Nat → Nat}
      (prev : After d addr creator basis j b spent)
      (linked : Linked d k addr Third.code)
      (same : k.ledger.state.current addr = j.ledger.state.current addr)
      (orig : ∀ i, i < EVM.modulus → k.ledger.state.original addr i < EVM.modulus) :
      After d addr creator basis k b spent

theorem After.held (story : After d addr creator s j b spent) :
    Held d j addr creator s b spent := by
  induction story with
  | upgrade owner ready hit trace ok =>
    subst addr
    exact ready.holds hit trace ok
  | call _ owner active trace prev =>
    subst addr
    exact prev.step active trace
  | refresh _ linked same orig prev => exact prev.refresh linked same orig

def permits (creator : Address) (s : DSL.State) (spent : Nat → Nat)
    (b : Bool) (f : Frame) : Request → Prop
  | .legacy .setLimit | .legacy .upgrade => False
  | .legacy .available => True
  | .legacy .consume => spent f.sender.val + arg (Pure.input f) 0 ≤ s (limit f.sender.val) ∧
      f.readOnly = false
  | .rebase => b = false ∧ f.sender = creator ∧ f.readOnly = false
  | .report => b = true

def response (s : DSL.State) (spent : Nat → Nat) (i : EVM.Input) : Request → Bytes
  | .legacy .available => EVM.write 32 (s (limit (arg i 0)) - spent (arg i 0))
  | .report => EVM.write 32 (spent (arg i 0)*1000)
  | _ => []

/-- Independent entitlement theorem for every request throughout V2 and V3.
    Upgrading changes neither the spending condition nor any legacy result. -/
theorem After.rights (story : After d f.owner creator s j b spent) (active : f.codeAt = f.owner)
    (hit : Hits r (Pure.input f)) :
    (∀ u : Address, spent u.val ≤ s (limit u.val)) ∧
    (∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      permits creator s spent b f r ∧ j.depth < 1024 ∧ need ≤ gas) ∧
    (∀ a, Execution.run j f = some a → a.exit.success = true →
       a.exit = .returned (response s spent (Pure.input f) r)) := by
  have prev := story.held
  obtain ⟨t,valid,rep,two,caps,debits⟩ := prev.exactState
  have h : Ready d j f creator t b := ⟨prev.toLinked,active,prev.originals,valid,rep⟩
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [← debits,← caps]
    exact (invariant.mp (history valid.reach).1).2.2.1 _ u.isLt
  · have eq : Permitted t b (Pure.input f) (Execution.context j f) r ↔
        permits creator s spent b f r := by
      cases r with
      | legacy m => cases m <;> simp [Permitted,Allowed,permits,Execution.context,two,caps,debits]
      | rebase =>
        simp [Permitted,permits,Execution.context,two,Fin.ext_iff,(history valid.reach).2.1]
      | report => rfl
    simpa only [eq] using h.available hit
  · intro a trace ok
    obtain ⟨_,_,done,_,ret⟩ := h.applied trace ok
    rw [Third.unique done.hit hit] at ret
    rw [ret]
    cases r with
    | legacy m => cases m <;> simp [bytes,response,payload,answer,caps,debits]
    | _ => simp [bytes,response,debits]

theorem After.reports (story : After d addr creator s j true spent) :
    ∃ t, ReportRep (project j addr) t ∧
      ∀ u : Address, t (remaining u.val) = s (limit u.val) - spent u.val ∧
        t (reported u.val) = spent u.val * 1000 := by
  obtain ⟨t,valid,rep,_,caps,debits⟩ := story.held.exactState
  refine ⟨remap t,reportRep valid rep,fun u => ?_⟩
  rw [← debits,← caps]
  exact amounts t u.val

end FormalEVM.Upgrade.Third
