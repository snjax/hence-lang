import FormalEVM.Upgrade.Third.Model
import FormalEVM.Upgrade.Third.Legacy

namespace FormalEVM.Upgrade.Third
open EVM World.Examples.Quota
set_option maxRecDepth 5000

/-- The V1/V2 history is a witness for a V3 state, even after further consumption.
    The witness determines the user's original entitlement and all debits. -/
structure Valid (creator : World.Address) (s : DSL.State) (b : Bool) : Prop where
  reach : Reachable creator s
  active : b = true → s version = 2

def imageFor (s : DSL.State) := if s version = 1 then Upgrade.code else code

def Permitted (s : DSL.State) (b : Bool) (i : Input) (e : Storage.Env) : Request → Prop
  | .legacy m => Allowed s e i m
  | .rebase => s version = 2 ∧ b = false ∧ e.caller = s admin ∧ e.static = false
  | .report => b = true

def next (s : DSL.State) (i : Input) (e : Storage.Env) : Request → DSL.State
  | .legacy m => effect s e i m
  | _ => s

def flagAfter (b : Bool) : Request → Bool
  | .rebase => true
  | _ => b

def bytes (s : DSL.State) (i : Input) : Request → Bytes
  | .legacy m => payload m (answer s i m)
  | .rebase => []
  | .report => write 32 (s (used (arg i 0))*1000)

def slotOf (i : Input) (e : Storage.Env) : Request → Option Nat
  | .legacy m => target i e m
  | .rebase => some 1
  | .report => none

/-- Every success in V3 implements the new source relation. Old methods must
    additionally satisfy the old relation, so the upgrade is backwards compatible. -/
def Source (s : DSL.State) (b : Bool) (i : Input) (e : Storage.Env) : Request → Prop
  | .legacy m => protocol.admits (method m).name (context m i e s) []
        ⟨.success (answer s i m),[]⟩ (effect s e i m) ∧
      (b = true → reporting.admits (method m).name (ctx (remap s) e (args m i)) []
        ⟨.success (answer s i m),[]⟩ (remap (effect s e i m)))
  | .rebase => migration.admits "rebase" (ctx s e []) []
        ⟨.success 0,[]⟩ (DSL.replace s version 3) ∧ reporting.invariant (remap s)
  | .report => reporting.admits "spentMilli" (ctx (remap s) e [arg i 0]) []
        ⟨.success (s (used (arg i 0))*1000),[]⟩ (remap s)

structure Applied (creator : World.Address) (s : DSL.State) (b : Bool) (i : Input)
    (e : Storage.Env) (st : Storage.State) (r : Request) (post : Storage.State) : Prop where
  hit : Hits r i
  allowed : Permitted s b i e r
  source : Source s b i e r
  valid : Valid creator (next s i e r) (flagAfter b r)
  model : Represents post (encode (flagAfter b r) (next s i e r))
  logs : post.logs = st.logs
  frame : ∀ k, some k ≠ slotOf i e r → post.current k = st.current k

inductive Profile (image : Bytes) (creator : World.Address) (s : DSL.State)
    (b : Bool) (i : Input) (e : Storage.Env) (st : Storage.State) (r : Request) : Prop where
  | allow {need cost post} (enough : cost ≤ need)
      (done : Applied creator s b i e st r post)
      (run : ∀ gas, Storage.run image i e gas st =
        if gas < need then (.exception,st)
        else (.done false (bytes s i r) (gas-cost),post))
  | revert {cost} (forbidden : ¬Permitted s b i e r)
      (run : ∀ gas, Storage.run image i e gas st =
        if gas < cost then (.exception,st) else (.done true [] (gas-cost),st))
  | readonly (forbidden : ¬Permitted s b i e r)
      (run : ∀ gas, Storage.run image i e gas st = (.exception,st))

variable {image : Bytes} {creator : World.Address} {s t : DSL.State} {b : Bool}
  {i : Input} {e : Storage.Env} {st : Storage.State} {m : Method} {out : DSL.Outcome}

theorem Valid.versions (h : Valid creator s b) : s version = 1 ∨ s version = 2 := by
  obtain ⟨lo,hi⟩ := (invariant.mp (history h.reach).1).2.2.2
  omega

theorem Valid.first (h : Valid creator s b) (one : s version = 1) : b = false := by
  cases b
  · rfl
  · have := h.active rfl; omega

private theorem retained (active : s version = 2) (allowed : Allowed s e i m) :
    effect s e i m version = 2 := by
  cases m <;> simp only [Allowed,effect] at allowed ⊢
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact active
  · exact active

private theorem compatible (valid : protocol.invariant s) (active : s version = 2)
    (hit : Matches m i) (env : e.Valid) (allowed : Allowed s e i m) :
    reporting.admits (method m).name (ctx (remap s) e (args m i)) []
      ⟨.success (answer s i m),[]⟩ (remap (effect s e i m)) := by
  cases m with
  | consume =>
    have call := consumeV3 valid env active (arg_lt i 0)
    rw [ite_eq_left ((canSpend valid active env i).mp allowed),
      spendPlan, ite_eq_left ⟨active,allowed.2.1⟩,ite_eq_right (by simp [allowed.2.2])] at call
    exact call
  | available => exact readV3 valid env (FitsAddress hit (.inr rfl))
  | _ => simp [Allowed,active] at allowed

private theorem legacy (h : Valid creator s b) (hit : Matches m i) (env : e.Valid)
    (call : protocol.admits (method m).name (context m i e s) [] out t)
    {after : DSL.State} (receipt : ReceiptFor image i e st (encode b s) m out after)
    (eq : after = encode b t) :
    Profile image creator s b i e st (.legacy m) := by
  have proof := rights hit call
  cases receipt with
  | @commit v cost need post after _ enough model logs frame run =>
    obtain ⟨allowed,hv⟩ := (proof.1 v).mp rfl
    have ht := proof.2 allowed
    subst v t after
    exact .allow enough ⟨hit,allowed,⟨call,fun ok =>
      compatible (history h.reach).1 (h.active ok) hit env allowed⟩,
      ⟨.step h.reach call,fun ok => retained (h.active ok) allowed⟩,model,logs,frame⟩ run
  | revert run =>
    exact .revert (fun ok => by cases (proof.1 _).mpr ⟨ok,rfl⟩) run
  | readonly _ run =>
    exact .readonly (fun ok => by cases (proof.1 _).mpr ⟨ok,rfl⟩) run

theorem legacyProfile (h : Valid creator s b) (rep : Represents st (encode b s))
    (hit : Matches m i) (env : e.Valid) :
    Profile (imageFor s) creator s b i e st (.legacy m) := by
  rcases h.versions with one | two
  · cases h.first one
    rw [imageFor,ite_eq_left one]
    obtain ⟨_,_,call,receipt⟩ := Upgrade.methods h.reach rep hit env
    exact legacy h hit env call receipt rfl
  · rw [imageFor,ite_eq_right (by omega)]
    obtain ⟨_,_,call,receipt⟩ := methods h.reach rep two hit env
    exact legacy h hit env call receipt rfl

end FormalEVM.Upgrade.Third
