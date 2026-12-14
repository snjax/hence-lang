import FormalEVM.Proof.Account.Receipt

namespace FormalEVM.Proof.Account
open EVM

/-- Every address has its own word. There is no quantifier over a finite
    test set and no restriction on the remaining physical storage. -/
def Represents (slot : String) (s : Storage.State) (z : DSL.State) :=
  ∀ who, who < 2^160 → s.current who = z (.field slot who) ∧ s.current who < modulus

/-- Only the caller's own word can be modified. Exceptions and reverts
    both roll back. The former may also mean insufficient gas. -/
def Observes (slot : String) (caller : Nat) (s : Storage.State) (o : DSL.Outcome) (z : DSL.State)
    (gas bound : Nat) (receipt : Storage.Outcome) : Prop :=
  (∀ k, k ≠ caller → receipt.2.current k = s.current k) ∧
  match receipt.1 with
  | .unsupported => False
  | .exception => receipt.2 = s ∧ (gas < bound ∨ o.result = .failure .staticViolation)
  | .done true data _ => receipt.2 = s ∧ data = [] ∧ o.result = .failure .empty
  | .done false data _ =>
      Represents slot receipt.2 z ∧ ∃ n, o.result = .success n ∧ data = write 32 n

/-- All gas budgets and all matching ABI requests. The source transition
    is unique and trace-free, including on a failing static write. -/
def Refines (c : DSL.Contract) (slot : String) (rt : Bytes) (bound : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State) (z : DSL.State)
    (method : DSL.Signature), e.caller < 2^160 → Represents slot s z →
    World.Surface.Decodes c method i →
    ∃ (o : DSL.Outcome) (next : DSL.State),
      (∀ out state, c.admits method.name
        {args := World.Surface.args method i, sender := e.caller, read := z, static := e.static}
        [] out state ↔ out = o ∧ state = next) ∧ o.trace = [] ∧
      Observes slot e.caller s o next gas bound (Storage.run rt i e gas s)

def Answers (o : DSL.Outcome) (r : Result) : Prop :=
  match r with
  | .exception => o.result = .failure .staticViolation
  | .done true data _ => data = [] ∧ o.result = .failure .empty
  | .done false data _ => ∃ n, o.result = .success n ∧ data = write 32 n
  | .unsupported => False

/-- No static violation can masquerade as REVERT, and a gas-funded
    exception has exactly one DSL justification. -/
theorem Refines.strict {c : DSL.Contract} {slot : String} {rt : Bytes} {bound : Nat}
    (h : Refines c slot rt bound)
    {i : Input} {e : Storage.Env} {gas : Nat} {s : Storage.State} {z : DSL.State}
    {method : DSL.Signature} {o : DSL.Outcome} {next : DSL.State}
    (addr : e.caller < 2^160) (rep : Represents slot s z) (dec : World.Surface.Decodes c method i)
    (adm : c.admits method.name
      {args := World.Surface.args method i, sender := e.caller, read := z, static := e.static}
      [] o next) (enough : bound ≤ gas) : Answers o (Storage.run rt i e gas s).1 := by
  obtain ⟨_,_,unique,_,_,body⟩ := h i e gas s z method addr rep dec
  rw [((unique _ _).mp adm).1]
  cases halt : (Storage.run rt i e gas s).1 with
  | unsupported => rw [halt] at body; exact body
  | exception =>
    rw [halt] at body
    exact body.2.resolve_left (Nat.not_lt_of_ge enough)
  | done flag data left =>
    rw [halt] at body
    cases flag <;> exact body.2

end FormalEVM.Proof.Account
