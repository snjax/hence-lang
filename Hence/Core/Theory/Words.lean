import Hence.Core.Theory.Lives

/-!
The words of a theorem about a protocol: who is in a group, what the group has got, and what all others did. They are
functions on the calls of a history, so a search can compute them and a proof can unfold them.
-/
namespace Hence.Core.Spec

abbrev Address := Nat
/-- Some accounts that act together. One person can have many. -/
abbrev Group := List Address
/-- Ether is counted like a token. No token has this address. -/
def ether : Address := 0

/-- The name of the method, or `receive` for a plain payment. -/
def Call.method (c : Call) : String := match c.input with
  | .method sig _ => (sig.takeWhile (· ≠ '(')).toString
  | _ => "receive"
/-- The call was made by one of these accounts. -/
abbrev Call.by (c : Call) (G : Group) : Prop := c.ctx.sender ∈ G

/-- What one call to a token moves to the group, less what it moves away from it. -/
def Act.gain (G : Group) (token : Address) (x : Act) : Int := match x.request with
  | .call a _ sig args _ => if a = token then match sig.name, args with
    | "transfer", [to,n] => if to ∈ G then n else 0
    | "transferFrom", [a,b,n] => (if b ∈ G then (n : Int) else 0) - if a ∈ G then n else 0
    | _, _ => 0 else 0
  | .send to n => if token = ether ∧ to ∈ G then n else 0
  | .create .. => 0
/-- What the group gets in a call by the caller in `c` with these calls to others, less what it pays. -/
def moved (G : Group) (token : Address) (c : Ctx) (acts : List Act) : Int :=
  (acts.map (Act.gain G token)).sum - if token = ether ∧ c.sender ∈ G then c.value else 0
def Call.gain (G : Group) (token : Address) (c : Call) : Int := moved G token c.ctx c.acts
/-- What the group has received in these calls minus what it has paid. -/
def gain (G : Group) (token : Address) (cs : List Call) : Int := (cs.map (Call.gain G token)).sum

variable {p : Core.Spec}
/-- The group as seen by a contract, which is never a member itself. So no statement has to exclude it. -/
def Life.outside (h : Life p) (G : Group) : Group := G.filter (· ≠ h.me)
/-- What the group has gained since the creation. -/
def Life.gain (h : Life p) (G : Group) (token : Address) : Int := Spec.gain (h.outside G) token h.calls
/-- What the group has gained in the calls after the first `n`. -/
def Life.gainAfter (h : Life p) (n : Nat) (G : Group) (token : Address) : Int := Spec.gain (h.outside G) token (h.calls.drop n)
/-- The calls of everybody else, and those after the first `n`. -/
def Life.others (h : Life p) (G : Group) (n : Nat := 0) : List Call := (h.calls.drop n).filter fun c => c.ctx.sender ∉ h.outside G

theorem Life.not_member (h : Life p) (G : Group) : h.me ∉ h.outside G := by simp [Life.outside]

/-- If a group acts alone from some moment on and has lost none of these tokens since then, it has won none of them.
    `tokens` are the fields that hold their addresses. -/
def NoArbitrage (p : Core.Spec) [M : Model p] (tokens : List (M.State → Address)) : Prop :=
  ∀ h : Life p, ∀ n : Nat, ∀ G : Group, h.others G n = [] →
    (∀ t ∈ tokens, 0 ≤ h.gainAfter n G (t h.now)) → ∀ t ∈ tokens, h.gainAfter n G (t h.now) ≤ 0

/-- `NoArbitrage Pool first second`, with the names of the source. -/
syntax (name := noArbitrage) "NoArbitrage " ident (ppSpace colGt ident)+ : term
macro_rules (kind := noArbitrage)
  | `(NoArbitrage $c $ts*) => do
    let field (t : Lean.Ident) := Lean.mkIdentFrom t (c.getId ++ `State ++ t.getId)
    let fs := ts.map field
    `(Hence.Core.Spec.NoArbitrage $(Lean.mkIdentFrom c (c.getId ++ `spec)) [$fs,*])

end Hence.Core.Spec
