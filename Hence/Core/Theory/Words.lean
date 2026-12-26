import Hence.Core.Theory.Lives
import Hence.Core.Theory.Takes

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

/-- The call was made by one of these accounts. -/
abbrev Call.by (c : Call) (G : Group) : Prop := c.ctx.sender ∈ G

/-- What one call to a token moves to the group, less what it moves away from it. -/
@[takes_for_granted "a token moves exactly the amount of each transfer that it confirms"]
def Request.gain (G : Group) (token : Address) : Request → Int
  | .call a _ sig args _ => if a = token then match sig.name, args with
    | "transfer", [to,n] => if to ∈ G then n else 0
    | "transferFrom", [a,b,n] => (if b ∈ G then (n : Int) else 0) - if a ∈ G then n else 0
    | _, _ => 0 else 0
  | .send to n => if token = ether ∧ to ∈ G then n else 0
  | .create .. => 0
/-- What the group gets in a call by the caller in `c` with these calls to others, less what it pays. -/
def moved (G : Group) (token : Address) (c : Ctx) (asked : List Request) : Int :=
  (asked.map (Request.gain G token)).sum - if token = ether ∧ c.sender ∈ G then c.value else 0
def Call.gain (G : Group) (token : Address) (c : Call) : Int := moved G token c.ctx (c.acts.map (·.request))
/-- What the group has received in these calls minus what it has paid. -/
def gain (G : Group) (token : Address) (cs : List Call) : Int := (cs.map (Call.gain G token)).sum

def Step.shut : Step → Bool
  | .call _ _ _ _ _ during => during.isEmpty
  | _ => true
def Body.shut : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.shut && rest.shut
  | .branch _ _ yes no rest => yes.shut && no.shut && rest.shut
  | .inline _ _ _ _ body rest => body.shut && rest.shut
def shut (p : Core.Spec) : Bool := (p.creation :: p.methods ++ p.receive.toList).all (·.body.shut)
/-- No method lets others in while it waits (`during`). A life does not tell what they pay and get in the middle of a call, so a
    count of tokens would be wrong. `hence_import` gives this for each contract where it is true. -/
class OneCallAtATime (p : Core.Spec) : Prop where
  shut : Spec.shut p = true

variable {p : Core.Spec}
/-- The group as seen by a contract, which is never a member itself. So no statement has to exclude it. -/
def Life.outside (h : Life p) (G : Group) : Group := G.filter (· ≠ h.me)
/-- What the group has gained since the creation. -/
def Life.gain [OneCallAtATime p] (h : Life p) (G : Group) (token : Address) : Int := Spec.gain (h.outside G) token h.calls
/-- What the group has gained in the calls after the first `n`. -/
def Life.gainAfter [OneCallAtATime p] (h : Life p) (n : Nat) (G : Group) (token : Address) : Int := Spec.gain (h.outside G) token (h.calls.drop n)
/-- The calls of everybody else, and those after the first `n`. -/
def Life.others (h : Life p) (G : Group) (n : Nat := 0) : List Call := (h.calls.drop n).filter fun c => c.ctx.sender ∉ h.outside G

/-- One call as a step of the import. -/
theorem Call.Fits.step [M : Model p] {me : Nat} {s : State} {c : Call} (h : c.Fits p me s) (valid : Valid p s) :
    Valid p c.result.state ∧ M.Step (M.view s) c.ctx c.method (c.acts.map (Act.seen M.view)) (M.view c.result.state) := by
  have fair : Fair p c.acts := fun x m t l v => (h.goes.others (M := M) x m t l v).1
  exact ⟨(enter_far M.closed valid fair h.goes.goes).1.2,M.stepped valid fair h.goes.goes⟩
theorem Call.requests {M : Model p} (c : Call) : (c.acts.map (Act.seen M.view)).map (·.request) = c.acts.map (·.request) := by
  simp [Act.seen]

theorem Life.not_member (h : Life p) (G : Group) : h.me ∉ h.outside G := by simp [Life.outside]

/-- If a group acts alone from some moment on and has lost none of these tokens since then, it has won none of them.
    `tokens` are the fields that hold their addresses. -/
@[pp_nodot] def NoArbitrage (p : Core.Spec) [OneCallAtATime p] [M : Model p] (tokens : List (M.State → Address)) : Prop :=
  ∀ h : Life p, ∀ n : Nat, ∀ G : Group, h.others G n = [] →
    (∀ t ∈ tokens, 0 ≤ h.gainAfter n G (t h.now)) → ∀ t ∈ tokens, h.gainAfter n G (t h.now) ≤ 0

/-- `NoArbitrage Pool first second`, with the names of the source. -/
syntax (name := noArbitrage) "NoArbitrage " ident (ppSpace colGt ident)+ : term
macro_rules (kind := noArbitrage)
  | `(NoArbitrage $c $ts*) => do
    let field (t : Lean.Ident) := Lean.mkIdentFrom t (c.getId ++ `State ++ t.getId)
    let fs := ts.map field
    `(Hence.Core.Spec.NoArbitrage $(Lean.mkIdentFrom c (c.getId ++ `spec)) [$fs,*])

/-- The name of a field as a statement writes it, if it is one of this contract. -/
def field? (p t : Lean.Ident) : Option Lean.Ident := do
  let c := p.getId.getPrefix
  guard (p.getId == c ++ `spec && t.getId.getPrefix == c ++ `State)
  return Lean.mkIdent (t.getId.replacePrefix (c ++ `State) .anonymous)

/-- Reports show the statement in the form in which it was written. -/
@[app_unexpander Hence.Core.Spec.NoArbitrage] def NoArbitrage.short : Lean.PrettyPrinter.Unexpander
  | `($_ $p:ident [$ts:ident,*]) => do
    let some fields := ts.getElems.mapM (field? p) | throw ()
    `(NoArbitrage $(Lean.mkIdent p.getId.getPrefix) $fields*)
  | _ => throw ()

/-- If all others only call `deposit`, fewer than `few` times, a group never has more of the token than before. So nobody can
    make a deposit of somebody else worth less and keep the difference. -/
@[pp_nodot] def NoInflation (p : Core.Spec) [OneCallAtATime p] [M : Model p] (asset : M.State → Address) (deposit : String) (few : Nat) : Prop :=
  ∀ h : Life p, ∀ G : Group, (∀ c ∈ h.others G, c.method = deposit) → (h.others G).length < few → h.gain G (asset h.now) ≤ 0

/-- `NoInflation Vault asset deposit (10^6)`: the token, or `ether`, the method for deposits, and how many of them the others make. -/
syntax (name := noInflation) "NoInflation " ident ppSpace colGt ident ppSpace colGt ident ppSpace colGt term:max : term
macro_rules (kind := noInflation)
  | `(NoInflation $c $t $d $n) => do
    let token ← if t.getId == `ether then `(fun _ => Hence.Core.Spec.ether) else `($(Lean.mkIdentFrom t (c.getId ++ `State ++ t.getId)))
    `(Hence.Core.Spec.NoInflation $(Lean.mkIdentFrom c (c.getId ++ `spec)) $token $(Lean.quote (d.getId.toString)) $n)

@[app_unexpander Hence.Core.Spec.NoInflation] def NoInflation.short : Lean.PrettyPrinter.Unexpander
  | `($_ $p:ident $a $d:str $n) => do
    let token ← match a with
      | `($t:ident) => match field? p t with | some t => pure t | none => throw ()
      | `(fun $_ => $e:ident) => if e.getId.getString! == "ether" then pure (Lean.mkIdent `ether) else throw ()
      | _ => throw ()
    let n ← match n with
      | `($k:num) => `($k)
      | `(($k)) => `(($k))
      | _ => `(($n))
    `(NoInflation $(Lean.mkIdent p.getId.getPrefix) $token $(Lean.mkIdent (.mkSimple d.getString)) $n)
  | _ => throw ()

end Hence.Core.Spec
