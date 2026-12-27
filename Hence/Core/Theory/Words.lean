import Hence.Core.Theory.Alone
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
abbrev ether : Address := 0

/-- The call was made by one of these accounts. -/
abbrev Call.by (c : Call) (G : Group) : Prop := c.ctx.sender ∈ G
/-- This call and all that others called while it was waiting, in the order in which they ended. -/
def Call.all (c : Call) : List Entered := c.inside ++ [c.toEntered]

/-- The other contract has done what it was asked for. A token can also answer `false` instead of a failure, and then nothing has moved. -/
def Reply.confirms : Reply → Bool
  | .failed _ => false
  | .returned [] => true
  | .returned (v :: _) => v != 0

/-- What one call to a token moves to the group, less what it moves away from it, if the token has confirmed it. Ether can go along
    with any call.

    This believes the token. It counts too much if a token takes a fee, or confirms a transfer that it has not made. Where the source
    declares no result, a call that does not fail counts as confirmed, and an answer `false` is not seen. -/
@[takes_for_granted "tokens are honest: a transfer that a token confirms moves exactly its amount, without a fee. A call confirms it if it neither fails nor answers false. An answer that the source does not declare is not seen. Only transfers that the contract asks for count, not what people move at the token themselves. Nobody has code at the address 0"]
def Request.gain (G : Group) (token : Address) : Request × Reply → Int
  | (.call a v sig args _,r) => (if token = ether ∧ a ∈ G then (v : Int) else 0) + if a = token ∧ r.confirms then match sig.name, args with
    | "transfer", [to,n] => if to ∈ G then n else 0
    | "transferFrom", [a,b,n] => (if b ∈ G then (n : Int) else 0) - if a ∈ G then n else 0
    | _, _ => 0 else 0
  | (.send to n _,_) => if token = ether ∧ to ∈ G then n else 0
  -- The new contract gets the ether, and only the reply says where it is. Whoever counts it in the group has gained.
  | (.create _ _ _ n,.returned [a]) => if token = ether ∧ a ∈ G then n else 0
  | (.create ..,_) => 0
/-- What the group gets in a call by the caller in `c` with these calls to others and their answers, less what it pays. -/
def moved (G : Group) (token : Address) (c : Ctx) (asked : List (Request × Reply)) : Int :=
  (asked.map (Request.gain G token)).sum - if token = ether ∧ c.sender ∈ G then c.value else 0
/-- What the group gets in one entry, without what others did meanwhile. -/
def Entered.gain (G : Group) (token : Address) (c : Entered) : Int := moved G token c.ctx (c.acts.map (·.said))
/-- What the group gets in a call and in all that others called while it was waiting, less what it pays there. -/
def Call.gain (G : Group) (token : Address) (c : Call) : Int := (c.all.map (Entered.gain G token)).sum
/-- What the group has received in these calls minus what it has paid. -/
def gain (G : Group) (token : Address) (cs : List Call) : Int := (cs.map (Call.gain G token)).sum

variable {p : Core.Spec}
/-- The group as seen by a contract, which is never a member itself. So no statement has to exclude it. -/
def Life.outside (h : Life p) (G : Group) : Group := G.filter (· ≠ h.me)
/-- What a caller, or the creator, pays with the call itself. -/
def paidIn (G : Group) (token : Address) (c : Ctx) : Int := ((if token = ether ∧ c.sender ∈ G then c.value else 0 : Nat) : Int)
/-- What the group has gained over the whole life, also in calls inside another one. It begins with what the creator has paid in, if the
    creator is one of them. -/
def Life.gain (h : Life p) (G : Group) (token : Address) : Int :=
  Spec.gain (h.outside G) token h.calls - paidIn (h.outside G) token h.creator
/-- What the group has gained in the calls after the first `n`. -/
def Life.gainAfter (h : Life p) (n : Nat) (G : Group) (token : Address) : Int := Spec.gain (h.outside G) token (h.calls.drop n)
/-- All entries, those after the first `n` calls. A call that came in while another one was waiting is an entry too. -/
def Life.entries (h : Life p) (n : Nat := 0) : List Entered := (h.calls.drop n).flatMap Call.all
/-- The entries of everybody else, and those after the first `n` calls. A call of the contract to itself is none of them: it belongs to the
    call that has asked for it. -/
def Life.others (h : Life p) (G : Group) (n : Nat := 0) : List Entered :=
  (h.entries n).filter fun c => c.ctx.sender ∉ h.outside G ∧ c.ctx.sender ≠ h.me

/-! ### Contracts that let nobody in while they wait

There nothing stands inside a call. The proofs about such contracts use the words in this shorter form. -/

/-- `gain` without the calls inside. -/
def gainAlone (G : Group) (token : Address) (cs : List Call) : Int := (cs.map fun c => c.toEntered.gain G token).sum

/-- A restriction on a particular execution. Contracts with a lock discharge it for every execution. -/
@[takes_for_granted "nobody calls the contract while it waits for another contract to answer, not even the contract itself. This assumption restricts the histories covered by the proof"]
def Life.uninterrupted (trace : Life p) : Prop :=
  ∀ entry ∈ trace.calls, entry.inside = []

theorem Life.serial [OneCallAtATime p] (trace : Life p) : trace.uninterrupted :=
  trace.run.inside_nil

theorem Life.nobody_inside_of (h : Life p) (serialRun : h.uninterrupted) : ∀ c ∈ h.calls, c.all = [c.toEntered] := fun c m => by
  simp [Call.all,serialRun c m]

theorem gain_of_alone {G : Group} {token : Address} : ∀ {cs : List Call}, (∀ c ∈ cs, c.all = [c.toEntered]) → gain G token cs = gainAlone G token cs
  | [], _ => rfl
  | c :: cs, h => by
    have ih := gain_of_alone (G := G) (token := token) fun d m => h d (List.mem_cons_of_mem c m)
    simp only [gain,gainAlone] at ih ⊢
    simp [Call.gain,h c List.mem_cons_self,ih]

theorem Life.gain_alone_of (h : Life p) (serialRun : h.uninterrupted) (G : Group) (token : Address) :
    h.gain G token = gainAlone (h.outside G) token h.calls - paidIn (h.outside G) token h.creator := by
  unfold Life.gain; rw [gain_of_alone (h.nobody_inside_of serialRun)]
theorem paidIn_nonneg {G : Group} {token : Address} {c : Ctx} : 0 ≤ paidIn G token c := Int.natCast_nonneg _
/-- Tokens don't go along with a call. -/
theorem paidIn_token {G : Group} {token : Address} (some_ : token ≠ ether) {c : Ctx} : paidIn G token c = 0 := by simp [paidIn,some_]
/-- A constructor that is not payable gets nothing. -/
theorem Life.paid_nothing (h : Life p) (free : p.creation.payable = false) (G : Group) (token : Address) : paidIn G token h.creator = 0 := by
  have none_ : h.creator.value = 0 := Classical.byContradiction fun paid => by
    have goes := h.born.goes
    simp only [Core.Spec.create,Method.flow,free,ne_eq,paid,not_false_eq_true,and_self,ite_true] at goes
    split at goes <;> exact goes.elim
  simp [paidIn,none_]
theorem Life.gainAfter_alone_of (h : Life p) (serialRun : h.uninterrupted) (n : Nat) (G : Group) (token : Address) :
    h.gainAfter n G token = gainAlone (h.outside G) token (h.calls.drop n) :=
  gain_of_alone fun c m => h.nobody_inside_of serialRun c (List.mem_of_mem_drop m)

theorem Life.entries_alone_of (h : Life p) (serialRun : h.uninterrupted) (n : Nat) : h.entries n = (h.calls.drop n).map (·.toEntered) := by
  have : ∀ cs : List Call, (∀ c ∈ cs, c.all = [c.toEntered]) → cs.flatMap Call.all = cs.map (·.toEntered) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih => intro a; simp [a c List.mem_cons_self,ih fun d m => a d (List.mem_cons_of_mem c m)]
  exact this _ fun c m => h.nobody_inside_of serialRun c (List.mem_of_mem_drop m)

theorem Life.others_alone_of (h : Life p) (serialRun : h.uninterrupted) (G : Group) (n : Nat) :
    h.others G n = ((h.calls.drop n).filter fun c => c.ctx.sender ∉ h.outside G).map (·.toEntered) := by
  simp only [Life.others,h.entries_alone_of serialRun,List.filter_map]
  refine congrArg _ (List.filter_congr fun c m => ?_)
  obtain ⟨_,fits⟩ := h.run.fits c (List.mem_of_mem_drop m)
  exact decide_eq_decide.mpr ⟨And.left,fun out => ⟨out,fits.stranger⟩⟩

theorem Life.nobody_inside [OneCallAtATime p] (h : Life p) : ∀ c ∈ h.calls, c.all = [c.toEntered] :=
  h.nobody_inside_of h.serial

theorem Life.gain_alone [OneCallAtATime p] (h : Life p) (G : Group) (token : Address) :
    h.gain G token = gainAlone (h.outside G) token h.calls - paidIn (h.outside G) token h.creator :=
  h.gain_alone_of h.serial G token

theorem Life.entries_alone [OneCallAtATime p] (h : Life p) (n : Nat) : h.entries n = (h.calls.drop n).map (·.toEntered) :=
  h.entries_alone_of h.serial n

theorem Life.gainAfter_alone [OneCallAtATime p] (h : Life p) (n : Nat) (G : Group) (token : Address) :
    h.gainAfter n G token = gainAlone (h.outside G) token (h.calls.drop n) :=
  h.gainAfter_alone_of h.serial n G token

theorem Life.others_alone [OneCallAtATime p] (h : Life p) (G : Group) (n : Nat) :
    h.others G n = ((h.calls.drop n).filter fun c => c.ctx.sender ∉ h.outside G).map (·.toEntered) :=
  h.others_alone_of h.serial G n

/-- One call as a step of the import. -/
theorem Call.Fits.step [M : Model p] {me : Nat} {s : State} {c : Call} (h : c.Fits p me s) (valid : Valid p s) :
    Valid p c.result.state ∧ M.Step (M.view s) c.ctx c.method (c.acts.map (Act.seen M.view)) (M.view c.result.state) := by
  have fair : Fair p c.acts := fun x m t l v => (h.goes.others (M := M) x m t l v).1
  exact ⟨(enter_far M.closed valid fair h.goes.goes).1.2,M.stepped valid fair h.goes.goes⟩
/-- Each callback window preserves the observable state. This alone does not rule out nested calls. -/
def Quiet {α : Type} (requests : List (Asked α)) : Prop :=
  ∀ request ∈ requests, ∀ endpoints, request.between = some endpoints → endpoints.1 = endpoints.2

/-- Evidence used by the induction over calls shared by several contracts. -/
structure Called {α : Type} (address : Nat) (ctx : Ctx) (requests : List (Asked α)) : Prop where
  real : ctx.Real
  self : ctx.self = address
  stranger : ctx.sender ≠ address
  quiet : Quiet requests

private theorem Succeeds.project {address time : Nat} {f : Flow} {steps : List Act} {children : List Entered}
    {out : Outcome} (run : Succeeds p address time f steps children out) {α : Type} (observe : State → α) :
    children = [] → Quiet (steps.map (Act.seen observe)) := by
  induction run using Succeeds.rec (motive_1 := fun _ _ _ _ _ _ => True) with
  | none | call => trivial
  | done => simp [Quiet]
  | shut _ _ _ next =>
    intro empty
    simpa [Quiet, Act.seen] using next empty
  | window _ nested _ _ next =>
    intro empty
    obtain ⟨here, later⟩ := List.append_eq_nil_iff.mp empty
    cases nested with
    | none => simpa [Quiet, Act.seen] using next later
    | call => simp at here

theorem Call.Fits.windows [M : Model p] {addr initial entry} (exec : Call.Fits p addr initial entry) :
    entry.inside = [] → Quiet (entry.acts.map (Act.seen M.view)) :=
  exec.goes.project M.view

/-- The same call with its arguments and results. -/
theorem Call.Fits.answers [M : Model p] {me : Nat} {s : State} {c : Call} (h : c.Fits p me s) (valid : Valid p s) :
    M.Answers (M.view s) c.ctx c.method c.input.args (c.acts.map (Act.seen M.view)) (M.view c.result.state) c.result.values :=
  M.answered valid (fun x m t l v => (h.goes.others (M := M) x m t l v).1) h.goes.goes
theorem Call.requests {M : Model p} (c : Call) : (c.acts.map (Act.seen M.view)).map (·.said) = c.acts.map (·.said) := by
  simp [Act.seen]

theorem Life.not_member (h : Life p) (G : Group) : h.me ∉ h.outside G := by simp [Life.outside]

/-- If a group acts alone from some moment on and has lost none of these tokens since then, it has won none of them.
    `tokens` are the fields that hold their addresses. -/
@[pp_nodot] def NoArbitrage (p : Core.Spec) [M : Model p] (tokens : List (M.State → Address)) : Prop :=
  ∀ h : Life p, ∀ n : Nat, ∀ G : Group, h.others G n = [] →
    (∀ t ∈ tokens, 0 ≤ h.gainAfter n G (t h.now)) → ∀ t ∈ tokens, h.gainAfter n G (t h.now) ≤ 0

/-- The state after the first `n` calls. -/
def Life.after [M : Model p] (h : Life p) (n : Nat) : M.State := M.view (((h.calls.take n).getLast?.map (·.result.state)).getD h.first.state)

/-- The same if the group uses only these methods, and `begins` is true of the state in which it starts. -/
@[pp_nodot] def NoArbitrageBy (p : Core.Spec) [M : Model p] (tokens : List (M.State → Address)) (methods : List String)
    (begins : M.State → Prop) : Prop :=
  ∀ h : Life p, ∀ n : Nat, ∀ G : Group, h.others G n = [] → (∀ c ∈ h.entries n, c.method ∈ methods) → begins (h.after n) →
    (∀ t ∈ tokens, 0 ≤ h.gainAfter n G (t h.now)) → ∀ t ∈ tokens, h.gainAfter n G (t h.now) ≤ 0

syntax tokenOf := ident <|> ("(" ident num ")")
/-- `NoArbitrage Pool first second`, with the names of the source, and `(token 0)` for an entry of a table.
    `NoArbitrage Pool first second using swap, back if fun s => s.fee = 0` is about these methods only, and about groups that begin
    in such a state. -/
syntax (name := noArbitrage) "NoArbitrage " ident (ppSpace colGt tokenOf)+ (" using " ident,+ (" if " term)?)? : term
macro_rules (kind := noArbitrage)
  | `(NoArbitrage $c $ts* $[using $ms,* $[if $b]?]?) => do
    let field (t : Lean.Ident) := Lean.mkIdentFrom t (c.getId ++ `State ++ t.getId)
    let fs ← ts.mapM fun t => match t with
      | `(tokenOf| $t:ident) => `($(field t))
      | `(tokenOf| ($t:ident $n:num)) => `(fun s => $(field t) s $n)
      | _ => Lean.Macro.throwUnsupported
    let spec := Lean.mkIdentFrom c (c.getId ++ `spec)
    match ms with
    | none => `(Hence.Core.Spec.NoArbitrage $spec [$fs,*])
    | some ms =>
      let names := ms.getElems.map fun m => (Lean.quote m.getId.toString : Lean.Term)
      let b ← match b with
        | some (some b) => `(($b : $(Lean.mkIdentFrom c (c.getId ++ `State)) → Prop))
        | _ => `(fun _ => True)
      `(Hence.Core.Spec.NoArbitrageBy $spec [$fs,*] [$names,*] $b)

/-- The name of a field as a statement writes it, if it is one of this contract. -/
def field? (p t : Lean.Ident) : Option Lean.Ident := do
  let c := p.getId.getPrefix
  guard (p.getId == c ++ `spec && t.getId.getPrefix == c ++ `State)
  return Lean.mkIdent (t.getId.replacePrefix (c ++ `State) .anonymous)

/-- Reports show the statement in the form in which it was written. -/
@[app_unexpander Hence.Core.Spec.NoArbitrage] def NoArbitrage.short : Lean.PrettyPrinter.Unexpander
  | `($_ $p:ident [$ts:ident,*]) => do
    let some fields := ts.getElems.mapM (field? p) | throw ()
    let fields ← fields.mapM fun t => `(tokenOf| $t:ident)
    `(NoArbitrage $(Lean.mkIdent p.getId.getPrefix) $fields*)
  | _ => throw ()
@[app_unexpander Hence.Core.Spec.NoArbitrageBy] def NoArbitrageBy.short : Lean.PrettyPrinter.Unexpander
  | `($_ $p:ident [$ts,*] [$ms:str,*] $b) => do
    let fields ← ts.getElems.mapM fun t => match t with
      | `($t:ident) => match field? p t with | some t => `(tokenOf| $t:ident) | none => throw ()
      | `(fun $_ => $s:ident $n:num) => `(tokenOf| ($(Lean.mkIdent (.mkSimple s.getId.getString!)) $n))
      | `(fun $_ => $f:ident $_ $n:num) => match field? p f with | some t => `(tokenOf| ($t $n)) | none => throw ()
      | _ => throw ()
    let names := ms.getElems.map fun m => Lean.mkIdent (.mkSimple m.getString)
    let c := Lean.mkIdent p.getId.getPrefix
    match b with
    | `(fun $_ => True) => `(NoArbitrage $c $fields* using $names,*)
    | _ => `(NoArbitrage $c $fields* using $names,* if $b)
  | _ => throw ()

/-- If all others only call `deposit`, fewer than `few` times, a group never has more of the token than before. So nobody can
    make a deposit of somebody else worth less and keep the difference. -/
@[pp_nodot] def NoInflation (p : Core.Spec) [M : Model p] (asset : M.State → Address) (deposit : String) (few : Nat) : Prop :=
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
