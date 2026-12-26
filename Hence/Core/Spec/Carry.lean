import Hence.Core.Spec.History
import Hence.Core.Spec.Prove
import Hence.Core.Certify

/-!
The last step to the deployed contract: a verified package and proved
properties of the same specification become one theorem.
-/
namespace Hence.Core
open EVM (Bytes Hash)
open World hiding Bytes
open World.Execution Storage Sound

/-- What a property says about a contract in the state `s`. `Chain` holds every single change since
    its creation, with those of calls that arrive during another one. -/
def Package.Shows (P : Package) (cs : List Spec.Claim) (me : Address) (s : Spec.State) : Prop :=
  (Spec.Valid P.spec s ∧ Spec.Claimed cs s) ∧ ∃ (now : Nat) (c : Spec.Ctx) (args : List Nat) (r : Spec.Outcome),
    Genuine me now c ∧ (P.spec.create c args).Permits [] (.success r) ∧ Spec.Chain P.spec cs r.state s

/-- The claims also hold in the states that a method shows at its calls. -/
theorem Spec.Fulfils.shown {P : Package} {cs : List Spec.Claim} {me : Address} (h : P.spec.Fulfils cs)
    (free : P.spec.assumes = []) {now : Nat} {f : Spec.Flow} {s t : Spec.State} {entry : String}
    (shown : P.AtCall me now f t) (open_ : f.Free) (keeps : f.Keeps (fun s => Spec.Valid P.spec s ∧ Spec.Claimed cs s)
      (Spec.Kept cs entry) s) (good : Spec.Valid P.spec s ∧ Spec.Claimed cs s) : Spec.Chain P.spec cs s t := by
  induction shown generalizing s with
  | here => exact .link (keeps.2.1.link keeps.1) (.refl _)
  | shut s' a _ ih => exact ih (open_.2 s' a) (keeps s' a (open_.1 a)) good
  | window during a _ ih =>
    have meanwhile := h.moves free during keeps.1
    have back := meanwhile.good keeps.1
    exact .link (keeps.2.1.link keeps.1) (meanwhile.trans (ih (open_.2 _ a) (keeps.2.2 _ a back (open_.1 a)) back))

/-- The specification alone allows no other states. -/
theorem Spec.Fulfils.reached {P : Package} {cs : List Spec.Claim} {me : Address} {s : Spec.State}
    (h : P.spec.Fulfils cs) (free : P.spec.assumes = []) (past : Open.Reached P me s) : P.Shows cs me s := by
  induction past with
  | @born now c args r real _ flow =>
    have keeps := h.starts c args real.real
    have ⟨g,e,same⟩ := flow
    have nothing : ∀ f : Spec.Flow, f.after [] = some f := fun f => by cases f <;> rfl
    rw [nothing] at e
    rw [Option.some.inj e,same] at keeps
    exact ⟨keeps.1,now,c,args,r,real,flow,.refl _⟩
  | later _ moves ih =>
    obtain ⟨good,now,c,args,r,real,flow,chain⟩ := ih
    have more := h.moves free moves good
    exact ⟨more.good good,now,c,args,r,real,flow,chain.trans more⟩
  | @during _ s _ x i _ _ real' shown ih =>
    obtain ⟨good,now,c,args,r,real,flow,chain⟩ := ih
    have more := h.shown free shown (Spec.enter_free free s x i) (h.lasts s x i real'.real good.1 good.2) good
    exact ⟨more.good good,now,c,args,r,real,flow,chain.trans more⟩

/-- The properties `xs` hold for the package: in every history without a collision of two hashed
    inputs, and `Open.Guarantee.likely` bounds how likely a collision is. The states are those that the
    storage represents, at the end of the history and at every entry that finds the contract at rest.
    The beginning of a history is a history, so the claims hold between any two transactions. An entry
    during a call of the contract finds a state in the middle of a method, of which nothing is said. An entry finds the
    account as it was before its own payment.
    A contract with certified callees has to belong to a closed group, as in `Open.Explained`. -/
structure Carried (source text : String) (P : Package) (init : Bytes) (need : Nat) (skip : List (List Nat))
    (others : List (String × Child)) (xs : List Spec.Property) : Prop where
  verified : VerifiedOpen source P init need skip others
  proved : Prove.Proved text xs
  same : ∀ x ∈ xs, x.spec = P.spec
  now : ∀ x ∈ xs, ∀ [H : Hash] (asked : List Bytes) (j : State) (log : List Open.Deed) (w : Open.Chain),
    let family := P.alone init need ++ others.map Prod.snd
    Open.History family asked ⟨j,[]⟩ log w → ¬ Collides H (Open.risk family) asked →
    ∀ G, Open.Closed asked log G → ∀ a C, (a,C) ∈ w.ours → G a C → C.package = P →
      ∃ s, P.At asked (account a w.state) (.idle s) ∧ P.Shows x.claims a s
  entered : ∀ x ∈ xs, ∀ [H : Hash] (asked : List Bytes) (j : State) (log : List Open.Deed) (w : Open.Chain),
    let family := P.alone init need ++ others.map Prod.snd
    Open.History family asked ⟨j,[]⟩ log w → ¬ Collides H (Open.risk family) asked →
    ∀ G, Open.Closed asked log G → ∀ v, .visit v ∈ log → G v.frame.owner v.contract → v.contract.package = P →
      ∃ φ, P.At asked (prior v.frame.owner v.world v.frame) φ ∧ ∀ s, φ = .idle s → P.Shows x.claims v.frame.owner s

/-- All contracts from a package without certified callees, assumptions and libraries are a closed group. -/
theorem Open.Closed.free [Hash] {asked : List Bytes} {log : List Open.Deed} {P : Package} (free : P.peers = [])
    (lawless : P.laws = []) (whole : P.libraries = []) : Open.Closed asked log fun _ C => C.package = P := by
  intro v _ same
  refine ⟨fun φ _ => ?_,.none (by rw [same]; exact whole) _⟩
  refine .always fun q r => ?_
  unfold Package.bound
  split
  · intro p look; rw [same,free] at look; cases look
  · intro m; rw [same,lawless] at m; cases m
  · trivial

theorem carry {source text : String} {P : Package} {init : Bytes} {need : Nat} {skip : List (List Nat)}
    {others : List (String × Child)} {xs : List Spec.Property} (verified : VerifiedOpen source P init need skip others)
    (proved : Prove.Proved text xs) (test : (P.spec.assumes.isEmpty && xs.all fun x => x.spec == P.spec) = true) :
    Carried source text P init need skip others xs := by
  simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,beq_iff_eq] at test
  have fulfils (x) (m : x ∈ xs) : P.spec.Fulfils x.claims := test.2 x m ▸ proved.holds x m
  refine ⟨verified,proved,test.2,fun x m _ asked j log w past safe G closed a C mem inside same => ?_,
    fun x m _ asked j log w past safe G closed v mem inside same => ?_⟩
  · obtain ⟨s,reached,at_⟩ := (verified.guarantee.created asked j log w past safe).now G closed a C mem inside
    subst same
    exact ⟨s,at_,(fulfils x m).reached test.1 reached⟩
  · obtain ⟨φ,at_,reached⟩ := ((verified.guarantee.created asked j log w past safe).visits G closed v mem inside).phase
    subst same
    exact ⟨φ,at_,fun s e => (fulfils x m).reached test.1 (reached s e)⟩

open Lean Meta Elab Command Term in
/-- `core_carried name : verified proved` states the properties for the bytecode. -/
elab "core_carried " name:ident " : " verified:ident proved:ident : command => do
  let full := (← getCurrNamespace) ++ name.getId
  liftTermElabM <| withDeclName full do
    let proof ← elabTerm (← `(carry $verified $proved (by native_decide))) none
    synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let type ← instantiateMVars (← inferType proof)
    if proof.hasMVar || type.hasMVar || proof.hasSorry then
      throwErrorAt name "the properties are not about this package"
    withOptions (Elab.async.set · false) do addDecl (.thmDecl {name := full, levelParams := [], type, value := proof})
    let (_,native,solved) ← Tactic.Trust.grounds full (again := true)
    logInfoAt name m!"hence-carried {(Json.mkObj (Tactic.Trust.json native solved)).compress}"

end Hence.Core
