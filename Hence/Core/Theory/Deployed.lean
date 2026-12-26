import Hence.Core.Theory.Run
import Hence.Core.Spec.History
import Hence.Core.Certify

/-!
From a theorem about a specification to the deployed contract. A certificate
says that every state of the contract is one that its specification reaches.
Here this becomes a life in the sense of `Run.lean`. So whatever is proved for
all lives holds for the contract, whatever other contracts do.
-/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

variable {P : Package} {me : Address} {now : Nat}

/-- What happens during a call, without the machine. -/
theorem Package.Moves.meanwhile {d : Doors} {s t : Spec.State} (h : P.Moves me now d s t) :
    Spec.Meanwhile P.spec me.val now d s t := by
  induction h using Package.Moves.rec (motive_2 := fun f r _ => ∃ acts, Spec.Succeeds P.spec me.val now f acts r) with
  | refl d s => exact .none d s
  | @step d s t r c i real flow rest ihf ihr =>
    obtain ⟨acts,goes⟩ := ihf
    exact .call c i real.real real.self real.time (by cases d <;> exact goes) ihr
  | done r => exact ⟨[],.done r⟩
  | shut s a _ ih => obtain ⟨acts,goes⟩ := ih; exact ⟨_,.shut s a goes⟩
  | window _ a _ ihm ihr => obtain ⟨acts,goes⟩ := ihr; exact ⟨_,.window a ihm goes⟩

theorem Package.Runs.succeeds {f : Spec.Flow} {r : Spec.Outcome} (h : P.Runs me now f r) :
    ∃ acts, Spec.Succeeds P.spec me.val now f acts r := by
  induction h using Package.Runs.rec (motive_1 := fun _ _ _ _ => True) with
  | refl | step => trivial
  | done r => exact ⟨[],.done r⟩
  | shut s a _ ih => obtain ⟨acts,goes⟩ := ih; exact ⟨_,.shut s a goes⟩
  | window during a _ _ ih => obtain ⟨acts,goes⟩ := ih; exact ⟨_,.window a during.meanwhile goes⟩

/-- The calls of one transaction are a run. -/
theorem Package.Moves.run {s t : Spec.State} (h : P.Moves me now none s t) :
    ∃ cs, Spec.Run P.spec me.val s cs t ∧ ∀ c ∈ cs, c.ctx.time = now := by
  generalize shut : (none : Doors) = d at h
  induction h using Package.Moves.rec (motive_2 := fun _ _ _ => True) with
  | refl d s => exact ⟨[],.nil s,nofun⟩
  | @step d s t r c i real flow rest _ ih =>
    subst shut
    obtain ⟨cs,run,same⟩ := ih rfl
    obtain ⟨acts,goes⟩ := flow.succeeds
    exact ⟨⟨c,i,acts,r⟩ :: cs,.cons ⟨real.real,real.self,real.time ▸ goes⟩ run,
      List.forall_mem_cons.mpr ⟨real.time,same⟩⟩
  | done | shut | window => trivial

theorem Spec.Born.of {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome} (real : Genuine me now c)
    (typed : Spec.accepts P.spec.creation.inputs args = true) (flow : (P.spec.create c args).Permits [] (.success r)) :
    Spec.Born P.spec me.val c args r := by
  refine ⟨real.real,real.self,typed,?_⟩
  obtain ⟨g,e,done⟩ := flow
  have nothing : ∀ f : Spec.Flow, f.after [] = some f := fun f => by cases f <;> rfl
  rw [nothing] at e
  rw [Option.some.inj e,done]
  exact rfl

/-- Every state that a certificate speaks about is the end of a life. -/
theorem Open.Reached.life {s : Spec.State} (h : Open.Reached P me s) :
    ∃ l : Spec.Life P.spec, l.me = me.val ∧ l.state = s := by
  induction h with
  | born real typed flow => exact ⟨⟨me.val,_,_,_,.of real typed flow,[],_,.nil _⟩,rfl,rfl⟩
  | later _ moves ih =>
    obtain ⟨l,same,rfl⟩ := ih
    obtain ⟨cs,run,_⟩ := moves.run
    exact ⟨⟨l.me,l.creator,l.args,l.first,l.born,l.calls ++ cs,_,l.run.append (same ▸ run)⟩,same,rfl⟩

/-- What `Φ` says about every life holds for every contract that was created from the package. In every
    history without a collision of two hashed inputs, its storage at the end represents the state of a
    life with `Φ`. The beginning of a history is a history, so this is true between any two transactions.
    A contract with certified callees has to belong to a closed group, as in `Open.Explained`. -/
def Package.Obeys (P : Package) (init : Bytes) (need : Nat) (others : List (String × Child))
    (Φ : Spec.Life P.spec → Prop) : Prop :=
  ∀ [H : Hash] (asked : List Bytes) (j : State) (log : List Open.Deed) (w : Open.Chain),
    let family := P.alone init need ++ others.map Prod.snd
    Open.History family asked ⟨j,[]⟩ log w → ¬ Collides H (Open.width family) asked →
    ∀ G, Open.Closed asked log G → ∀ a C, (a,C) ∈ w.ours → G a C → C.package = P →
      ∃ l : Spec.Life P.spec, l.me = a.val ∧ P.At asked (account a w.state) (.idle l.state) ∧ Φ l

/-- The way from a theorem about the specification to the bytecode. -/
theorem VerifiedOpen.obeys {source : String} {init : Bytes} {need : Nat} {skip : List (List Nat)}
    {others : List (String × Child)} (verified : VerifiedOpen source P init need skip others)
    {Φ : Spec.Life P.spec → Prop} (all : ∀ l, Φ l) : P.Obeys init need others Φ := by
  intro _ asked j log w _ past safe G closed a C mem inside same
  obtain ⟨s,reached,at_⟩ := (verified.guarantee.exact asked j log w past safe).now G closed a C mem inside
  subst same
  obtain ⟨l,me,rfl⟩ := reached.life
  exact ⟨l,me,at_,all l⟩

end Hence.Core
