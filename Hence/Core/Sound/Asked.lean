import Hence.Core.Sound.Founded
import Hence.Core.Sound.Agree
import Hence.Core.Sound.Ages

/-! One transaction in which the contract asks a library and gets an answer.

`Open.Guarantee` says nothing about a contract whose libraries are missing. If they could never be there,
the guarantee would be empty. The example is a history of the kind that it speaks about: the contract is created,
somebody has put the libraries at their addresses, and a method asks one of them and succeeds. It is run on the machine
of the certificate with the real Keccak function. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

def LibraryAt.place (L : LibraryAt) : Address := Fin.ofNat _ L.address

namespace Package
variable (P : Package)

/-- The libraries stand at their addresses, with empty storage. The contract is as `j` left it, and no other account
has code. -/
def stocked (j : State) : State :=
  let at_ := fun a => P.libraries.find? (·.place = a)
  {j with ledger := {j.ledger with
    code := fun a => match at_ a with | some L => L.runtime | none => if a = Sample.place then j.ledger.code a else []
    state := {j.ledger.state with
      current := fun a k => if (at_ a).isSome then 0 else j.ledger.state.current a k
      transient := fun a k => if (at_ a).isSome then 0 else j.ledger.state.transient a k}}}

/-- A call with exactly the gas that the certificate asks for. -/
def question (x : Sample) (data : Bytes) : Frame := ⟨Sample.place,Sample.place,x.deployer,0,data,P.claim data,false⟩

/-- Computed: a call of a library that stands where the code expects it. -/
def helpful [Hash] (v : Talk) : Bool :=
  match P.library v, v.result with
  | some L, .called t _ => t.child.readOnly && decide (t.child.owner = L.place) && decide (t.entry.ledger.code L.place = L.runtime)
  | _, _ => false

/-- The contract can be created with these arguments. Then the call with this data succeeds, and it asks the
libraries. -/
structure Asked (init : Bytes) (need : Nat) (x : Sample) (data : Bytes) : Prop where
  founded : P.Founded init need x
  /-- The libraries stand neither at the address of the contract nor at one of a precompiled contract. -/
  apart : ∀ L ∈ P.libraries, L.address < 2^160 ∧ L.place ≠ Sample.place ∧ precompile L.place = false
  small : ∀ L ∈ P.libraries, L.runtime.length < modulus
  length : data.length < modulus
  gas : P.claim data < modulus
  asked : letI := Hash.keccak
    ∃ j a, birth (x.order P init need) (P.initcode init (x.order P init need)) = some (.created j) ∧
      (j.ledger.code Sample.place).length < modulus ∧
      LocalCreate.run (P.stocked j) (P.question x data) = some a ∧ a.exit.success = true ∧
      talks (P.claim data+1) (start (P.stocked j) (P.question x data)) ≠ [] ∧
      ∀ v ∈ talks (P.claim data+1) (start (P.stocked j) (P.question x data)), P.helpful v = true

/-- Computed: all of this. -/
def asks (init : Bytes) (need : Nat) (x : Sample) (data : Bytes) : Bool :=
  letI := Hash.keccak
  x.founds P init need && decide (data.length < modulus) && decide (P.claim data < modulus) &&
  P.libraries.all (fun L => decide (L.address < 2^160) && decide (L.place ≠ Sample.place) && !precompile L.place &&
    decide (L.runtime.length < modulus)) &&
  match birth (x.order P init need) (P.initcode init (x.order P init need)) with
  | some (.created j) =>
    let w := P.stocked j
    decide ((j.ledger.code Sample.place).length < modulus) &&
    match LocalCreate.run w (P.question x data) with
    | some a =>
      let vs := talks (P.claim data+1) (start w (P.question x data))
      a.exit.success && !vs.isEmpty && vs.all P.helpful
    | none => false
  | _ => false

theorem Asked.of_check {P : Package} {init : Bytes} {need : Nat} {x : Sample} {data : Bytes}
    (ok : P.asks init need x data = true) : P.Asked init need x data := by
  letI := Hash.keccak
  unfold asks at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨founds,data⟩,gas⟩,libs⟩,rest⟩ := ok
  refine ⟨.of_check founds,fun L m => ⟨(libs L m).1.1.1,(libs L m).1.1.2,(libs L m).1.2⟩,fun L m => (libs L m).2,data,gas,?_⟩
  · split at rest
    next j made =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
      obtain ⟨len,rest⟩ := rest
      split at rest
      next a ran =>
        simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true] at rest
        obtain ⟨⟨good,some_⟩,all⟩ := rest
        exact ⟨j,a,made,len,ran,good,some_,all⟩
      · cases rest
    · cases rest

end Package

namespace Open
section
variable [H : Hash] {P : Package} {cs : List Child} {C : Child} {asked : List Bytes} {j entry : State} {p q : Process}
  {t : Call} {a b : Outcome}

/-- The accounts of the libraries hold no words but zero. -/
private def Blank (P : Package) (j : State) : Prop :=
  ∀ L ∈ P.libraries, ∀ k, j.ledger.state.current L.place k = 0 ∧ j.ledger.state.transient L.place k = 0

omit H in
private theorem Blank.same {k : State} (h : Blank P j) (same : ∀ L ∈ P.libraries, (account L.place k).storage = (account L.place j).storage ∧
    (account L.place k).transient = (account L.place j).transient) : Blank P k := fun L m x =>
  ⟨(congrFun (same L m).1 x).trans (h L m x).1,(congrFun (same L m).2 x).trans (h L m x).2⟩

omit H in
private theorem library_mem {v : Talk} {L : LibraryAt} (h : P.library v = some L) : L ∈ P.libraries := List.mem_of_find?_eq_some h

/-- A run whose only calls ask libraries is a run in an open world, and the libraries served it. -/
private theorem follow {me : Address} (apart : ∀ L ∈ P.libraries, L.place ≠ me) (n : Nat) : ∀ {p : Process},
    LocalCreate.drive entry n p = some a → (∀ v ∈ talks n p, P.helpful v = true) → p.env.owner = me → Blank P p.journal →
    Fit p → Sized p.journal → (∀ b ∈ (followCreate entry n p).asked H, b ∈ asked) →
    Own cs asked entry [(me,C)] p [] (talks n p) true a [(me,C)] ∧ P.Served (talks n p) := by
  induction n with
  | zero => intro _ done; contradiction
  | succ n ih =>
    intro p done good own blank fit sized known
    rw [LocalCreate.drive] at done
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    cases act : LocalCreate.step p with
    | unsupported => rw [act] at done; contradiction
    | halt e left =>
      rw [act] at done; cases done
      rw [talks,act]
      exact ⟨.halt act,fun _ m => nomatch m⟩
    | next q =>
      rw [act] at done known
      rw [talks_next act] at good ⊢
      have made : ¬ Creates p := fun c => by
        have := good ⟨p,.created q⟩ (List.mem_append_left _ (by unfold note; rw [ite_eq_left c]; exact List.mem_singleton_self _))
        unfold Package.helpful at this
        split at this
        · next h => cases h
        · cases this
      have quiet : note p q = [] := by
        cases e : note p q with
        | nil => rfl
        | cons v vs =>
          have mem : v ∈ note p q := by rw [e]; exact List.mem_cons_self
          have := good v (List.mem_append_left _ mem)
          unfold Package.helpful at this
          split at this
          · next h => exact absurd h (note_plain mem)
          · cases this
      have keeps := fun (L : LibraryAt) (m : L ∈ P.libraries) => foreign_next (me := L.place) (p := p) (q := q) (by rw [own]; exact (apart L m).symm) (step_plain made ▸ act)
      have ⟨run,served⟩ := ih done (fun v m => good v (List.mem_append_right _ m)) ((top_stays act).1.trans own)
        (blank.same fun L m => ⟨congrArg Account.storage (keeps L m).1,congrArg Account.transient (keeps L m).1⟩)
        (top_fit fit act) (top_sized act sized) (fun b m => known b (List.mem_append_right _ m))
      refine ⟨.next act (fun b m => known b (List.mem_append_left _ m)) run,?_⟩
      rw [quiet]; exact served
    | enter t =>
      rw [act] at done known
      dsimp only at done known
      rw [Game.asked_bind,runGame_eval] at known
      have go := top_enter act
      cases ran : Execution.run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done known
        rw [talks,act] at good ⊢
        dsimp only at good ⊢
        rw [ran] at good ⊢
        dsimp only at good ⊢
        have here := good _ List.mem_cons_self
        unfold Package.helpful at here
        split at here
        next L t' b' found same =>
          cases same
          simp only [Bool.and_eq_true,decide_eq_true_eq] at here
          obtain ⟨⟨ro,at_⟩,code⟩ := here
          have mem := library_mem found
          have sub : ∀ x ∈ hashed t.entry (start t.entry t.child), x ∈ asked := fun x m =>
            known x (List.mem_append_right _ (List.mem_append_left _ (by
              unfold runGame; rw [ite_eq_right (by rw [run_native ran]; nofun)]; exact m)))
          have ⟨_,inner⟩ := Runs.of_eval _ (Nat.lt_succ_self _) (run_eval ran) sub
          have sized' := enter_sized go sized
          have fin := inner.ending (fit.enter go).start sized'
          have still : b.pending.ledger = t.entry.ledger := by
            cases ok : b.exit.success
            · rw [fin.bad ok]
            · exact inner.still ro ok
          have small : Sized b.pending := fun x => by rw [still]; exact sized' x
          have steps : Steps cs asked t.child.readOnly ⟨t.entry,[(me,C)]⟩ [] ⟨b.pending,[(me,C)]⟩ :=
            .drift (.same (fun c D _ => by unfold account blockTime; rw [still]) (by unfold blockTime; rw [still])
              (Nat.le_of_eq (by rw [still])) (by
                cases ok : b.exit.success
                · rw [fin.bad ok]; exact .refl _
                · exact (fin.good ok).1.warm) small) (.done _)
          have child : Called cs asked [(me,C)] t.entry t.child [] b [(me,C)] :=
            .others (fun D m => by
              cases List.mem_singleton.mp m
              exact apart L mem at_.symm) steps
              (by cases ok : b.exit.success
                  · rw [fin.bad ok]; rfl
                  · rfl) fin.gas fin.size
          have settled : (settle ⟨t.entry,[(me,C)]⟩ [(me,C)] b).ours = [(me,C)] := by unfold settle; split <;> rfl
          have blank' : Blank P t.entry := blank.same fun L m => by
            have ⟨_,_,_,v,e⟩ := foreign_enter (me := L.place) (by rw [own]; exact (apart L m).symm) go
            rw [e]; exact ⟨rfl,rfl⟩
          have after : Blank P (resume t b).journal := by
            have shape : (resume t b).journal.ledger = (if b.exit.success then b.pending else t.suspended.journal).ledger := rfl
            intro M m x
            rw [shape]
            split
            · rw [still]; exact blank' M m x
            · have ⟨_,_,same,_⟩ := foreign_enter (me := M.place) (by rw [own]; exact (apart M m).symm) go
              exact blank.same (k := t.suspended.journal) (fun N mN => by
                have ⟨_,_,same,_⟩ := foreign_enter (me := N.place) (by rw [own]; exact (apart N mN).symm) go
                rw [same]; exact ⟨rfl,rfl⟩) M m x
          have ⟨run,served⟩ := ih done (fun v m => good v (List.mem_cons_of_mem _ m))
            ((enter_stays (b := b) go).1.trans own) after (fit.resume go ran) (resume_sized go sized small)
            (fun x m => known x (List.mem_append_right _ (List.mem_append_right _ m)))
          refine ⟨.call act child (by rw [settled]; exact run),?_⟩
          refine List.forall_mem_cons.mpr ⟨fun M h u c e => ?_,served⟩
          cases e
          cases found.symm.trans h
          exact .inl ⟨code,fun x _ => by rw [show t.entry.ledger.state.current (Fin.ofNat _ L.address) x = 0 from (blank' L mem x).1]; decide,
            fun x _ => by rw [show t.entry.ledger.state.transient (Fin.ofNat _ L.address) x = 0 from (blank' L mem x).2]; decide,ran⟩
        · cases here

end
end Open

/-- A history that contains the call. The contract alone is a closed group in it, so the guarantee applies. -/
theorem Package.Asked.history {C : Child} {cs : List Child} {x : Sample} {data : Bytes} (mem : C ∈ cs)
    (h : C.package.Asked C.init C.need x data) (ticks : ∀ D ∈ cs, D.package.Ticks (blockTime x.world)) :
    letI := Hash.keccak
    ∃ asked l w, Open.History cs asked ⟨x.world,[]⟩ l w ∧ Open.Closed asked l (fun a D => a = Sample.place ∧ D = C) ∧
      ∃ v, .visit v ∈ l ∧ v.contract = C ∧ v.frame = C.package.question x data ∧ v.result.exit.success = true ∧
        ∃ u ∈ v.talks, (C.package.library u).isSome = true := by
  letI := Hash.keccak
  obtain ⟨j,a,made,len,ran,success,some_,good⟩ := h.asked
  let o := x.order C.package C.init C.need
  let k := C.package.stocked j
  let f := C.package.question x data
  let asked := (birthGame o (C.package.initcode C.init o)).asked Hash.keccak ++ (factoryGame k f).asked Hash.keccak
  obtain ⟨time,ether⟩ := birth_after h.founded.lawful made
  have none_ : C.package.libraries.find? (fun (L : LibraryAt) => L.place = Sample.place) = none :=
    List.find?_eq_none.mpr fun L m => by simpa using (h.apart L m).2.1
  have native : ¬ precompile f.codeAt = true := by change ¬ precompile Sample.place = true; decide
  have sized : Open.Sized k := fun c => by
    change (match C.package.libraries.find? (fun (L : LibraryAt) => L.place = c) with
      | some L => L.runtime | none => if c = Sample.place then j.ledger.code c else []).length < _
    split
    next L found => exact h.small L (List.mem_of_find?_eq_some found)
    · split
      next here => rw [here]; exact len
      · decide
  have enough : supply k.ledger.balance < modulus := by
    change supply j.ledger.balance < _; rw [ether]; exact h.founded.lawful.ether
  have sane : Sane k f := ⟨enough,h.gas,by change 0 < modulus; decide,h.length⟩
  have blank : Open.Blank C.package k := fun L m y => by
    have : (C.package.libraries.find? (fun (M : LibraryAt) => M.place = L.place)).isSome = true := List.find?_isSome.mpr ⟨L,m,by simp⟩
    change (if _ then _ else _) = _ ∧ (if _ then _ else _) = _
    rw [ite_eq_left this,ite_eq_left this]; exact ⟨rfl,rfl⟩
  rw [LocalCreate.run,ite_eq_right native] at ran
  have ⟨run,served⟩ := Open.follow (cs := cs) (C := C) (asked := asked) (me := Sample.place) (fun L m => (h.apart L m).2.1) _ ran good rfl
    blank sane.start sized (fun b m => List.mem_append_right _ (by unfold factoryGame; rw [ite_eq_right native]; exact m))
  let v : Open.Visit := ⟨C,k,[(Sample.place,C)],f,talks (C.package.claim data+1) (start k f),true,a⟩
  have first : Open.Steps cs asked false ⟨x.world,[]⟩ [.birth C o (birth o (C.package.initcode C.init o))] ⟨j,[(Sample.place,C)]⟩ :=
    .create ⟨mem,rfl,⟨nofun,rfl,Nat.le_refl _,⟨fun _ h => h,fun _ _ h => h⟩,fun _ => by change (0 : Nat) < _; decide⟩,h.founded.lawful,h.founded.args⟩
      (fun _ m => List.mem_append_left _ m)
      (by rw [show Open.founded o C [] (birth o (C.package.initcode C.init o)) = ⟨j,[(Sample.place,C)]⟩ by rw [made]; rfl]; exact .done _)
  have second : Open.Steps cs asked false ⟨k,[(Sample.place,C)]⟩ ([.visit v] ++ []) (Open.settle ⟨k,[(Sample.place,C)]⟩ [(Sample.place,C)] a) :=
    .enter ⟨List.mem_singleton_self _,rfl,nofun,fun c D m => by
        change _ = Account.credit _ (if c = Sample.place then 0 else 0); rw [ite_self]; rfl,
      rfl,Nat.le_refl _,.refl _,sized,sane⟩
      (.ours (l := []) (List.mem_singleton_self _) rfl run) (.done _)
  have opens : Open.Opens cs ⟨j,[(Sample.place,C)]⟩ k := by
    refine ⟨fun c D m => ?_,fun c D m => ?_,fun c D m => .inl ?_,enough,sized,fun D m => by
      change D.package.Ticks (blockTime j); rw [time]; exact ticks D m⟩ <;> cases List.mem_singleton.mp m
    · change (match C.package.libraries.find? (fun (L : LibraryAt) => L.place = Sample.place) with
        | some L => L.runtime | none => if Sample.place = Sample.place then j.ledger.code Sample.place else []) = _
      rw [none_]; exact ite_eq_left rfl
    all_goals
      funext y
      change (if (C.package.libraries.find? (fun (L : LibraryAt) => L.place = Sample.place)).isSome then _ else _) = _
      rw [none_]; rfl
  refine ⟨asked,_,_,.next ⟨nofun,nofun,nofun,h.founded.lawful.ether,fun _ => by change (0 : Nat) < _; decide,ticks⟩ first
    (.next opens second (.done _)),?_,v,by simp,rfl,rfl,success,?_⟩
  · intro u m _
    have : u = v := by simpa using m
    subst this
    refine ⟨fun φ _ => ?_,served⟩
    have silent : C.package.foreign v.talks = [] := List.filter_eq_nil_iff.mpr fun u m => by
      have := good u m
      unfold Package.helpful at this
      split at this
      next found _ => rw [found]; nofun
      · cases this
    change Package.Honest _ _ _ _ _ (C.package.foreign v.talks)
    rw [silent]; exact .nil _
  · obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ some_
    refine ⟨u,m,?_⟩
    have := good u m
    unfold Package.helpful at this
    split at this
    next found _ => rw [found]; rfl
    · cases this

end Hence.Core
