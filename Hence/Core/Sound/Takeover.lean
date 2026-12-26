import Hence.Core.Sound.Leaving

/-! The call that upgrades, from its calldata to the state that the second version finds. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

namespace Sound

/-- The next code reads the same address in the call that it gets. -/
theorem handed_input {p : Core.Spec} {m : Spec.Method} {sig : String} {data : Bytes} (only : p.methods = [m])
    (name : m.canonical = sig) (inputs : m.inputs = [{name := "next", ty := .address, wire := .address}])
    (chosen : Selects data sig) (long : 36 ≤ data.length) (strict : p.decoding = {}) :
    Selects (handed data) sig ∧ Abi.input p (handed data) = .method sig [nextWord data] ∧ Abi.target p (handed data) = some m := by
  have size : (handed data).length = 36 := Exec.slice_length ..
  have cut : handed data = data.take 36 := Exec.slice_front long
  have four : EVM.read 4 (handed data) = EVM.read 4 data := Exec.read_slice data 0 4 |> fun h => by
    rw [cut,← Exec.read_take 4 (data.take 36),List.take_take]
    exact Exec.read_take 4 data
  have word : EVM.read 32 ((handed data).drop 4) = nextWord data := by
    rw [cut,List.drop_take]
    exact Exec.read_take 32 _
  have sel : Selects (handed data) sig := ⟨by omega,by rw [four]; exact chosen.2⟩
  refine ⟨sel,?_⟩
  have target : Abi.target p (handed data) = some m := by
    unfold Abi.target
    rw [ite_eq_right sel.1,only,List.find?_cons_of_pos (by simpa [name] using sel.2)]
  refine ⟨?_,target⟩
  rw [Abi.input_strict strict]
  rw [ite_eq_right (by rintro e; rw [e] at size; cases size),target]
  dsimp only
  have words : Abi.words m.inputs = 1 := by rw [inputs]; rfl
  have static : m.inputs.all Abi.Slot.static = true := by rw [inputs]; rfl
  rw [words,Abi.lies_static static,Abi.received_static static,
    ite_eq_right (by rw [size]; rintro (h | h); omega; cases h),name,address_args inputs,word]

theorem lookup_self {ts : List String} {x y : String} (h : (ts.map fun t => (t,t)).lookup x = some y) : y = x := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rw [List.map_cons,List.lookup_cons] at h
    cases e : x == t with
    | true => rw [e] at h; cases h; exact (beq_iff_eq.mp e).symm
    | false => rw [e] at h; exact ih h

variable [H : Hash] {C : Succession} {asked : List Bytes} {me x : Address} {J : State} {f : Frame}
  {s₁ : Spec.State}

/-- The change writes only where the second version has a field. Every other slot is as before. -/
theorem tidy_rest (h : C.tidy = true) {s : Spec.State} {before after : Nat → Nat}
    (first : Represents C.mover.layout asked before (C.mover.cells s) before)
    (then_ : Represents C.mover.layout asked after (C.mover.cells (C.upgrade.moved C.keep s)) before) (x : Nat)
    (out : C.new.layout.Outside asked x) : after x = before x := by
  by_cases far : C.mover.layout.Outside asked x
  · exact then_.rest x far
  obtain ⟨c,far⟩ := Classical.not_forall.mp far
  obtain ⟨valid,far⟩ := Classical.not_imp.mp far
  obtain ⟨known,far⟩ := Classical.not_imp.mp far
  obtain rfl := Classical.not_not.mp far
  rw [then_.read valid known,first.read valid known]
  refine or_congr (f := fun x : String × Place => x.2.part.at c.keys (C.upgrade.moved C.keep s x.1 (x.2.part.keys c.keys)) <<< x.2.shift)
    (g := fun x => x.2.part.at c.keys (s x.1 (x.2.part.keys c.keys)) <<< x.2.shift) fun (t,p) found => ?_
  have ⟨mem,place⟩ := Package.among_iff.mp found
  refine congrArg (fun v => p.part.at c.keys v <<< p.shift) (Spec.update_other (Classical.byContradiction fun no => ?_) s)
  obtain ⟨flat,written⟩ := not_or.mp no
  have flat := Classical.not_not.mp flat
  have written := Classical.not_not.mp written
  have all := List.all_eq_true.mp h _ mem
  dsimp only at all
  unfold Succession.settled at all
  rw [List.contains_iff_mem.mpr written,Bool.not_true,Bool.false_or] at all
  split at all <;> try contradiction
  next slots at_ =>
  obtain ⟨e,mem,here⟩ := List.any_eq_true.mp all
  split at here <;> try contradiction
  next mine =>
  obtain ⟨k,lt,ek⟩ := List.getElem_of_mem mem
  obtain ⟨i,small,ei⟩ := List.getElem_of_mem (List.contains_iff_mem.mp here)
  have found' : C.new.layout.entries[k]? = some (.scalar mine) := by rw [List.getElem?_eq_getElem lt,ek]
  refine out ⟨k,[],i⟩ ⟨_,found',rfl,small⟩ (fun b e => by unfold Storage.Layout.preimages at e; dsimp only at e; rw [found'] at e; cases e) ?_
  unfold Storage.Layout.slot
  dsimp only
  rw [found',← place.1,at_,← place.2]
  dsimp only
  rw [List.getElem?_eq_getElem small,ei]; rfl

/-- What the second version does when the first one hands over to it. It can only lack gas, or be forbidden to write. -/
theorem _root_.Hence.Core.Succession.Checked.takes (h : C.Checked) (own : f.owner = me) (at_x : f.codeAt = x)
    (native : precompile me = false) (native' : precompile x = false) (sane : Sane J f) (funds : f.value ≤ J.ledger.balance me)
    (mine : J.ledger.code me = C.code) (code : J.ledger.code x = C.new.runtime) (tick : C.Ticks (blockTime J))
    (at_ : C.old.At asked (account me (install me C.old.runtime J)) (.idle s₁))
    (turn : s₁ Spec.seat [] = Spec.seated C.upgrade.number x.val)
    (input : Abi.input C.mover.spec f.data = .method C.sig [x.val]) (sel : Selects f.data C.sig) (gift : f.value = 0)
    (known : ∀ b ∈ hashed J (start J f), b ∈ asked) (safe : ¬ Collides H C.old.layout.risk asked) :
    ∃ b, run J f = some b ∧ World.Calls.data b.exit = [] ∧
      ((b.exit.success = false ∧ (f.gas < C.mover.claim f.data ∨ f.readOnly = true)) ∨
        b.exit.success = true ∧ C.new.At asked (account me (install me C.new.runtime b.pending)) (.idle (C.upgrade.state s₁))
            (J.ledger.state.current me) ∧
          b.pending.ledger.state.logs = J.ledger.state.logs ∧ _root_.Hence.Core.Kept me J b.pending) := by
  have O := Spec.Upgrade.orderly_sound h.orderly
  have valid : Spec.Valid C.upgrade.old s₁ := by rw [h.was]; exact at_.phase.2.2
  let s₂ : Spec.State := fun t ks =>
    if t ∈ C.upgrade.fresh C.keep then if ks = [] then J.ledger.state.current me (C.mover.slotOf t) else 0 else s₁ t ks
  have same : ∀ t ∈ C.upgrade.old.tables.map (·.name), s₁ t = s₂ t := fun t m => by
    funext ks
    exact (ite_eq_right fun f => O.apart t f m).symm
  have rep : Represents C.mover.layout asked (J.ledger.state.current me) (C.mover.cells s₂) (J.ledger.state.current me) :=
    placed_sound h.before at_.phase.2.1 (fun y y' ks nf look _ => by
      have look : ((C.old.spec.tables.map (·.name)).map fun t => (t,t)).lookup y = some y' := by
        rw [List.map_map]; exact look
      rw [lookup_self look]
      exact ite_eq_right nf) (fun y m => (ite_eq_left m).trans (ite_eq_left rfl)) fun _ _ => rfl
  have valid₂ : Spec.Valid C.mover.spec s₂ := by rw [h.move]; exact Spec.Upgrade.move_valid O same valid
  have before := at_.keyed s₁ rfl
  have keyed₂ : Spec.Keyed C.mover.spec s₂ := fun T ks some_ => by
    rw [h.move]
    by_cases new : T ∈ C.upgrade.fresh C.keep
    · by_cases flat : ks = []
      · subst flat
        exact ⟨{name := T, value := .uint},List.mem_append_right _ (List.mem_map_of_mem new),rfl,trivial⟩
      · exact absurd ((ite_eq_left new).trans (ite_eq_right flat)) some_
    · have e : s₂ T ks = s₁ T ks := ite_eq_right new
      obtain ⟨u,m,name,suits⟩ := before T ks (e ▸ some_)
      exact ⟨u,List.mem_append_left _ (h.was ▸ m),name,suits⟩
  have keyed : Spec.Keyed C.new.spec (C.upgrade.state s₁) := fun T ks some_ => by
    unfold Spec.Upgrade.state at some_
    split at some_
    · next e found =>
      split at some_
      · next flat =>
        obtain ⟨u,m,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.typed _ (Spec.lookup_mem found))
        simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
        exact ⟨u,m,ok.1,by rw [ok.2,flat]; trivial⟩
      · exact absurd rfl some_
    · next t found =>
      obtain ⟨u,m,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.typed _ (Spec.lookup_mem found))
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
      obtain ⟨v,mv,name,suits⟩ := before t ks some_
      exact ⟨u,m,ok.1,suits.roomier ((ok.2 v mv).resolve_left fun no => no name)⟩
    · exact absurd rfl some_
  have owes : C.mover.spec.owes = none := by
    rw [h.move]; exact (congrArg Core.Spec.owes h.was).trans h.base.runtime.owes
  have there : C.mover.At asked (account me (install me C.mover.runtime J)) (.idle s₂) (J.ledger.state.current me) :=
    ⟨(Package.image_iff h.filled.1).mpr (ite_eq_left rfl),fun _ _ => Package.fixed_none h.filled.1 _ _,at_.words,at_.brief,fun k _ => at_.quiet k (by rw [show C.old.guard = none from h.base.fronts.free]; nofun),fun _ e => by cases e; exact keyed₂,
      ⟨by unfold Package.lock; rw [h.unlocked],rep,valid₂⟩,fun _ _ => .free owes _ _⟩
  have closed : C.mover.solitary = true := by
    have := h.alone
    simp only [Package.solitary,Bool.and_eq_true] at this ⊢
    rw [h.same,h.unlocked]
    exact ⟨⟨this.1.1,rfl⟩,this.2⟩
  obtain ⟨b,t,ran,_,_,meets,ready⟩ := guest (sel := fun d => Selects d (C.upgrade.mover C.keep).canonical) closed
    (serves_one h.single) (by rw [h.name]; exact sel) own at_x native native'
    sane funds (by rw [h.same]; exact code) tick.2.2 there known (by rw [placed_risk h.before]; exact safe)
  refine ⟨b,ran,?_⟩
  have meets := meets_real (f := {f with codeAt := me}) own mine ((congrFun (run_code ran) me).trans mine) meets
  have flow := Spec.Upgrade.move_flow O (s := s₂) (c := ctx J {f with codeAt := me}) x.isLt gift (by
    rw [← same _ O.held,turn]
    unfold Spec.seated
    rw [Nat.mul_comm,Nat.mul_add_div (Nat.two_pow_pos 160),Nat.div_eq_of_lt x.isLt,Nat.add_zero]) (h.move ▸ valid₂.1)
    (fun y e m => by
      rw [← e.eval_within (c := Spec.nobody) (c' := Spec.nobody) (env := []) (env' := []) same (O.values y e m).1]
      exact h.sound.total s₁ valid y e m)
  rw [h.name,← h.move] at flow
  have outs : Abi.outputs C.mover.spec (.method C.sig [x.val]) = [] := by
    unfold Abi.outputs
    rw [h.move,show (C.upgrade.move C.keep).methods = [C.upgrade.mover C.keep] from rfl]
    dsimp only
    rw [List.find?_cons_of_pos (by simpa using h.name)]
    rfl
  cases meets with
  | short low out => exact ⟨by rw [out]; rfl,.inl ⟨by rw [out]; rfl,.inl low⟩⟩
  | static ro _ out => exact ⟨by rw [out]; rfl,.inl ⟨by rw [out]; rfl,.inr ro⟩⟩
  | failed why fails =>
    obtain ⟨_,g,e,fails⟩ := fails
    rw [List.take_nil,Exec.after_nil] at e
    cases e
    rw [show ({f with codeAt := me} : Frame).data = f.data from rfl,input] at fails
    rcases flow with e | e <;> rw [e] at fails <;> cases fails
  | done r done exit logs stands kept _ =>
    obtain ⟨g,e,done⟩ := done
    rw [Exec.after_nil] at e
    cases e
    rw [show ({f with codeAt := me} : Frame).data = f.data from rfl,input] at done exit
    rcases flow with e | e <;> rw [e] at done <;> cases done
    rw [outs] at exit
    subst own
    refine ⟨by rw [exit]; rfl,.inr ⟨by rw [exit]; rfl,?_,by simpa using logs,kept⟩⟩
    refine ⟨(Package.image_iff h.filled.2).mpr (ite_eq_left rfl),fun _ _ => Package.fixed_none h.filled.2 _ _,ready.words,ready.brief,fun k _ => ready.quiet k (by rw [h.unlocked]; nofun),
      fun _ e => by cases e; exact keyed,⟨by unfold Package.lock; rw [h.free],?_,h.sound.valid s₁ valid⟩,
      fun _ _ => .free h.next.owes _ _⟩
    have stands := stands _ rep
    refine placed_sound h.after stands (fun y y' ks _ look one => ?_) (fun _ m => absurd m List.not_mem_nil) (tidy_rest h.tidy rep stands)
    rw [Spec.Upgrade.state_within O same]
    refine Spec.Upgrade.moved_state O s₂ look ks fun ⟨e,he⟩ => one ?_
    exact List.mem_filterMap.mpr ⟨_,Spec.lookup_mem he,rfl⟩

end Sound
end Hence.Core
