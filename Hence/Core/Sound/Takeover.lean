import Hence.Core.Sound.Versions

/-! The call that upgrades, from its calldata to the state that the second version finds. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

namespace Sound

theorem find_same {α : Type} {p q : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.find?_cons,List.find?_cons,h x List.mem_cons_self,find_same fun y m => h y (List.mem_cons_of_mem _ m)]

/-- The arguments of a method that takes one address. -/
theorem address_args {ins : List Spec.Slot} (e : ins = [{name := "next", ty := .address, wire := .address}]) (data : Bytes) :
    Abi.values (Spec.flat ins) (Abi.head data 1) = [EVM.read 32 (data.drop 4)] := by
  subst e; rfl

/-- A successful call of the method that upgrades names one address, and its caller is the authority. -/
theorem upgrade_called {P : Package} {g : Spec.Upgradeable} {n cost steps at_ : Nat} {ts : List String}
    (ok : arrives P g.signature at_ cost steps = true)
    (entry : P.spec.methods.find? (·.canonical == g.signature) = some (g.entry n)) (closed : g.who.within ts = true)
    {data : Bytes} {c : Spec.Ctx} {s : Spec.State} {r : Spec.Outcome} (chosen : Selects data g.signature)
    (flow : (P.spec.enter s c (Abi.input P.spec data)).Permits [] (.success r)) :
    ∃ x : Address, Abi.input P.spec data = .method g.signature [x.val] ∧ nextWord data = x.val ∧ 36 ≤ data.length ∧
      g.Allows s c ∧ r = ⟨s.update [⟨Spec.seat,[],.set (Spec.seated n x.val)⟩],[],[]⟩ := by
  simp only [arrives,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne] at ok
  have apart_ := ok.1.2
  have name : (g.entry n).canonical = g.signature := by simpa using List.find?_some entry
  have target : Abi.target P.spec data = some (g.entry n) := by
    unfold Abi.target
    rw [ite_eq_right chosen.1,← entry]
    refine find_same fun m mem => ?_
    rw [← chosen.2]
    by_cases e : m.canonical = g.signature
    · simp [e]
    · have := (apart_ m mem).resolve_left e
      simp [e,this]
  obtain ⟨g',eq,done⟩ := flow
  rw [Exec.after_nil] at eq
  cases eq
  have some_ : data ≠ [] := by rintro rfl; exact chosen.1 (by decide)
  unfold Abi.input at done ⊢
  rw [ite_eq_right some_,target] at done ⊢
  dsimp only at done ⊢
  have words : Abi.words (g.entry n).inputs = 1 := rfl
  rw [words] at done ⊢
  split at done
  · contradiction
  next long =>
  rw [ite_eq_right long]
  have args : Abi.values (Spec.flat (g.entry n).inputs) (Abi.head data 1) = [nextWord data] := address_args rfl data
  rw [args,name] at done ⊢
  generalize nextWord data = w at done ⊢
  obtain ⟨x,e,small,allowed,result⟩ := Spec.entry_success entry closed done
  obtain rfl : w = x := List.head_eq_of_cons_eq e
  exact ⟨⟨w,small⟩,rfl,rfl,by omega,allowed,result⟩

/-- The next code reads the same address in the call that it gets. -/
theorem handed_input {p : Core.Spec} {m : Spec.Method} {sig : String} {data : Bytes} (only : p.methods = [m])
    (name : m.canonical = sig) (inputs : m.inputs = [{name := "next", ty := .address, wire := .address}])
    (chosen : Selects data sig) (long : 36 ≤ data.length) :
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
  unfold Abi.input
  rw [ite_eq_right (by rintro e; rw [e] at size; cases size),target]
  dsimp only
  have words : Abi.words m.inputs = 1 := by rw [inputs]; rfl
  rw [words,ite_eq_right (by omega),name,address_args inputs,word]

theorem lookup_self {ts : List String} {x y : String} (h : (ts.map fun t => (t,t)).lookup x = some y) : y = x := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rw [List.map_cons,List.lookup_cons] at h
    cases e : x == t with
    | true => rw [e] at h; cases h; exact (beq_iff_eq.mp e).symm
    | false => rw [e] at h; exact ih h

theorem at_of_ready {P : Package} [H : Hash] {asked : List Bytes} {me : Address} {J : State} {s : Spec.State}
    (free : P.guard = none) (r : P.Ready asked me J s) : P.At asked (account me J) (.idle s) :=
  ⟨r.code,r.words,r.brief,by unfold Package.lock; rw [free],r.stands,r.valid⟩

variable [H : Hash] {C : Succession} {asked : List Bytes} {me x : Address} {J : State} {f : Frame} {b : Outcome}
  {s₁ : Spec.State}

/-- What the second version does when the first one hands over to it. It can only lack gas, or be forbidden to write. -/
theorem _root_.Hence.Core.Succession.Checked.takes (h : C.Checked) (own : f.owner = me) (at_x : f.codeAt = x)
    (native : precompile me = false) (native' : precompile x = false) (sane : Sane J f)
    (mine : J.ledger.code me = C.code) (code : J.ledger.code x = C.new.runtime) (tick : C.Ticks (blockTime J))
    (at_ : C.old.At asked (account me (install me C.old.runtime J)) (.idle s₁))
    (turn : s₁ Spec.seat [] = Spec.seated C.upgrade.number x.val)
    (input : Abi.input C.mover.spec f.data = .method C.sig [x.val]) (sel : Selects f.data C.sig) (gift : f.value = 0)
    (known : ∀ b ∈ hashed J (start J f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (ran : run J f = some b) :
    World.Calls.data b.exit = [] ∧
      ((b.exit.success = false ∧ (f.gas < C.mover.claim f.data ∨ f.readOnly = true)) ∨
        b.exit.success = true ∧ C.new.At asked (account me (install me C.new.runtime b.pending)) (.idle (C.upgrade.state s₁)) ∧
          b.pending.ledger.state.logs = J.ledger.state.logs ∧ _root_.Hence.Core.Kept me J b.pending) := by
  have O := Spec.Upgrade.orderly_sound h.orderly
  have valid : Spec.Valid C.upgrade.old s₁ := by rw [h.was]; exact at_.phase.2.2
  let s₂ : Spec.State := fun t ks =>
    if t ∈ C.upgrade.fresh C.keep then J.ledger.state.current me (C.mover.slotOf t) else s₁ t ks
  have same : ∀ t ∈ C.upgrade.old.tables.map (·.name), s₁ t = s₂ t := fun t m => by
    funext ks
    exact (ite_eq_right fun f => O.apart t f m).symm
  have rep : Represents C.mover.layout asked (J.ledger.state.current me) (C.mover.cells s₂) :=
    placed_sound h.before at_.phase.2.1 (fun y y' ks nf look _ => by
      have look : ((C.old.spec.tables.map (·.name)).map fun t => (t,t)).lookup y = some y' := by
        rw [List.map_map]; exact look
      rw [lookup_self look]
      exact ite_eq_right nf) fun y m => ite_eq_left m
  have valid₂ : Spec.Valid C.mover.spec s₂ := by rw [h.move]; exact Spec.Upgrade.move_valid O same valid
  have there : C.mover.At asked (account me (install me C.mover.runtime J)) (.idle s₂) :=
    ⟨ite_eq_left rfl,at_.words,at_.brief,by unfold Package.lock; rw [h.unlocked],rep,valid₂⟩
  have closed : C.mover.alone = true := by
    have := h.alone
    simp only [Package.alone,Bool.and_eq_true] at this ⊢
    rw [h.same,h.unlocked]
    exact ⟨⟨this.1.1,rfl⟩,this.2⟩
  obtain ⟨b',t,ran',_,_,meets,ready⟩ := guest (sel := fun d => Selects d (C.upgrade.mover C.keep).canonical) closed
    (serves_one h.single) (by rw [h.name]; exact sel) own at_x native native'
    sane (by rw [h.same]; exact code) tick.2.2 there known (by rw [placed_bits h.before]; exact safe)
  obtain rfl : b' = b := Option.some.inj (ran'.symm.trans ran)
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
    refine ⟨ite_eq_left rfl,ready.words,ready.brief,by unfold Package.lock; rw [h.free],?_,h.sound.valid s₁ valid⟩
    refine placed_sound h.after stands (fun y y' ks _ look one => ?_) (fun _ m => absurd m List.not_mem_nil)
    rw [Spec.Upgrade.state_within O same]
    refine Spec.Upgrade.moved_state O s₂ look ks fun ⟨e,he⟩ => one ?_
    exact List.mem_filterMap.mpr ⟨_,Spec.lookup_mem he,rfl⟩

end Sound
end Hence.Core
