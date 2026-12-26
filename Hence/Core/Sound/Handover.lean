import Hence.Core.Sound.Front

/-! Which call arrives where the upgrade is handed over, and what happens there.

The method that upgrades is the only one that arrives, and it does not end
anywhere else. Both are read off the paths of the checked code. From there the
real bytes call the code that the caller has named. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {P : Package} {R : Bytes} {n : Nat} {me : Address} {j : State} {f : Frame} {s : Spec.State}

/-- The calldata selects this method. -/
def Selects (data : Bytes) (sig : String) : Prop := ¬ data.length < 4 ∧ EVM.methodID sig = EVM.read 4 data

instance (data : Bytes) (sig : String) : Decidable (Selects data sig) := inferInstanceAs (Decidable (_ ∧ _))

def isWay (sig : String) : Exec.Way → Bool
  | .method m => m.canonical == sig
  | _ => false

/-- Every path of the method `sig` that succeeds ends at `at_`, and no path of another one does. `cost` bounds the
    price of the former. Calls are properly encoded. -/
def arrives (P : Package) (sig : String) (at_ cost steps : Nat) : Bool :=
  P.spec.decoding == {} && P.spec.methods.any (·.canonical == sig) &&
  P.spec.methods.all (fun m => m.canonical == sig || EVM.methodID m.canonical != EVM.methodID sig) &&
  (Exec.ways P.spec).all fun w => match Exec.exec P.text steps (w.route P.spec).start with
    | .error _ => false
    | .ok ls => ls.all fun l => l.kind != .returned ||
      if isWay sig w then l.state.pc == at_ && decide (l.state.stack.length ≤ 1000) && decide (l.state.cost ≤ cost)
      else l.state.pc != at_

variable [H : Hash] {asked : List Bytes} {q : Process} {ρ : Exec.Val}

/-- The facts of a route tell whether it is the one of the method. -/
theorem way_selects {sig : String} (known : ∃ m ∈ P.spec.methods, m.canonical = sig)
    (apart_ : ∀ m ∈ P.spec.methods, m.canonical = sig ∨ EVM.methodID m.canonical ≠ EVM.methodID sig)
    {w : Exec.Way} (mem : w ∈ Exec.ways P.spec) (facts : ∀ x ∈ w.route P.spec, x.holds ρ) :
    isWay sig w = true ↔ Selects ρ.frame.data sig := by
  unfold Selects
  cases w with
  | brief =>
    have := (Exec.brief_test true).mp (facts _ List.mem_cons_self)
    exact ⟨nofun,fun h => absurd (of_decide_eq_true this) h.1⟩
  | receive m =>
    have := (Exec.brief_test true).mp (facts _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨nofun,fun h => absurd (of_decide_eq_true this) h.1⟩
  | unknown =>
    obtain ⟨m,mm,rfl⟩ := known
    have := (Exec.selector_test (EVM.methodID_lt _) false).mp (facts (.test (Exec.isSelector (EVM.methodID m.canonical)) false)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mm))))
    exact ⟨nofun,fun h => absurd h.2 (of_decide_eq_false this)⟩
  | method m =>
    have hit := of_decide_eq_true ((Exec.selector_test (EVM.methodID_lt _) true).mp (facts _ List.mem_cons_self))
    have size := of_decide_eq_false ((Exec.brief_test false).mp (facts _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have mm : m ∈ P.spec.methods := by
      rcases List.mem_cons.mp mem with e | mem
      · cases e
      rcases List.mem_cons.mp mem with e | mem
      · cases e
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨y,my,e⟩ := List.mem_map.mp mem; cases e; exact my
      · obtain ⟨y,my,e⟩ := List.mem_map.mp mem; cases e
    change (m.canonical == sig) = true ↔ _
    rw [beq_iff_eq]
    constructor
    · rintro rfl; exact ⟨size,hit⟩
    · intro h
      exact (apart_ m mm).resolve_right fun ne => ne (hit.trans h.2.symm)

/-- Where a call of the checked code ends, if it succeeds. -/
theorem arrives_sound {sig : String} {at_ cost steps : Nat} (ok : arrives P sig at_ cost steps = true)
    (size : P.runtime.length < modulus) (ready : P.Ready asked me j s) (phys : Physical me f)
    (funds : f.value ≤ j.ledger.balance me) (ether : supply j.ledger.balance < modulus) (hashes : ∀ b ∈ Storage.hashed j (start j f), b ∈ asked) {d : Bytes} {left : Nat}
    (go : Steps (start j f) q) (stop : step q = .halt (.returned d) left) :
    if Selects f.data sig then q.cpu.pc = at_ ∧ q.cpu.stack.length ≤ 1000 ∧ f.gas ≤ left + cost else q.cpu.pc ≠ at_ := by
  simp only [arrives,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨_,known⟩,apart_⟩,each⟩ := ok
  have wf := Exec.entry_wf (f := f) ready phys funds ether size
  obtain ⟨w,mem,facts,_⟩ := Exec.ways_cover P (Exec.entryVal asked j f)
  have sel := way_selects known apart_ mem facts
  have here := each w mem
  split at here
  · contradiction
  next ls run_ =>
  have img : P.text.For (Execution.image (start j f)) := by
    rw [show Execution.image (start j f) = j.ledger.code me by change j.ledger.code f.codeAt = _; rw [phys.code]]
    exact P.text_for ready.code
  obtain ⟨σ,ag,wf',l,ml,holds,ends⟩ := Exec.exec_sound P.text_plain.1 P.text_plain.2 run_ wf facts (Nat.succ_pos 0) img (Exec.entry_rep _) j hashes
  have frame : σ.frame = f := ag.frame
  have mine := (go.eval j).trans (halt stop j)
  cases ends with
  | short out => rw [out] at mine; cases congrArg Attempt.exit (Option.some.inj mine)
  | fault r at_ kind out => rw [out] at mine; cases congrArg Attempt.exit (Option.some.inj mine)
  | done r left' at_ seen kind out paid ran stop' =>
    obtain ⟨m,stop'⟩ := stop'
    have e := go.ends ran stop stop'
    subst e
    rw [out] at mine
    have mine := Option.some.inj mine
    have kind' : l.kind = .returned := by
      have := congrArg Attempt.exit mine
      cases k : l.kind <;> rw [k] at this <;> first | rfl | cases this
    have left_ : left' = left := congrArg Attempt.gasLeft mine
    have leaf := (Bool.or_eq_true ..).mp (List.all_eq_true.mp here l ml) |>.resolve_left fun ne => bne_iff_ne.mp ne kind'
    rw [frame] at paid
    have stack : q.cpu.stack.length = l.state.stack.length := by rw [at_.stack,List.length_map]
    by_cases chosen : Selects f.data sig
    · rw [ite_eq_left (sel.mpr chosen)] at leaf
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at leaf
      rw [ite_eq_left chosen,at_.pc,stack]
      exact ⟨leaf.1.1,leaf.1.2,by omega⟩
    · rw [ite_eq_right (fun h => chosen (sel.mp h))] at leaf
      rw [ite_eq_right chosen,at_.pc]
      exact bne_iff_ne.mp leaf

end Hence.Core.Sound
