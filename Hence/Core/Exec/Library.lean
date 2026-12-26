import Hence.World.CodeLocal
import Hence.Core.Sound.Agree
import Hence.Core.Sound.Library
import Hence.Core.Exec.CheckCalls

/-! The proof of the statement `Library` from what the executor checks, `Package.CheckedFor`. -/
namespace Hence.Core
open World World.Execution
open EVM (Hash modulus)
open World.Calls (precompile beginCall)
open Sound (Creates step_plain blank blanked stores)


theorem Package.computes_plain {P : Package} (h : P.computes = true) : P.layout.named = [] := by
  unfold Package.computes at h
  simp only [Bool.and_eq_true,List.isEmpty_iff] at h
  exact h.1.2

theorem Package.computes_strict {P : Package} (h : P.computes = true) : P.spec.decoding = {} := by
  unfold Package.computes at h
  cases e : (P.spec.decoding == {}) with
  | false => rw [e] at h; simp at h
  | true => exact beq_iff_eq.mp e
namespace Library
variable {source : String} {P : Package} {N : Exec.Needs}

private theorem mute_known {n : Nat} (h : mute n = true) : Coverage.opcode n = true := by
  simp only [mute,Coverage.localOpcode,Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- Such an instruction calls nobody, creates nothing and asks for no hash. -/
private theorem mute_step {p : Process} (op : mute ((image p)[p.cpu.pc]?.getD 0).toNat = true) :
    ¬ Creates p ∧ beginCall p = .unsupported ∧ Storage.question p = none ∧
      stores ((image p)[p.cpu.pc]?.getD 0).toNat = false := by
  generalize e : (image p)[p.cpu.pc]?.getD 0 = b at op
  refine ⟨fun c => ?_,?_,?_,by simp only [mute,Bool.and_eq_true,Bool.not_eq_true'] at op; exact op.2⟩
  · unfold Creates at c
    rw [e] at c; subst c
    exact absurd op (by decide)
  · have none : World.Calls.parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported := by
      rw [e]
      unfold World.Calls.parse
      split <;> first | rfl | (next h => rw [h] at op; exact absurd op (by decide)) |
        (next h _ => rw [h] at op; exact absurd op (by decide))
    apply World.Calls.unsupported_begin
    unfold World.Calls.dial
    dsimp only
    unfold image at none
    rw [none]
  · unfold Storage.question
    rw [e]
    split
    · next h _ => rw [h] at op; exact absurd op (by decide)
    · rfl

variable [H : Hash] {asked : List EVM.Bytes} {me : Address} {j : State} {f : World.Frame}

/-- A run of such code always ends, and it is one path without a single call. It is the same without any storage. -/
private theorem path {code : EVM.Bytes} (cert : Coverage.scan mute 0 code = true) :
    ∀ (n : Nat) (p : Process), image p = code → p.env.owner = me → Coverage.Covered mute code p.cpu.pc → p.env.gas < n →
      ∃ q e left, Open.Path asked (blanked me p) [] (blanked me q) ∧ LocalCreate.step (blanked me q) = .halt e left ∧
        drive j n p = some (close j q e left) ∧ q.journal.ledger.state.transient = p.journal.ledger.state.transient := by
  intro n
  induction n with
  | zero => intro _ _ _ _ low; exact absurd low (Nat.not_lt_zero _)
  | succ n ih =>
    intro p img own here low
    have op := Coverage.current here rfl
    rw [← img] at op
    obtain ⟨no,call,ask,apart_⟩ := mute_step op
    obtain ⟨no',call',ask',_⟩ := mute_step (p := blanked me p) op
    have same := Sound.blank_step own apart_ call call'
    have plain := step_plain no'
    rw [drive]
    cases act : step p with
    | unsupported => exact absurd act (Coverage.supported (mute_known op))
    | halt e left => exact ⟨p,e,left,.here _,by rw [plain,same,act]; rfl,rfl,rfl⟩
    | enter t => rw [Execution.entered_step act] at call; contradiction
    | next q =>
      have there : Coverage.Covered mute code q.cpu.pc := by
        have pc := Coverage.successor act
        rw [img] at pc
        rcases pc with pc | pc
        · rw [pc]; exact Coverage.advancePC here
        · exact Coverage.jump cert pc
      obtain ⟨own',still⟩ := Sound.blank_keeps apart_ call act
      obtain ⟨r,e,left,rest,ends,run_,kept⟩ := ih q ((next_image act).trans img) (own'.trans own) there
        (Nat.lt_of_lt_of_le (next_lt act) (Nat.le_of_lt_succ low))
      refine ⟨r,e,left,?_,ends,run_,kept.trans still⟩
      have quiet : Open.note (blanked me p) (blanked me q) = [] := by
        unfold Open.note
        rw [ite_eq_right no',call']
      have asks : (Storage.moveCreate (blanked me p)).asked H = [] := by
        have same : Storage.moveCreate (blanked me p) = Storage.move (blanked me p) := ite_eq_right no'
        rw [same,Storage.move_asked,ask']; rfl
      have := Open.Path.next (asked := asked) (plain.trans (same.trans (congrArg _ act))) (by rw [asks]; exact fun _ m => nomatch m) rest
      rwa [quiet] at this

omit H in
/-- The state of a library after a creation. It never changes. -/
private theorem born (tables : P.spec.tables = []) (rules : P.spec.invariants = [])
    (inputs : P.spec.creation.inputs = []) (outputs : P.spec.creation.outputs = [])
    (body : P.spec.creation.body = .stop) (me : Address) : Open.Reached P me (Spec.State.empty.update []) := by
  let c : Spec.Ctx := {sender := 0, self := me.val}
  have flow : P.spec.create c [] = .done ⟨Spec.State.empty.update [],[],[]⟩ := by
    have valid : Spec.Valid P.spec (Spec.State.empty.update []) :=
      ⟨(by rw [tables]; exact fun _ m => nomatch m),(by rw [rules]; exact fun _ m => nomatch m)⟩
    have solution : Spec.Solution P.spec true [] Spec.State.empty (Spec.State.empty.update []) :=
      ⟨fun _ _ => rfl,valid,.inl rfl⟩
    have ok : Spec.commit P.spec true Spec.State.empty [] = .ok (Spec.State.empty.update []) := by
      unfold Spec.commit
      simp [valid.1,solution]
    unfold Core.Spec.create Spec.Method.flow
    rw [inputs,outputs,body]
    simp only [Spec.Body.run,Spec.finish]
    rw [ok]
    simp [Spec.accepts,Spec.flat,c]
  exact .born (now := 0) (c := c) (args := []) (r := ⟨Spec.State.empty.update [],[],[]⟩)
    ⟨rfl,Nat.two_pow_pos 160,Nat.two_pow_pos 256,Nat.two_pow_pos 256,rfl,Nat.two_pow_pos 256,Nat.le_refl 0⟩
    (by rw [inputs]; rfl) ⟨_,by rw [flow]; rfl,rfl⟩

private theorem walk_nil {now : Nat} {φ : Phase} {f g : Spec.Flow} (h : P.Walk asked me now φ f [] g) : f = g := by
  cases h; rfl

/-- An account with these bytes, whoever created it and whatever it stores, is asked for arguments within the bounds and has what the call paid.
It answers what the specification says, or it had too little gas. An answer costs at most the claimed gas. -/
theorem answers_of (checked : P.CheckedFor N) (computes : P.computes = true) : P.RightFor N := by
  intro H asked me j f code own native sane funds sized safe needs
  have ok := computes
  unfold Package.computes at ok
  simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,silent⟩,tables⟩,rules⟩,entries⟩,guard⟩,clock⟩,peers⟩,laws⟩,own_⟩,filled⟩,owes⟩,views⟩,receive⟩,inputs⟩,outputs⟩,_⟩,body⟩ := ok
  have body : P.spec.creation.body = .stop := by
    generalize P.spec.creation.body = b at body
    cases b <;> first | rfl | contradiction
  have at_ : P.At asked (Sound.prior me (blank me j) f) (.idle (Spec.State.empty.update [])) := by
    have empty : (Sound.prior me (blank me j) f).storage = fun _ => 0 := ite_eq_left rfl
    have clear : (Sound.prior me (blank me j) f).transient = fun _ => 0 := ite_eq_left rfl
    refine ⟨by change P.Image (j.ledger.code me); rw [code]; exact P.image_self,fun _ _ => Package.fixed_none filled _ _,fun k _ => ?_,fun k _ => ?_,fun k _ => congrFun clear k,fun s e => ?_,⟨?_,⟨fun v => ?_,fun v => ?_,fun k _ => congrFun empty k⟩,?_,?_⟩,
      fun _ _ => .free owes _ _⟩
    · rw [empty]; exact Nat.two_pow_pos 256
    · rw [clear]; exact Nat.two_pow_pos 256
    · cases e; exact fun _ _ some_ => absurd rfl some_
    · unfold Package.lock; rw [guard]
    · obtain ⟨_,h,_⟩ := v; rw [entries] at h; contradiction
    · obtain ⟨_,h,_⟩ := v; rw [entries] at h; contradiction
    · intro x m; rw [tables] at m; contradiction
    · intro x m; rw [rules] at m; contradiction
  have entry : Open.Entry P asked me (blank me j) f (.idle (Spec.State.empty.update [])) :=
    ⟨own,funds,native,⟨sane.ether,sane.gas,sane.value,sane.data⟩,sized,fun n h => (by rw [clock] at h; contradiction),at_,safe,
      none,nofun,fun s _ => ⟨_,born tables rules inputs outputs body me,at_⟩⟩
  have installed : j.ledger.code f.codeAt = P.runtime := by rw [own.2]; exact code
  obtain ⟨q,e,left,walk,ends,ran,kept⟩ := path (asked := asked) (j := j) silent (f.gas+1) (start j f) installed own.1
    (Coverage.first silent) (Nat.lt_succ_self _)
  have walk : Open.Path asked (start (blank me j) f) [] (blanked me q) := walk
  obtain ⟨ψ,acts,_⟩ := Exec.acts checked needs entry walk (fun _ m => nomatch m) (fun _ m => nomatch m) (.alone ⟨peers,laws,own_⟩) ends
  refine ⟨close j q e left,ψ,?_,?_,fun yes => ?_⟩
  · unfold run
    rw [ite_eq_right (by rw [own.2,native]; nofun)]
    exact ran
  · have undone (no : e.success = false) : (close j q e left).pending = j := by unfold close; rw [no]; rfl
    cases acts with
    | short low exit => exact .short low exit (undone (congrArg Exit.success exit))
    | static ro writes exit => exact .static ro writes exit (undone (congrArg Exit.success exit))
    | unhelped asks why exit => exact absurd own_ asks
    | failed why n g walk fails exit _ paid =>
      refine .failed why n g ?_ fails exit (undone ((congrArg Exit.success exit).trans Abi.exit_fails)) paid
      rw [show P.foreign [] = [] from rfl,List.take_nil] at walk ⊢
      rw [← walk_nil walk]; exact .nil _
    | done r walk exit threads _ code_ paid =>
      have good : e.success = true := congrArg Exit.success exit
      have here : (close j q e left).pending = q.journal := by unfold close; rw [good]; rfl
      have there : (close (blank me j) (blanked me q) e left).pending = blank me q.journal := by unfold close; rw [good]; rfl
      rw [there] at threads code_
      refine .done r ?_ exit ?_ (by rw [here,kept]; rfl) (by rw [here]; exact code_) paid
      · rw [show P.foreign [] = [] from rfl] at walk ⊢
        rw [← walk_nil walk]; exact .nil _
      · rw [show P.foreign [] = [] from rfl] at threads ⊢
        rw [here]
        cases threads with
        | last alone =>
          refine .last ⟨alone.code,alone.balance,alone.nonce,alone.time,fun b ne => ?_,alone.logs⟩
          have ne' : b ≠ me := fun h => ne (h.trans own.1.symm)
          have := alone.others b ne
          unfold blank at this
          dsimp only at this
          rw [ite_eq_right ne',ite_eq_right ne',ite_eq_right ne',ite_eq_right ne'] at this
          exact this
  · rcases Exec.ends checked needs entry walk (fun _ m => nomatch m) (fun _ m => nomatch m) ends with ⟨rfl,_⟩ |
      ⟨_,_,l,_,_,_,_,_,_,_,_,_,rfl,_,_,_,paid,_⟩
    · cases yes
    · refine paid fun fault => ?_
      change (Exec.Kind.exit l.kind _).success = true at yes
      rw [fault] at yes; cases yes

/-- What the executor has checked about the bytes gives the statement. -/
theorem of (parsed : Spec.parse source = .ok P.spec) (checked : P.CheckedFor N) (computes : P.computes = true) :
    Library source P N := ⟨parsed,computes,answers_of checked computes⟩

end Library
end Hence.Core
