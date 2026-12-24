import Hence.World.CodeLocal
import Hence.Core.Sound.Agree
import Hence.Core.Exec.CheckCalls

/-! A library is a contract without state whose methods only compute. Another contract keeps its
shared mathematics there. The code of a method is right only for arguments within bounds that it
does not test, so what its bytes prove is conditional, see `Package.CheckedFor`. Whoever asks the
library has to show the bounds at each call.

`Library.answers` is about any account with these bytes. It does not matter who created it and how. -/
namespace Hence.Core
open World World.Execution
open EVM (Hash modulus)
open World.Calls (precompile beginCall)
open Sound (Creates step_plain)

/-- No call, no CREATE and no hash. -/
def mute (op : Nat) : Bool := Coverage.localOpcode op && op != 0x20

/-- Computed: the package is a library. It has no state, no assumption and no instruction that calls,
not even one that is never reached. -/
def Package.computes (P : Package) : Bool :=
  Coverage.scan mute 0 P.runtime && P.spec.tables.isEmpty && P.spec.invariants.isEmpty && P.layout.entries.isEmpty &&
  P.guard.isNone && P.clock.isNone && P.peers.isEmpty && P.laws.isEmpty && P.libraries.isEmpty && P.spec.methods.all (·.view) &&
  P.spec.receive.isNone && P.spec.creation.inputs.isEmpty && P.spec.creation.outputs.isEmpty &&
  match P.spec.creation.body with | .stop => true | _ => false

/-- The certificate of a library. The source says what its methods compute, and `N` for which arguments. -/
structure Library (source : String) (P : Package) (N : Exec.Needs) : Prop where
  source : Spec.parse source = .ok P.spec
  runtime : P.CheckedFor N
  computes : P.computes = true

namespace Library
variable {source : String} {P : Package} {N : Exec.Needs}

private theorem mute_known {n : Nat} (h : mute n = true) : Coverage.opcode n = true := by
  simp only [mute,Coverage.localOpcode,Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- Such an instruction calls nobody, creates nothing and asks for no hash. -/
private theorem mute_step {p : Process} (op : mute ((image p)[p.cpu.pc]?.getD 0).toNat = true) :
    ¬ Creates p ∧ beginCall p = .unsupported ∧ Storage.question p = none := by
  generalize e : (image p)[p.cpu.pc]?.getD 0 = b at op
  refine ⟨fun c => ?_,?_,?_⟩
  · unfold Creates at c
    rw [e] at c; subst c
    exact absurd op (by decide)
  · have none : World.Calls.parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported := by
      rw [e]
      unfold World.Calls.parse
      split <;> first | rfl | (next h => rw [h] at op; exact absurd op (by decide)) |
        (next h _ => rw [h] at op; exact absurd op (by decide))
    unfold beginCall
    dsimp only
    unfold image at none
    rw [none]
  · unfold Storage.question
    rw [e]
    split
    · next h _ => rw [h] at op; exact absurd op (by decide)
    · rfl

variable [H : Hash] {asked : List EVM.Bytes} {me : Address} {j : State} {f : World.Frame}

/-- A run of such code always ends, and it is one path without a single call. -/
private theorem path {code : EVM.Bytes} (cert : Coverage.scan mute 0 code = true) :
    ∀ (n : Nat) (p : Process), image p = code → Coverage.Covered mute code p.cpu.pc → p.env.gas < n →
      ∃ q e left, Open.Path asked p [] q ∧ LocalCreate.step q = .halt e left ∧ drive j n p = some (close j q e left) := by
  intro n
  induction n with
  | zero => intro _ _ _ low; exact absurd low (Nat.not_lt_zero _)
  | succ n ih =>
    intro p img here low
    have op := Coverage.current here rfl
    rw [← img] at op
    obtain ⟨no,call,ask⟩ := mute_step op
    have plain := step_plain no
    rw [drive]
    cases act : step p with
    | unsupported => exact absurd act (Coverage.supported (mute_known op))
    | halt e left => exact ⟨p,e,left,.here _,plain.trans act,rfl⟩
    | enter t => rw [Execution.entered_step act] at call; contradiction
    | next q =>
      have there : Coverage.Covered mute code q.cpu.pc := by
        have pc := Coverage.successor act
        rw [img] at pc
        rcases pc with pc | pc
        · rw [pc]; exact Coverage.advancePC here
        · exact Coverage.jump cert pc
      obtain ⟨r,e,left,rest,ends,same⟩ := ih q ((next_image act).trans img) there
        (Nat.lt_of_lt_of_le (next_lt act) (Nat.le_of_lt_succ low))
      refine ⟨r,e,left,?_,ends,same⟩
      have quiet : Open.note p q = [] := by
        unfold Open.note
        rw [ite_eq_right no,call]
      have asks : (Storage.moveCreate p).asked H = [] := by
        have same : Storage.moveCreate p = Storage.move p := ite_eq_right no
        rw [same,Storage.move_asked,ask]; rfl
      have := Open.Path.next (asked := asked) (plain.trans act) (by rw [asks]; exact fun _ m => nomatch m) rest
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

/-- An account with these bytes, whoever created it, is asked for arguments within the bounds and has what the call paid.
It answers what the specification says, or it had too little gas. An answer costs at most the claimed gas. -/
theorem answers (lib : Library source P N) (code : j.ledger.code me = P.runtime) (own : Sound.Own me f)
    (native : precompile me = false) (sane : Sound.Sane j f) (funds : f.value ≤ j.ledger.balance me) (sized : Open.Sized j)
    (words : ∀ k, k < modulus → j.ledger.state.current me k < modulus)
    (brief : ∀ k, k < modulus → j.ledger.state.transient me k < modulus)
    (safe : ¬ Storage.Collides H P.layout.fieldBits asked) (needs : N.Hold P.spec f.data) :
    ∃ a ψ, run j f = some a ∧ P.Acts asked j f (.idle (Spec.State.empty.update [])) [] a ψ ∧
      (a.exit.success = true → f.gas ≤ a.gasLeft + P.claim f.data) := by
  have ok := lib.computes
  unfold Package.computes at ok
  simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨silent,tables⟩,rules⟩,entries⟩,guard⟩,clock⟩,peers⟩,laws⟩,own_⟩,views⟩,receive⟩,inputs⟩,outputs⟩,body⟩ := ok
  have body : P.spec.creation.body = .stop := by
    generalize P.spec.creation.body = b at body
    cases b <;> first | rfl | contradiction
  have at_ (s : Spec.State) : P.At asked (Sound.account me j) (.idle s) := by
    refine ⟨code,words,brief,?_,⟨fun v => ?_,fun v => ?_⟩,?_,?_⟩
    · unfold Package.lock; rw [guard]
    · obtain ⟨_,h,_⟩ := v; rw [entries] at h; contradiction
    · obtain ⟨_,h,_⟩ := v; rw [entries] at h; contradiction
    · intro x m; rw [tables] at m; contradiction
    · intro x m; rw [rules] at m; contradiction
  have entry : Open.Entry P asked me j f (.idle (Spec.State.empty.update [])) :=
    ⟨own,funds,native,sane,sized,fun n h => (by rw [clock] at h; contradiction),at_ _,safe,fun s _ => ⟨_,born tables rules inputs outputs body me,at_ _⟩⟩
  have installed : j.ledger.code f.codeAt = P.runtime := by rw [own.2]; exact code
  obtain ⟨q,e,left,walk,ends,ran⟩ := path (asked := asked) (j := j) silent (f.gas+1) (start j f) installed
    (Coverage.first silent) (Nat.lt_succ_self _)
  obtain ⟨ψ,acts,_⟩ := Exec.acts lib.runtime needs entry walk (fun _ m => nomatch m) (fun _ m => nomatch m) (.alone ⟨peers,laws,own_⟩) ends
  refine ⟨_,ψ,?_,acts,fun yes => ?_⟩
  · unfold run
    rw [ite_eq_right (by rw [own.2,native]; nofun)]
    exact ran
  · rcases Exec.ends lib.runtime needs entry walk (fun _ m => nomatch m) (fun _ m => nomatch m) ends with ⟨rfl,_⟩ |
      ⟨_,_,l,_,_,_,_,_,_,_,_,rfl,_,_,_,paid,_⟩
    · cases yes
    · refine paid fun fault => ?_
      change (Exec.Kind.exit l.kind _).success = true at yes
      rw [fault] at yes; cases yes

end Library
end Hence.Core
