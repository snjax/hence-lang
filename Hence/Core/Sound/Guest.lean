import Hence.Core.Sound.Handover

/-! A later version, called by the account from another address.

It runs the code of its own address for the storage of the account. The checker
proves the theorem about one call as if the account had this code itself. The
two runs differ in nothing that the code can see. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

/-- Code that neither calls anybody nor looks at itself. -/
def _root_.Hence.Core.Package.solitary (P : Package) : Bool :=
  twins P.runtime P.runtime (places P.runtime P.runtime.length 0) [] && P.guard.isNone && !P.runtime.isEmpty

/-- The checked theorem about one call, for the calldata that `sel` accepts. -/
def _root_.Hence.Core.Package.Serves (P : Package) (sel : Bytes → Prop) : Prop := ∀ [H : Hash] {asked : List Bytes} {a : Address} {j : State}
  {f : Frame} {s : Spec.State} {left : Nat → Nat}, P.Ready asked a j s left → Physical a f → f.value ≤ j.ledger.balance a → supply j.ledger.balance < modulus → sel f.data →
  (∀ b ∈ hashed j (start j f), b ∈ asked) → ¬ Collides H P.layout.risk asked →
  ∃ o t, run j f = some o ∧ P.Meets asked j f s o t ∧ P.Ready asked a o.pending t left

theorem serves_all {P : Package} (cert : P.Runtime) : Package.Serves P fun _ => True :=
  fun ready phys funds ether _ hashes safe => cert.call ready phys funds ether hashes safe

/-- A package with one method. Nothing is said about other calldata. -/
structure _root_.Hence.Core.Package.Single (P : Package) (m : Spec.Method) : Prop where
  size : P.runtime.length < modulus
  only : P.spec.methods = [m]
  bare : P.spec.receive = none
  complete : P.housed = true
  explored : ∃ n ls, Exec.exec P.text n ((Exec.Way.method m).begin P []).start = .ok ls ∧
    (∀ l ∈ ls, l.plain = true) ∧ (∀ l ∈ ls, l.Void ∨ l.state.need ≤ (Exec.Way.method m).claim P) ∧ ∀ l ∈ ls, l.Good P

theorem serves_one {P : Package} {m : Spec.Method} (cert : Package.Single P m) :
    Package.Serves P (Selects · m.canonical) := by
  intro H asked a j f s left ready phys funds ether chosen hashes safe
  obtain ⟨n,ls,ok,plain,bound,good⟩ := cert.explored
  have route : ∀ x ∈ (Exec.Way.method m).route P.spec, x.holds (Exec.entryVal asked j f left) := by
    unfold Exec.Way.route Exec.filled
    rw [cert.bare]
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (Exec.selector_test (EVM.methodID_lt _) true).mpr (decide_eq_true chosen.2)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (Exec.brief_test false).mpr (decide_eq_false chosen.1)
    · cases mem
  have claim : P.claim f.data = (Exec.Way.method m).claim P := by
    unfold Package.claim Abi.target
    rw [ite_eq_right chosen.1,cert.only,List.find?_cons_of_pos (by simpa using chosen.2)]
    rfl
  exact Exec.entry_sound ready phys funds ether cert.size cert.complete P.text_plain.1 P.text_plain.2 (P.text_for ready.code) hashes safe ok (Exec.begin_holds ready phys (Exec.entry_wf ready phys funds ether cert.size) route) good
    plain fun l ml => claim ▸ bound l ml

variable [H : Hash] {P : Package} {me x : Address} {j : State} {f : Frame} {s : Spec.State} {asked : List Bytes}
  {left : Nat → Nat}

/-- One call of the account that the code at `x` answers. -/
theorem guest {sel : Bytes → Prop} (closed : Package.solitary P = true) (cert : Package.Serves P sel) (chosen : sel f.data) (owner : f.owner = me) (at_x : f.codeAt = x)
    (native : precompile me = false) (native' : precompile x = false) (sane : Sane j f) (funds : f.value ≤ j.ledger.balance me) (code : j.ledger.code x = P.runtime)
    (tick : P.Ticks (blockTime j)) (at_ : P.At asked (account me (install me P.runtime j)) (.idle s) left)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H P.layout.risk asked) :
    ∃ b t, run j f = some b ∧ (∀ Q, Watched Q j (start j f) b) ∧ b.observed = [] ∧
      P.Meets asked (install me P.runtime j) {f with codeAt := me} s
        {b with pending := install me P.runtime b.pending} t ∧
      P.Ready asked me (install me P.runtime b.pending) t left := by
  simp only [Package.solitary,Bool.and_eq_true] at closed
  obtain ⟨⟨same,_⟩,some_⟩ := closed
  have ready : P.Ready asked me (install me P.runtime j) s left :=
    ⟨at_.code,at_.fixed _ rfl,at_.phase.2.1,at_.phase.2.2,at_.keyed _ rfl,at_.words,at_.brief,at_.quiet,tick⟩
  have img : image (start j f) = P.runtime := by
    change j.ledger.code f.codeAt = _
    rw [at_x]; exact code
  have entry : Seen P.runtime (places P.runtime P.runtime.length 0) (start j f).cpu.pc := by
    refine .inl ?_
    cases e : P.runtime with
    | nil => rw [e] at some_; contradiction
    | cons b bs =>
      change 0 ∈ if 0 < (b :: bs).length then 0 :: _ else []
      rw [ite_eq_left (show 0 < (b :: bs).length from Nat.succ_pos _)]
      exact List.mem_cons_self
  obtain ⟨o,t,ran,meets,after⟩ := cert ready (f := {f with codeAt := me}) ⟨owner,rfl,native,sane.small,sane.value,sane.data⟩ funds sane.ether chosen
    (twin_hashed (me := me) same (fun _ m => absurd m List.not_mem_nil) (p := start j f) img entry j _ |> fun h b m => known b (h b m)) safe
  obtain ⟨q,a,b,done⟩ := twin_walk (me := me) same (p := start j f) img entry
  have mine := run_eval ran
  rcases done with ⟨stop,_⟩ | ⟨e,left,_,stop,stop'⟩ | ⟨_,stop'⟩
  · cases stop
  · have out : o = close (install me P.runtime j) (host me P.runtime q) e left :=
      Option.some.inj (mine.symm.trans ((b.eval _).trans (halt stop' _)))
    rw [host_close] at out
    subst out
    refine ⟨_,t,a.run (by rw [at_x]; exact native') stop,fun Q => a.watched (.halt stop),?_,meets,after⟩
    change q.observations = []
    rw [a.seen]; rfl
  · have := (b.eval (install me P.runtime j)).symm.trans mine
    rw [eval,drive,stop'] at this
    contradiction

end Hence.Core.Sound
