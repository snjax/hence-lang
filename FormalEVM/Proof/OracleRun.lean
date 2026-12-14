import FormalEVM.Proof.OracleClient

namespace FormalEVM.Proof.OracleClient
open World World.Execution LibraryClient
open LibraryCall (fee grant child ticket declined)
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

/-- The only domain that needs evidence from the remote contract.
    Failed dispatch, insufficient gas and depth refusal are entirely local. -/
def Requested (sig : Nat) (a : Address) (j : State) (f : Frame) : Prop :=
  let p := prepared j f a
  accepts sig (Pure.input f) ∧ 89 ≤ f.gas ∧ fee p a ≤ p.env.gas ∧ j.depth + 1 ≤ 1024

def remote (a : Address) (j : State) (f : Frame) : Call :=
  ticket (prepared j f a) a f.data

def scope (sig : Nat) (a : Address) (j : State) (f : Frame) : Domain State :=
  fun s g => Requested sig a j f ∧ s = (remote a j f).entry ∧ g = (remote a j f).child

/-- All warmth changes in a successfully committed subtree are retained.
    Failure of the outer frame undoes those changes, but preserves its trace. -/
def afterChild (a : Address) (j : State) (f : Frame) (b : Outcome) : Outcome :=
  let p := prepared j f a
  let g := p.env.gas - fee p a - grant p a + b.gasLeft
  let post := {b.finish (j.touch a) with depth := j.depth}
  let trace := ⟨Kind.staticCall,child p a f.data,b.exit,b.gasLeft⟩ :: b.observed
  finish j post g b.exit.success (Calls.data b.exit) trace

/-- The oracle rule describes an arbitrary external result under the selected
    trust mode. No return value or callback behavior is postulated by ABI. -/
def model (sig : Nat) (a : Address) (rule : Rule State Observation) : Rule State Observation :=
  fun j f out =>
    if accepts sig (Pure.input f) then
      let p := prepared j f a
      if f.gas < 89 ∨ p.env.gas < fee p a then out = ⟨j,.exception,0,[]⟩
      else if j.depth + 1 > 1024 then out = refuse j (p.env.gas - fee p a) 29 []
      else
        let t := remote a j f
        ∃ b, rule t.entry t.child b ∧ b.pending.ledger = j.ledger ∧
          b.gasLeft ≤ t.child.gas ∧ (∀ o ∈ b.observed, o.frame.readOnly = true) ∧
          out = afterChild a j f b
    else out = refuse j f.gas 51 []

variable {sig : Nat} {a : Address} {j : State} {f : Frame}

theorem remote_frame :
    (remote a j f).child =
      ⟨a,a,f.owner,0,EVM.slice f.data 0 68,grant (prepared j f a) a,true⟩ ∧
    (remote a j f).entry = {j.touch a with depth := j.depth + 1} := ⟨rfl,rfl⟩

private theorem paid {b : Outcome} (loaded : j.ledger.code f.codeAt = guardedRuntime sig a)
    (ok : run (remote a j f).entry (remote a j f).child = some b) :
    eval j (resume (remote a j f) b) = some (afterChild a j f b) := by
  let t := remote a j f
  have same : b.pending.ledger = j.ledger := (readOnly ok rfl).1
  have post : (resume t b).journal.ledger = j.ledger := by
    simp only [resume,Calls.finishCall,Attempt.finish]
    split
    · exact same
    · rfl
  have code : image (resume t b) = guardedRuntime sig a := by
    rw [image,post]
    exact loaded
  exact result (m := LibraryCall.buffer f.data) (data := Calls.data b.exit)
    (ok := b.exit.success) code rfl rfl


/-- End-to-end refinement for every input, gas supply and depth. Evidence for
    the external body is required only when the opcode can actually enter it. -/
theorem execute {r : Registry State Observation} {dep : DSL.Dependency}
    (bound : sig < 2^32) (ordinary : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = guardedRuntime sig a)
    (checked : Evidence machine (scope sig a j f) r dep)
    (env : Assumptions machine (scope sig a j f) r dep) :
    ∃ out, run j f = some out ∧
      model sig a (fun s g b => run s g = some b ∧ summary r dep s g b) j f out := by
  unfold model
  split
  next hit =>
    let p := prepared j f a
    have boot := prepareHandler bound hit loaded
    have op : (image p)[p.cpu.pc]? = some 0xfa := by
      rw [show image p = guardedRuntime sig a from loaded]
      rfl
    have stk : p.cpu.stack = [p.env.gas,a.val,0,68,0,32] := rfl
    have arg : p.cpu.memory = LibraryCall.mem f.data := rfl
    dsimp only
    split
    next low =>
      refine ⟨_,run_of_path ordinary (Path.refl _) ?_,rfl⟩
      by_cases no : f.gas < 89
      · exact boot.low no j
      · exact boot.path (Nat.le_of_not_lt no) j _
          (LibraryCall.short op stk arg (low.resolve_left no) j)
    next enough =>
      have paidSetup := Nat.le_of_not_lt (fun h => enough (Or.inl h))
      have charged : ¬p.env.gas < fee p a := fun h => enough (Or.inr h)
      split
      next deep =>
        let q := declined p a f.data
        have refusePath : Path p q := by
          apply Path.one
          · rw [LibraryCall.execute op stk arg,ite_eq_right charged]
            exact ite_eq_left deep
          · change p.env.gas - fee p a - grant p a + grant p a < p.env.gas
            have := LibraryCall.grant_le p a
            have positive : 0 < fee p a := by unfold fee; split <;> decide
            omega
        refine ⟨_,run_of_path ordinary ((boot.path paidSetup).trans refusePath) ?_,rfl⟩
        have endPath := result (j := j) (p := q) (sig := sig) (a := a)
          (m := LibraryCall.buffer f.data) (ok := false) (data := []) loaded rfl rfl
        have gas : q.env.gas = p.env.gas - fee p a := Nat.sub_add_cancel (LibraryCall.grant_le p a)
        rw [gas] at endPath
        exact endPath
      next depth =>
        have requested : Requested sig a j f :=
          ⟨hit,paidSetup,Nat.le_of_not_lt charged,Nat.le_of_not_lt depth⟩
        let t := remote a j f
        have entered : Calls.beginCall p = .entered t := by
          rw [LibraryCall.dispatch op stk arg,ite_eq_right charged]
          exact ite_eq_right depth
        obtain ⟨total,cover⟩ := discharge _ _ _ _ checked env
        have active : scope sig a j f t.entry t.child := ⟨requested,rfl,rfl⟩
        obtain ⟨b,h⟩ := total _ _ active
        have ran : run t.entry t.child = some b := h.2
        have static := readOnly ran rfl
        have meter := metered ran
        exact ⟨_, run_of_path ordinary ((boot.path paidSetup).trans (Path.enter entered ran meter))
          (paid loaded ran), b, ⟨ran,cover _ _ _ active h⟩,static.1,meter,static.2,rfl⟩
  next bad =>
    exact ⟨_,run_of_path ordinary (Path.refl _) (guardedInvalid bound bad loaded),rfl⟩

end FormalEVM.Proof.OracleClient
