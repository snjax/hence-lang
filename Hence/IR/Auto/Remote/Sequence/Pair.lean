import Hence.IR.Auto.Remote.Sequence.Domain

/-! Cover two independent ABI index arguments without a canonical-input
    premise. Repeated indices are a separate input class. -/
namespace Hence.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed

variable {σ : Type} {i : Input} {e : Storage.Env}
  {data : Nat → Nat} {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ}
  {s : Storage.State} {t : Trace} {prog : DSL.Fixed.Flow (Result σ)}
  {left right reject : Nat}

theorem atDistinct :
    Trace.eval data i e clock logs Q
      (.op (.next (.push 1 left))
       (.op (.next .input)
       (.op (.next (.push 1 right))
       (.op (.next .input)
       (.op (.next (.binary .eq))
       (.op (.next (.push 1 reject))
       (.branch reject t .revert))))))) [] s [] prog ↔
    if data right = data left then prog = .fail else t.eval data i e clock logs Q [] s [] prog := by
  by_cases ok : data right = data left <;>
    simp [Trace.eval,safeOp,WP.Op.exec,EmitOp.eval,Checked.Plain.word,Proof.flag_zero,ok,Ne.symm]

def pairWords (w : Nat → Nat) (x y u v : Nat) := replaceWord (replaceWord w x u) y v

def pair {σ : Type} (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (t : Trace) (x y u v : Nat) : Prop :=
  ∀ (j : World.Execution.State) (f : World.Frame) (a : σ) (s : Storage.State),
    s.logs = j.ledger.state.logs → pre a s →
    ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval (pairWords data x y u v) (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val j.ledger.state.logs (Agrees encode d.header s) [] s []
        (admitted d a j f (pairWords data x y u v))

def distinct (limit u v : Nat) := u < limit ∧ v < limit ∧ u ≠ v

theorem ofPair {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    {d : Endpoint σ} {x y limit : Nat}
    (denied : ∀ u v, u < 2^256 → v < 2^256 → ¬ distinct limit u v → pair pre encode d t x y u v)
    (ok : ∀ u v, distinct limit u v → pair pre encode d t x y u v) :
    Implements pre encode d t := by
  intro j f a s history ready
  apply viaWord x
  intro data bound u hu
  let w := replaceWord data x u
  have hv : w y < 2^256 := by
    unfold w replaceWord
    split <;> first | exact hu | apply bound
  have same : pairWords data x y u (w y) = w := by
    funext k
    change replaceWord w y (w y) k = w k
    by_cases h : k = y <;> simp [replaceWord,h]
  have p : pair pre encode d t x y u (w y) := by
    by_cases h : distinct limit u (w y)
    · exact ok u (w y) h
    exact denied u (w y) hu hv h
  have proof := p j f a s history ready data bound
  rw [same] at proof
  exact proof

/-- Distribute the two exhaustive input cases over an aligned method/trace list.
The write check also enforces equal lengths, including an empty tail. -/
theorem ofPairs {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    {ds : List (Endpoint σ)} {ts : List Trace} {x y limit : Nat}
    (writes : obligations (fun d _ => d.header.view = false) ds ts)
    (denied : ∀ u v, u < 2^256 → v < 2^256 → ¬ distinct limit u v →
      obligations (fun d t => pair pre encode d t x y u v) ds ts)
    (ok : ∀ u v, distinct limit u v →
      obligations (fun d t => pair pre encode d t x y u v) ds ts) :
    obligations (Semantics pre encode) ds ts := by
  induction ds generalizing ts with
  | nil => cases ts <;> exact writes
  | cons d ds ih =>
    cases ts with
    | nil => exact writes
    | cons t ts =>
      obtain ⟨write,rest⟩ := writes
      exact addWrite ⟨write, ofPair (x := x) (y := y) (limit := limit)
        (fun i j a b h => And.left (denied i j a b h)) (fun i j h => And.left (ok i j h))⟩
        (ih rest (fun i j a b h => And.right (denied i j a b h)) (fun i j h => And.right (ok i j h)))

end Hence.IR.Auto.FrameProof.Remote.Sequence
