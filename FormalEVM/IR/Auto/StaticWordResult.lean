import FormalEVM.IR.Auto.StaticWord

/-! Inversion of a checked one-word STATICCALL. Successful continuation
    requires an actual child, a decodable reply and a paid return path. -/
namespace FormalEVM.IR.Auto.StaticWord
open World World.Execution
set_option maxRecDepth 12000

variable {j : State} {q : Process} {target : Address} {args : Bytes} {xs : List Nat}
  {k : Continuation} {o : Outcome}

private theorem settle_success {ex : Exit} (eq : settle j q xs ex k = some o)
    (ok : o.exit.success = true) :
    ∃ n, PeerCall.result ex = some n ∧ 27 ≤ q.env.gas ∧ k (PeerCall.proceed q xs) n = some o := by
  unfold settle at eq
  split at eq
  · split at eq <;> cases eq <;> contradiction
  next n word =>
    split at eq
    · cases eq; contradiction
    next paid => exact ⟨n,word,Nat.le_of_not_lt paid,eq⟩

theorem invoke_success (eq : invoke j q target args xs k = some o) (ok : o.exit.success = true) :
    ∃ a n, run (StaticRead.entry q target) (StaticRead.child q target args) = some a ∧
      PeerCall.result a.exit = some n ∧
      let b := StaticRead.finish q target args xs a
      27 ≤ b.env.gas ∧ k (PeerCall.proceed b xs) n = some o := by
  unfold invoke at eq
  split at eq
  · cases eq; contradiction
  split at eq
  · obtain ⟨n,word,_⟩ := settle_success eq ok
    cases word
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨n,word,paid,finish⟩ := settle_success eq ok
  exact ⟨a,n,ran,word,paid,finish⟩

end FormalEVM.IR.Auto.StaticWord
