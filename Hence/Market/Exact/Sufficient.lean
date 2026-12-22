import Hence.Market.Exact
import Hence.Market.Exact.Read

/-! Sufficient gas and successful child calls for metered continuations.
    Each checker runs only the indicated child. The postcondition can depend
    on its exact answer, new storage and retained gas. -/
namespace Hence.Market.Exact.Sufficient
open World World.Execution
attribute [local irreducible] run project
set_option maxRecDepth 30000

def Ensures (post : Outcome → Prop) (ans : Option Outcome) :=
  ∃ o, ans = some o ∧ post o

def transfer (p : Process) (x : Address) (r : Transfer.Request) (ret : Nat)
    (tail : List Nat) (ok : Process → Bool) : Bool :=
  let q := Token.ready p x r ret tail
  decide (Token.cost p r ≤ p.env.gas ∧ Transfer.fee q x ≤ q.env.gas ∧ q.journal.depth+1 ≤ 1024) &&
    (run (Transfer.entry q x) (Transfer.child q x r)).any fun a =>
      decide (Wire.decode .bool a.exit = .value 1 ∧ 49 ≤ (Transfer.finish q x r (ret::tail) a).env.gas) &&
        ok (Token.resumed p x r ret tail a)

def query (p : Process) (x : Address) (n ret : Nat) (xs : List Nat) (ok : Process → Bool) :=
  let q := Query.ready p
  decide (StaticRead.fee q x ≤ q.env.gas ∧ q.journal.depth+1 ≤ 1024) &&
    (run (Query.entry p x) (Query.child p x)).any fun a =>
      (PeerCall.result a.exit).isSome &&
      decide (38 ≤ (Query.finish p x n ret xs a).env.gas) && ok (Query.back p x n ret xs a)

variable {post : Outcome → Prop} {j : State} {p : Process} {x : Address}
    {r : Transfer.Request} {n ret : Nat} {xs : List Nat}
    {ok : Process → Bool} {k : Process → Option Outcome}

theorem transfer_sound (pass : transfer p x r ret xs ok = true)
    (next : ∀ q, ok q = true → Ensures post (k q)) :
    Ensures post (Exact.token j p x r ret xs k) := by
  simp only [transfer,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at pass
  obtain ⟨⟨head,call,room⟩,a,ran,⟨answer,tail⟩,cont⟩ := pass
  simp only [Exact.token,low,Nat.not_lt.mpr head,Nat.not_lt.mpr call,
    Nat.not_lt.mpr room,↓reduceIte,ran,Option.bind_some,answer]
  rw [ite_eq_right (Nat.not_lt.mpr tail)]
  exact next _ cont

theorem query_sound (pass : query p x n ret xs ok = true)
    (next : ∀ q, ok q = true → Ensures post (k q)) :
    Ensures post (Exact.query j p x n ret xs k) := by
  simp only [query,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at pass
  obtain ⟨⟨call,room⟩,a,ran,⟨answer,tail⟩,cont⟩ := pass
  simp only [Exact.query,low,Nat.not_lt.mpr call,Nat.not_lt.mpr room,
    ↓reduceIte,ran,Option.bind_some,answer]
  rw [ite_eq_right (Nat.not_lt.mpr tail)]
  exact next _ cont

end Hence.Market.Exact.Sufficient
