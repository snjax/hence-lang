import Hence.Market.Exact
import Hence.Market.Exact.Read
import Hence.Market.Exact.Send

/-! Sufficient gas and checked child calls for metered continuations.
    Each checker runs only the indicated child. The postcondition can depend
    on its exact answer, new storage and retained gas. -/
namespace Hence.Market.Exact.Sufficient
open World World.Execution
attribute [local irreducible] run project
set_option maxRecDepth 30000

def Ensures (post : Outcome → Prop) (ans : Option Outcome) :=
  ∃ o, ans = some o ∧ post o

def Rejected (j : State) (o : Outcome) := o.exit = .reverted [] ∧ o.pending = j

theorem reject {j : State} {p : Process} {fee : Nat} (pass : decide (fee ≤ p.env.gas) = true) :
    Ensures (Rejected j) (Gate.rejected j p fee) := by
  rw [Gate.rejected,ite_eq_right (Nat.not_lt.mpr (of_decide_eq_true pass))]
  exact ⟨_,rfl,rfl,rfl⟩

private def reverted : Exit → Bool
  | .reverted _ => true
  | _ => false

private theorem isRevert {e : Exit} (h : reverted e = true) : ∃ bs, e = .reverted bs := by
  cases e <;> simp [reverted] at h ⊢

private def tokenCall (p : Process) (x : Address) (r : Transfer.Request) (ret : Nat)
    (tail : List Nat) (test : Process → Outcome → Bool) : Bool :=
  let q := Token.ready p x r ret tail
  decide (Token.cost p r ≤ p.env.gas ∧ Transfer.fee q x ≤ q.env.gas ∧ q.journal.depth+1 ≤ 1024) &&
    (run (Transfer.entry q x) (Transfer.child q x r)).any (test q)

def transfer (p : Process) (x : Address) (r : Transfer.Request) (ret : Nat)
    (tail : List Nat) (ok : Process → Bool) : Bool :=
  tokenCall p x r ret tail fun q a =>
    decide (Wire.decode .bool a.exit = .value 1 ∧ 49 ≤ (Transfer.finish q x r (ret::tail) a).env.gas) &&
      ok (Token.resumed p x r ret tail a)

/-- An exceptional halt, depth refusal or malformed reply cannot stand in for REVERT. -/
def transferReverted (p : Process) (x : Address) (r : Transfer.Request) (ret : Nat)
    (tail : List Nat) : Bool :=
  tokenCall p x r ret tail fun q a =>
    reverted a.exit && decide (46 ≤ (Transfer.finish q x r (ret::tail) a).env.gas)

def query (p : Process) (x : Address) (n ret : Nat) (xs : List Nat) (ok : Process → Bool) :=
  let q := Query.ready p
  decide (StaticRead.fee q x ≤ q.env.gas ∧ q.journal.depth+1 ≤ 1024) &&
    (run (Query.entry p x) (Query.child p x)).any fun a =>
      (PeerCall.result a.exit).isSome &&
      decide (38 ≤ (Query.finish p x n ret xs a).env.gas) && ok (Query.back p x n ret xs a)

private def payment (p : Process) (target : Address) (n : Nat) (test : Outcome → Bool) :=
  decide (¬ Send.invalid p target n ∧ ¬ Send.denied p n) &&
    (run (Send.entry p target n) (Send.child p target n)).any test

/-- A stipend payment to a non-precompile, code-free address. -/
def send (p : Process) (target : Address) (n : Nat) (xs : List Nat)
    (ok : Process → Bool) :=
  !Calls.precompile target && p.journal.ledger.code target == [] &&
    payment p target n fun a =>
      let q := Send.finish p target n xs a
      a.exit.success && decide (16 ≤ q.env.gas) && ok (Send.proceed q xs)

def sendReverted (p : Process) (target : Address) (n : Nat) (xs : List Nat) :=
  payment p target n fun a =>
    reverted a.exit && decide (21 ≤ (Send.finish p target n xs a).env.gas)

variable {post : Outcome → Prop} {j : State} {p : Process} {x : Address}
    {r : Transfer.Request} {n ret : Nat} {xs : List Nat}
    {ok : Process → Bool} {k : Process → Option Outcome}

theorem transfer_sound (pass : transfer p x r ret xs ok = true)
    (next : ∀ q, ok q = true → Ensures post (k q)) :
    Ensures post (Exact.token j p x r ret xs k) := by
  simp only [transfer,tokenCall,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at pass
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

theorem send_sound (pass : send p x n xs ok = true)
    (next : ∀ q, ok q = true → Ensures post (k q)) :
    Ensures post (Exact.send j p x n xs k) := by
  simp only [send,payment,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at pass
  obtain ⟨_,⟨valid,paid⟩,a,ran,⟨success,gas⟩,cont⟩ := pass
  simp only [Exact.send,valid,paid,↓reduceIte,ran,Option.bind_some,success]
  rw [low,ite_eq_right (Nat.not_lt.mpr gas)]
  exact next _ cont

theorem transferReverted_sound (pass : transferReverted p x r ret xs = true) :
    Ensures (Rejected j) (Exact.token j p x r ret xs k) := by
  simp only [transferReverted,tokenCall,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨gas,a,ran,failed,tail⟩ := pass
  obtain ⟨head,call,room⟩ := of_decide_eq_true gas
  obtain ⟨_,error⟩ := isRevert failed
  simp only [Exact.token,Nat.not_lt.mpr head,Nat.not_lt.mpr call,Nat.not_lt.mpr room,
    ↓reduceIte,ran,Option.bind_some,error,Wire.decode,reduceCtorEq]
  exact reject tail

theorem sendReverted_sound (pass : sendReverted p x n xs = true) :
    Ensures (Rejected j) (Exact.send j p x n xs k) := by
  simp only [sendReverted,payment,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨gas,a,ran,failed,tail⟩ := pass
  obtain ⟨valid,paid⟩ := of_decide_eq_true gas
  obtain ⟨_,error⟩ := isRevert failed
  simp only [Exact.send,valid,paid,↓reduceIte,ran,Option.bind_some,error,Exit.success,Bool.false_eq_true]
  exact reject tail

end Hence.Market.Exact.Sufficient
