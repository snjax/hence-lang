import PoolPayments

/-! Joint interpretation of the pool and its two assets in one EVMLean
    account map. Account scopes are only needed for a spec-level claim.
    Pool.complete and Pool.message run the bytecode without them. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (StorageRep Custody Method Decodes Committed PoolLogs held)
open FormalEVM.V1.View (Query)
open FormalEVM.DSL.Examples.V1 (replies)
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

structure Agreement (ka kb : Token.Scope) (s : State) (z a b : DSL.State) : Prop where
  valid : Custody z a b
  rep : StorageRep (Slots.project s) z
  first : Book ka s.accountMap 30 a
  second : Book kb s.accountMap 40 b

def inputs (s : State) (m : Method) (z : DSL.State) : DSL.Context :=
  {args := V1.arguments (Pure.input s) m, sender := s.executionEnv.source.val,
   read := z, static := !s.executionEnv.perm}

def responses : Method → List DSL.Reply
  | .totalShares | .balanceOf | .reservesA | .reservesB => []
  | _ => replies

def Step (s : State) (m : Method) (z : DSL.State) :=
  DSL.Examples.V1.admits (V1.method m).name (inputs s m z) (responses m)

def encoded (m : Method) (n : Nat) := if m = .seed then [] else write 32 n

def ChildReceipt (asset : Nat) (name : String) (args : List Nat) (a a' : DSL.State)
    (start finish : List Storage.Log) : Prop :=
  ∃ events, DSL.Examples.Token.admits name {args,sender := 256,read := a} []
      ⟨.success 1,events⟩ a' ∧ Token.Trace {self := asset} {logs := start} events finish

def Children (out : DSL.Outcome) (a b a' b' : DSL.State)
    (start finish : List Storage.Log) : Prop :=
  match out.trace with
  | [] => start = finish
  | [.call 30 m xs (.certified "Token") .closed (.returned 1),
     .call 40 n ys (.certified "Token") .closed (.returned 1), .log ..] =>
      ∃ mid, ChildReceipt 30 m.name xs a a' start mid ∧ ChildReceipt 40 n.name ys b b' mid finish
  | [.call 40 m xs (.certified "Token") .closed (.returned 1),
     .call 30 n ys (.certified "Token") .closed (.returned 1), .log ..] =>
      ∃ mid, ChildReceipt 40 m.name xs b b' start mid ∧ ChildReceipt 30 n.name ys a a' mid finish
  | _ => False

/-- The returned word (or empty seed result), pool and token logs,
    both post-state asset books, reserves and undeclared surpluses. -/
def Receipt (ka kb : Token.Scope) (s : State) (z a b : DSL.State)
    (m : Method) (t : State) (data : ByteArray) : Prop :=
  ∃ out next a' b' n middle emitted,
    Step s m z out next ∧ out.result = .success n ∧ data.data.toList = encoded m n ∧
    Committed out a b a' b' ∧ Children out a b a' b' (journal s) middle ∧
    PoolLogs 256 out.logs emitted ∧ journal t = middle ++ emitted ∧
    t.executionEnv = s.executionEnv ∧ Agreement ka kb t next a' b' ∧
    held a' - next (.scalar "reserveA") = held a - z (.scalar "reserveA") ∧
    held b' - next (.scalar "reserveB") = held b - z (.scalar "reserveB")

variable {ka kb : Token.Scope} {s t : State} {z a b : DSL.State}
  {q : Query} {data : ByteArray} {st : Storage.State}

theorem finalRep (h : Slots.Mirror t st) (rep : StorageRep st z) :
    StorageRep (Slots.project t) z := represented h ⟨rfl,rfl⟩ rep

theorem Agreement.read (h : Agreement ka kb s z a b)
    (ok : Decodes q.method (Pure.input s)) :
    Step s q.method z ⟨.success (q.value (Pure.input s) z),[]⟩ z := by
  have user := s.executionEnv.source.isLt
  have rep := h.rep
  have live := h.valid.pool
  cases q with
  | a => exact (V1.reservesA_success live user (Nat.lt_trans rep.a (by decide))).mpr ⟨rfl,rfl⟩
  | b => exact (V1.reservesB_success live user (Nat.lt_trans rep.b (by decide))).mpr ⟨rfl,rfl⟩
  | shares => exact (V1.totalShares_iff live user).mpr ⟨rfl,rfl⟩
  | units =>
    have addr : V1.arg (Pure.input s) 4 >>> 160 = 0 := (V1.clean_iff _ _).mp ok.2.2 rfl
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at addr
    exact (V1.balanceOf_iff live user addr).mpr ⟨rfl,rfl⟩

theorem readOnly.sound (h : readOnly s (Slots.project s) z q (.ok (.success t data)))
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (ok : Decodes q.method (Pure.input s)) :
    Receipt ka kb s z a b q.method t data := by
  unfold readOnly at h
  dsimp only [Answer] at h
  split at h
  · contradiction
  obtain ⟨_,_,eq,bytes,_,same,hist⟩ := h
  cases eq
  have post : StorageRep (q.after (Pure.input s) (Slots.project s)) z := by
    cases q <;> simp only [Query.after] <;> try exact model.rep.stable rfl rfl rfl
    split <;> exact model.rep.stable rfl rfl rfl
  have logs : (q.after (Pure.input s) (Slots.project s)).logs = journal s := by
    cases q <;> simp only [Query.after] <;> try rfl
    split <;> rfl
  refine ⟨_,z,a,b,_,journal s,[],model.read ok,rfl,?_,⟨rfl,rfl⟩,rfl,.none,?_,same.env,
    ⟨model.valid,finalRep hist post,?_,?_⟩,rfl,rfl⟩
  · cases q <;> exact bytes
  · rw [List.append_nil]; exact hist.logs.symm.trans logs
  · exact model.first.same (same.other 30 (by rw [mounted.self];decide))
  · exact model.second.same (same.other 40 (by rw [mounted.self];decide))

end FormalEVM.Bridge.ERC20.Pool
