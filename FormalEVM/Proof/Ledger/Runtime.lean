import FormalEVM.IR.Ledger.Dispatch
import FormalEVM.LP.Spend
import FormalEVM.LP.Views

namespace FormalEVM.Proof.Ledger
open EVM IR DSL.Ledger IR.Ledger
open Token (arg)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

variable {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}
  {d : Scheme} {live : LP.Scope} {client : Bytes} {r : Table}

theorem realize (op : Op) (fits : op.fits = true)
    (entry : Reached (image client) i e st 512 ⟨finish client op,stack i op,[]⟩ st)
    (who : e.caller < 2^160) (clean : op.Clean (arg i 4) (arg i 36))
    (v : DSL.LP.Valid s) (rep : LP.Represents live st s) (sep : LP.Separate live)
    (used : LP.Uses live e i (action op)) :
    LP.Realization (image client) live e i (action op) st s
      (op.effect s e.caller (arg i 4) (arg i 36) (arg i 68) e.static) := by
  let f := fragment client
  cases op with
  | total => exact LP.totalSupply f.toShared entry v rep
  | balance => exact LP.balanceOfClean f.toShared entry clean v rep
  | allowance => exact LP.allowance f.toShared entry v rep used
  | approve => exact LP.approve f entry v rep sep used
  | send => exact LP.transferClean f.toShared entry clean v rep who
  | spend =>
    change _ ∧ _ at clean
    exact LP.transferFromClean f entry clean.1 clean.2 v rep sep used
  | word n =>
    exact .success (of_decide_eq_true fits) v rep .none
      (LP.reply f.toShared entry (.inl rfl) (by decide))

def Matches (d : Scheme) (c : Bytes) (live : LP.Scope) (i : Input) (e : Storage.Env)
    (st : Storage.State) (s : DSL.State) :=
  (∃ m, Accepts d i m ∧ (∀ n, Accepts d i n → n = m) ∧ ∃ out t,
    (∀ o u, d.contract.admits m.name
      {sender := e.caller, read := s, static := e.static,
       args := m.op.arguments (arg i 4) (arg i 36) (arg i 68)} [] o u ↔ (o,u) = (out,t)) ∧
      LP.Realization c live e i (action m.op) st s (out,t)) ∨
  ((∀ m, ¬ Accepts d i m) ∧ ∃ cost, cost ≤ 512 ∧ ∀ gas,
    Storage.run c i e gas st = Region.denied st cost gas)

def Runtime (d : Scheme) (c : Bytes) := ∀ (live : LP.Scope) (i : Input)
    (e : Storage.Env) (st : Storage.State) (s : DSL.State), e.caller < 2^160 →
    DSL.LP.Valid s → LP.Represents live st s → LP.Separate live →
    (∀ m, Accepts d i m → LP.Uses live e i (action m.op)) → Matches d c live i e st s

theorem runtime (ok : d.check = true) (checked : r.check d client = true) :
    Runtime d (image client) := by
  intro live i e st s who v rep sep used
  by_cases h : ∃ m, Accepts d i m
  · obtain ⟨m,legal⟩ := h
    have body := realize m.op ((Scheme.checked ok).2.2 m legal.1).1
      (Table.accept checked legal e st) who legal.2.2.2 v rep sep (used m legal)
    exact .inl ⟨m,legal,fun _ hn => Table.unique checked hn legal,_,_,
      fun _ _ => admits_iff ok legal.1 v who legal.2.2.2 (read_lt 32 _) (read_lt 32 _), body⟩
  have bad : ∀ m, ¬ Accepts d i m := fun m ok => h ⟨m,ok⟩
  exact .inr ⟨bad,Table.deny checked bad e st⟩

end FormalEVM.Proof.Ledger
