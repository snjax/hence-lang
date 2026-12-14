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

/-- The expression evaluator may warm the same key repeatedly, or two
    different keys. Keep the exact warm set in either case. -/
def Executed (c : Bytes) (live : LP.Scope) (e : Storage.Env) (i : Input) (op : Op)
    (st : Storage.State) (s : DSL.State) (result : DSL.Outcome × DSL.State) :=
  match op with
  | .split f => Split.Realization c live e i f st s result
  | .formula _ f =>
    let t := Eval.reads i st f
    let n := f.value s (arg i 4) (arg i 36)
    result = observed s n ∧ n < modulus ∧ LP.Represents live t s ∧
      t.current = st.current ∧ t.logs = st.logs ∧
      Finished c i e st LP.reserve false (write 32 n) t
  | _ => LP.Realization c live e i (action op) st s result

theorem realize {pc g : Nat} (op : Op) (fits : op.fits g = true)
    (issue : op.indexed = true → DSL.LP.supply s = g)
    (body : IR.Ledger.bind (image client) pc g op = true)
    (entry : Reached (image client) i e st 512 ⟨finish client pc op,stack i op,[]⟩ st)
    (who : e.caller < 2^160) (clean : op.Clean (arg i 4) (arg i 36))
    (v : DSL.LP.Valid s) (rep : LP.Represents live st s) (sep : LP.Separate live)
    (used : LP.Uses live e i (action op)) :
    Executed (image client) live e i op st s
      (op.effect s e.caller (arg i 4) (arg i 36) (arg i 68) e.static) := by
  let f := fragment client
  cases op with
  | split t =>
    simp only [IR.Ledger.bind,Bool.and_eq_true] at body
    change _ ∧ _ at clean
    exact Split.realize body.2 f.rejectValid f.emitValid fits (issue rfl)
      who clean.1 clean.2 v rep entry
  | formula pair term =>
    simp only [IR.Ledger.bind,Bool.and_eq_true,decide_eq_true_eq] at body
    obtain ⟨⟨⟨_,check⟩,edge⟩,peak,budget⟩ := body
    have same := issue rfl
    have computed := Eval.path (pc := pc + Operands.size pair) (f := term)
      (pair := pair) (tail := []) v same clean fits check (by simpa using peak) rep entry
    have atReply := computed.fixed (Storage.Path.ofPure (follow edge (by simp)))
    have beginReply := atReply.fixed (Storage.Path.ofPure
      (IR.Ledger.enter (pc := 13) (c := image client) rfl (by simp)))
    have clear := Eval.unchanged i st term
    refine ⟨rfl,(Term.bounded v same (arg i 4) (arg i 36) (pair := pair) (e := term) fits).2,
      rep.same clear.1,clear.1,clear.2,?_⟩
    exact beginReply.reply (len := 0) (fee := 6) (tail := [])
      f.replyValid rfl (by decide) (by simp; rfl) (by unfold LP.reserve;omega)
  | total => exact LP.totalSupply f.toShared entry v rep
  | balance => exact LP.balanceOfClean f.toShared entry clean v rep
  | allowance => exact LP.allowance f.toShared entry v rep used
  | approve => exact LP.approve f entry v rep sep used
  | send => exact LP.transferClean f.toShared entry clean v rep who
  | spend =>
    change _ ∧ _ at clean
    exact LP.transferFromClean f entry clean.1 clean.2 v rep sep used
  | word n =>
    exact LP.RealizationFrom.success (of_decide_eq_true fits) v rep .none
      (LP.reply f.toShared entry (.inl rfl) (by decide))

/-- A valid ABI request that fails a precondition is still a request to
    this method. The first failing branch determines its exact gas threshold. -/
def Satisfied (d : Scheme) (m : Entry) (c : Bytes) (live : LP.Scope) (e : Storage.Env)
    (i : Input) (st : Storage.State) (s : DSL.State) (result : DSL.Outcome × DSL.State) :=
  if m.allowed e.caller (arg i 4) (arg i 36) (arg i 68) then
    Executed c live e i m.op st s result
  else result = DSL.LP.failed .empty s ∧ entryFee d m i e + 5 ≤ 512 ∧
    ∀ gas, Storage.run c i e gas st = Region.denied st (entryFee d m i e + 5) gas

def Matches (d : Scheme) (c : Bytes) (live : LP.Scope) (i : Input) (e : Storage.Env)
    (st : Storage.State) (s : DSL.State) :=
  (∃ m, Accepts d i m ∧ (∀ n, Accepts d i n → n = m) ∧ ∃ out t,
    (∀ o u, d.contract.admits m.name
      {sender := e.caller, read := s, static := e.static,
       args := m.op.arguments (arg i 4) (arg i 36) (arg i 68)} [] o u ↔ (o,u) = (out,t)) ∧
      d.Fixed t ∧ Satisfied d m c live e i st s (out,t)) ∨
  ((∀ m, ¬ Accepts d i m) ∧ ∃ cost, cost ≤ 512 ∧ ∀ gas,
    Storage.run c i e gas st = Region.denied st cost gas)

def Runtime (d : Scheme) (c : Bytes) := ∀ (live : LP.Scope) (i : Input)
    (e : Storage.Env) (st : Storage.State) (s : DSL.State), e.caller < 2^160 →
    DSL.LP.Valid s → d.Fixed s → LP.Represents live st s → LP.Separate live →
    (∀ m, Accepts d i m → LP.Uses live e i (action m.op)) → Matches d c live i e st s

theorem runtime (ok : d.check = true) (checked : r.check d client = true) :
    Runtime d (image client) := by
  intro live i e st s who v fixed rep sep used
  by_cases h : ∃ m, Accepts d i m
  · obtain ⟨m,legal⟩ := h
    have equiv := fun o u => admits_iff (z := arg i 68) (out := o) (t := u) (static := e.static) ok legal.1
      v fixed who legal.2.2.2 (read_lt 32 _) (read_lt 32 _)
    cases pass : m.allowed e.caller (arg i 4) (arg i 36) (arg i 68) with
    | true =>
      simp only [pass,↓reduceIte] at equiv
      refine .inl ⟨m,legal,fun _ hn => Table.unique checked hn legal,_,_,equiv,fixed_next fixed m.op,?_⟩
      rw [Satisfied,ite_eq_left pass]
      exact realize m.op ((Scheme.checked ok).2.2 m legal.1).1
        (fixed m legal.1) (((Table.checked checked).2.2.2 m legal.1).2.2.2.2)
        (Table.accept ok checked legal e st pass) who legal.2.2.2 v rep sep (used m legal)
    | false =>
      simp only [pass,Bool.false_eq_true,↓reduceIte] at equiv
      refine .inl ⟨m,legal,fun _ hn => Table.unique checked hn legal,_,s,equiv,fixed,?_⟩
      rw [Satisfied,pass]
      exact ⟨rfl,Table.refuse ok checked legal e st pass⟩
  have bad : ∀ m, ¬ Accepts d i m := fun m ok => h ⟨m,ok⟩
  exact .inr ⟨bad,Table.deny ok checked bad e st⟩

end FormalEVM.Proof.Ledger
