import FormalEVM.Stable.Cycle

namespace FormalEVM.Stable.Cycle.Volume
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 12000

/-- A wallet can compute these amounts using only Exchange events.
    Quantities are in the native unit of each ERC-20. -/
structure Fill where
  trader : Nat
  input : Nat
  output : Nat
  paid : Nat
  got : Nat
  deriving DecidableEq, Repr

def event : EVM.Storage.Log → Option Fill
  | ⟨pool,[topic,trader,input,output],data⟩ =>
    if pool = 257 ∧ topic = swapTopic then
      some ⟨trader,input,output,EVM.read 32 (data.take 32),EVM.read 32 ((data.drop 32).take 32)⟩
    else none
  | _ => none

def fills : List Invocation → State → List Outcome → List Fill
  | i::rest,j,r::rs =>
    let logs := r.pending.ledger.state.logs.drop (i.enter j).ledger.state.logs.length
    let here := if i.frame.owner = 257 then logs.filterMap event else []
    here ++ fills rest r.pending rs
  | _,_,_ => []

def trades (calls : List Invocation) (j : State) (receipts : List Outcome) (i n : Nat) :=
  fills ((calls.drop i).take n) (atIndex j receipts i) ((receipts.drop i).take n)

def paid (es : List Fill) (coin : Nat) :=
  (es.map fun e => if e.input = coin then e.paid else 0).sum

def got (es : List Fill) (coin : Nat) :=
  (es.map fun e => if e.output = coin then e.got else 0).sum

structure Matches (es : List Fill) (log : List DSL.Effect) : Prop where
  count : log.length = 3 * es.length
  expenses : ∀ a, sent log a = paid es a
  income : ∀ a, received log a = got es a

variable {es fs : List Fill} {log more : List DSL.Effect} {k : Scopes} {j final : State}
  {i n : Nat} {z last : System} {calls : List Invocation} {receipts : List Outcome}

theorem Matches.nil : Matches [] [] := ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem Matches.append (a : Matches es log) (b : Matches fs more) :
    Matches (es ++ fs) (log ++ more) := by
  refine ⟨by simp [a.count,b.count,Nat.mul_add],?_,?_⟩
  · intro coin
    simpa only [sent,paid,List.map_append,List.sum_append] using
      congr (congrArg (fun x y : Nat => x + y) (a.expenses coin)) (b.expenses coin)
  · intro coin
    simpa only [received,got,List.map_append,List.sum_append] using
      congr (congrArg (fun x y : Nat => x + y) (a.income coin)) (b.income coin)

private theorem whole (n : Nat) (tail : EVM.Bytes) :
    (EVM.write 32 n ++ tail).take 32 = EVM.write 32 n ∧
    (EVM.write 32 n ++ tail).drop 32 = tail := by
  have len : (EVM.write 32 n).length = 32 := by simp
  exact ⟨len ▸ List.take_left (l₁ := EVM.write 32 n) (l₂ := tail),
    len ▸ List.drop_left (l₁ := EVM.write 32 n) (l₂ := tail)⟩

theorem exchange (trader input output fee : Nat) (a b : EVM.Bytes) :
    event (swapLog 257 trader input output (EVM.read 32 a) (EVM.read 32 b) fee) =
      some ⟨trader,input,output,EVM.read 32 a,EVM.read 32 b⟩ := by
  simp only [swapLog,event,ite_true,eq_self,and_self,List.append_assoc,(whole _ _).1,(whole _ _).2,
    EVM.read_write,Nat.mod_eq_of_lt (EVM.read_lt ..)]

private theorem transfer (coin sender dest x : Nat) :
    event (transferLog coin sender dest x) = none := by
  simp only [event,transferLog]

private theorem decodeMatches (trader : Nat) (ls : List EVM.Storage.Log)
    (ok : decode trader ls = some log) : Matches (ls.filterMap event) log := by
  match ls with
  | [] =>
    cases Option.some.inj ok
    exact .nil
  | [a,b,c,e] =>
    simp only [decode] at ok
    split at ok
    next yes =>
      obtain ⟨ha,hb,hc,he⟩ := yes
      cases Option.some.inj ok
      rw [ha,hc,he,hb]
      simp only [List.filterMap_cons,seedLog,event,List.filterMap_nil]
      exact .nil
    next => contradiction
  | [a,b,e] =>
    simp only [decode,Option.pure_def] at ok
    split at ok
    next yes =>
      obtain ⟨ha,hb,he⟩ := yes
      cases Option.some.inj ok
      have one := (congrArg event ha).trans (transfer ..)
      have two := (congrArg event hb).trans (transfer ..)
      have fill := (congrArg event he).trans (exchange ..)
      simp only [List.filterMap_cons,one,two,fill,List.filterMap_nil]
      refine ⟨rfl,?_,?_⟩ <;> intro coin <;>
        simp [sent,received,paid,got,pulled,pushed]
    next => contradiction
  | [_] | [_,_] | _::_::_::_::_::_ => simp [decode] at ok

/-- The counts and the sums obtained by scan of pool events agree
    exactly with both decoded ERC-20 transfers in every receipt. -/
theorem exactAmounts (ok : statement calls j receipts = some log) :
    Matches (fills calls j receipts) log := by
  induction calls generalizing j receipts log with
  | nil =>
    cases receipts with
    | nil =>
      cases Option.some.inj ok
      exact .nil
    | cons => contradiction
  | cons i calls ih =>
    cases receipts with
    | nil => contradiction
    | cons r rs =>
      cases one : extract (i.enter j) i.frame r with
      | none => simp [statement,one] at ok
      | some now =>
        cases rest : statement calls r.pending rs with
        | none => simp [statement,one,rest] at ok
        | some later =>
          simp [statement,one,rest] at ok
          subst log
          simp only [fills]
          apply Matches.append _ (ih rest)
          unfold extract at one
          split at one
          next owner =>
            rw [ite_eq_left owner]
            exact decodeMatches _ _ one
          next other =>
            cases Option.some.inj one
            rw [ite_eq_right other]
            exact .nil

theorem count (ok : slice calls j receipts i n = some log) :
    log ≠ [] ↔ trades calls j receipts i n ≠ [] := by
  have size : log.length = 3 * (trades calls j receipts i n).length := (exactAmounts ok).count
  simp only [← List.length_pos_iff]
  omega

/-- A nonempty sequence of observed Exchange events loses at least one
    native unit in at least one coin, aggregated across all traders. -/
def LossOnTrade (es : List Fill) :=
  es ≠ [] → got es 30 < paid es 30 ∨ got es 40 < paid es 40 ∨ got es 50 < paid es 50

theorem bounded (ok : slice calls j receipts i n = some log) (loss : log ≠ [] → Loss log) :
    LossOnTrade (trades calls j receipts i n) := by
  intro live
  have h := loss ((count ok).mpr live)
  have m : Matches (trades calls j receipts i n) log := exactAmounts ok
  simpa only [Loss,m.income,m.expenses] using h

theorem noRoundTrip (h : Linked k j z) (ok : ∀ i ∈ calls, Supported k i.frame)
    (ran : series calls j = some (receipts,final)) (i n : Nat) :
    LossOnTrade (trades calls j receipts i n) := by
  obtain ⟨rs,finish,t,run,trace,_⟩ := history h ok
  cases Option.some.inj (run.symm.trans ran)
  obtain ⟨_,_,_,eq,_,loss⟩ := interval trace i n
  exact bounded eq loss

open Creation

theorem checkedLifetime (pool one two three : Request)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : one.assetPrice 30 ≤ one.gas) (fundsB : two.assetPrice 40 ≤ two.gas)
    (fundsC : three.assetPrice 50 ≤ three.gas)
    (calls : List Invocation) (targets : ∀ i ∈ calls, Target i.frame)
    (h : check one two three calls = true) :
    ∃ j receipts final,
      activate (pool.deploy init 257) (one.deploy Token.init 30)
        (two.deploy Token.init 40) (three.deploy Token.init 50) = some j ∧
      series calls j = some (receipts,final) ∧
      ∀ i n, LossOnTrade (trades calls j receipts i n) := by
  obtain ⟨j,receipts,final,_,boot,run,_,every⟩ :=
    Cycle.checkedLifetime pool one two three nzA nzB nzC funds fundsA fundsB fundsC calls targets h
  refine ⟨j,receipts,final,boot,run,?_⟩
  intro i n
  obtain ⟨log,eq,debt⟩ := every i n
  exact bounded eq debt

end FormalEVM.Stable.Cycle.Volume
