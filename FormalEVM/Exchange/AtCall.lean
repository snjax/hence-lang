import FormalEVM.Exchange.Observation
import FormalEVM.Exchange.Answer
import FormalEVM.World.BalanceCall

namespace FormalEVM.Exchange
open World World.Execution
open World.Calls (precompile)
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 16000
set_option maxHeartbeats 55000
attribute [local irreducible] amount landing EVM.read Token.arg Balance.entry Balance.child

def expected (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact)
    (ex : Exit) : DSL.Outcome :=
  ⟨Answer.result (Answer.answer d t (j.ledger.balance f.owner) (amount f) ex),
    [DSL.Exchange.effect ((ambient j f).inject s) (Wire.decode .uint ex).reply]⟩

variable {j : State} {f : Frame} {s : DSL.State} {d : Direction} {t : Exact} {target : Address}

theorem observedSpec (ok : Decodes (quoteMethod d t) (Pure.input f))
    (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s) (pos : amount f ≠ 0) (ex : Exit) :
    Specifies j f s d t [(Wire.decode .uint ex).reply] (expected j f s d t ex) := by
  apply specifies ok eth clean v
  simp only [DSL.Exchange.quoteResult,ite_eq_right pos,Answer.response]
  rfl

def Answered (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact)
    (q : Process) (ex : Exit) : Prop :=
  Specifies j f s d t [(Wire.decode .uint ex).reply] (expected j f s d t ex) ∧
  q.journal.ledger = j.ledger ∧
  run j f = some (Answer.settle j q t (Answer.answer d t (j.ledger.balance f.owner) (amount f) ex))

def AtCall (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact)
    (p : Process) (target : Address) : Prop :=
  let rest := [amount f,landing d t]
  if p.env.gas < Balance.fee p target then run j f = some ⟨j,.exception,0,[]⟩
  else if p.journal.depth+1 > 1024 then Answered j f s d t (Balance.declined p target rest) .refused
  else match run (Balance.entry p target) (Balance.child p target) with
    | none => run j f = none
    | some a => Answered j f s d t (Balance.finish p target rest a) a.exit ∧
      ∀ o ∈ a.observed, o.frame.readOnly = true

theorem atCall {p : Process} (img : Execution.image p = code) (pc : p.cpu.pc = 939)
    (site : Balance.Site p target [amount f,landing d t])
    (startEq : run j f = eval j p) (same : p.journal.ledger = j.ledger)
    (owner : p.env.owner = f.owner)
    (ok : Decodes (quoteMethod d t) (Pure.input f)) (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s) (pos : amount f ≠ 0)
    (empty : p.observations = []) : AtCall j f s d t p target := by
  rw [site.execute] at startEq
  unfold AtCall
  dsimp only
  split
  next low =>
    rw [ite_eq_left low,empty] at startEq
    exact startEq
  next paid =>
    rw [ite_eq_right paid] at startEq
    split
    next deep =>
      rw [ite_eq_left deep,Answer.declined j d t (amount f) img pc] at startEq
      exact ⟨observedSpec ok eth clean v pos _,by rw [Balance.declined_journal]; exact same,startEq⟩
    next depth =>
      rw [ite_eq_right depth] at startEq
      cases ran : run (Balance.entry p target) (Balance.child p target) with
      | none => rw [ran] at startEq; exact startEq
      | some a =>
        rw [ran,Option.bind_some] at startEq
        have fit : p.journal.ledger.balance p.env.owner < EVM.modulus := by rw [same,owner]; exact eth
        rw [Answer.finish j d t (amount f) img pc fit (amountFits f) (Nat.pos_of_ne_zero pos) ran,
          same,owner] at startEq
        exact ⟨⟨observedSpec ok eth clean v pos _,(Balance.ledger ran _).trans same,startEq⟩,
          (Balance.observed ran []).2⟩

theorem initialLedger (j : State) (f : Frame) (r : Nat) :
    (prepared j f r).journal.ledger = j.ledger := by
  change (patch j f.owner ((project j f.owner).touch 0)).ledger = j.ledger
  have key : (fun a => if a = f.owner then j.ledger.state.current f.owner else
      j.ledger.state.current a) = j.ledger.state.current := by
    funext a
    split <;> simp_all
  simp only [patch,project,EVM.Storage.State.touch,key]

def Live (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact) (target : Address) : Prop :=
  if f.gas < preparationCost j f then run j f = some ⟨j,.exception,0,[]⟩
  else AtCall j f s d t (prepared j f (landing d t)) target


end FormalEVM.Exchange
