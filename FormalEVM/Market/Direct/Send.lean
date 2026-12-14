import FormalEVM.Market.Direct.Run
import FormalEVM.Market.Send

namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Model Origin Live Bound localState)
open DSL.Exchange.Full.Liquidity (Trace)
set_option maxHeartbeats 900000
set_option maxRecDepth 48000

variable {o : Origin} {p : Process} {a : Outcome} {to : Address}
  {tail : List Nat} {eth pc : Nat} {mem : Bytes}

def afterSend (p : Process) (to : Address) (eth : Nat) (tail : List Nat) (a : Outcome) :=
  Send.proceed (Send.finish p to eth tail a) tail

theorem Checks.send {model : Model} {tr : Trace}
    (h : Live o p o.source) (site : Send.Site p to eth tail)
    (guard : Send.Guard (image p) p.cpu.pc 63)
    (fail : ∀ ex : Exit, ex.success = false →
      let ans := Exchange.Payment.reply ex
      model [ans] = some (⟨.failure .empty,
        tr ++ [.call (Exchange.Payment.request to eth) ans]⟩,o.source))
    (next : ∀ a, run (Send.entry p to eth) (Send.child p to eth) = some a →
      a.exit.success = true → Checks o (afterSend p to eth tail a)
        (tr ++ [.call (Exchange.Payment.request to eth) (Exchange.Payment.reply a.exit)])
        (fun rs => model (Exchange.Payment.reply a.exit::rs))) :
    Checks o p tr model := by
  have bound : Bound o p (Exchange.Payment.request to eth)
      (Send.child p to eth) :=
    ⟨h.same,h.rw,(Request.payment p to eth).1⟩
  unfold Checks
  rw [site.checked guard o.entry]
  split
  · exact .fault
  split
  · rename_i denied
    apply Handles.answered (q:=Send.declined p to eth tail)
      (.refused bound denied) (List.append_nil _).symm
    simp only [Send.settle,Bool.false_eq_true,↓reduceIte]
    split
    · exact .fault
    exact .revert (fail .exception rfl)
  cases ran : run (Send.entry p to eth) (Send.child p to eth) with
  | none => exact .missing bound ran
  | some a =>
    apply Handles.answered (q:=Send.finish p to eth tail a)
      (.launched bound ran) rfl
    cases ok : a.exit.success <;> simp only [Option.bind_some,Send.settle,ok,Bool.false_eq_true,↓reduceIte]
    · split
      · exact .fault
      exact .revert (fail a.exit ok)
    · split
      · exact .fault
      exact next a ran ok


/-- Both the optional refund and the ETH payout run while the exchange is
    locked. Unknown recipient code can change its own state and emit logs.
    The exchange implementation, LP rights and transient lock survive. -/
theorem sent (h : Live o p o.source)
    (cpu : p.cpu = ⟨pc,0::to.val::eth::0::0::0::0::tail,mem⟩)
    (ran : run (Send.entry p to eth) (Send.child p to eth) = some a)
    (ok : a.exit.success = true) :
    let q := afterSend p to eth tail a
    Live o q o.source ∧ q.cpu = ⟨pc+5,tail,mem⟩ ∧ q.env = {p.env with gas := q.env.gas} := by
  have store := congrFun (Send.storage ran tail) p.env.owner
  refine ⟨⟨(Send.image_eq ran tail).trans h.img,h.same,h.direct,h.rw,?_,
    h.rep.same store,h.valid⟩,?_,rfl⟩
  rotate_left
  ·
    change EVM.Frame.mk (p.cpu.pc+1+4) _ p.cpu.memory = _
    rw [cpu]
  let j := Send.entry p to eth
  have codes : j.ledger.code = p.journal.ledger.code := by
    simp only [j,Send.entry,Calls.Ledger.transfer]; split <;> rfl
  have transient : j.ledger.state.transient = p.journal.ledger.state.transient := by
    simp only [j,Send.entry,Calls.Ledger.transfer]; split <;> rfl
  have gate : Gate.Installed (j.ledger.code p.env.owner) reject := codes.symm ▸ h.gate
  have busy : Gate.locked j p.env.owner := by
    rw [Gate.locked, transient]; exact h.busy
  have safe := Gate.covered (j:=j) gate busy (fun e => e) ran
  change Gate.locked (Send.finish p to eth tail a).journal p.env.owner
  rw [Send.commit ok]
  change a.pending.ledger.state.transient p.env.owner 0 ≠ 0
  rw [safe.root.after.transient]
  exact busy


end FormalEVM.Market.Direct
