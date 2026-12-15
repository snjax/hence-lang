import FormalEVM.Market.Layout
import FormalEVM.Market.Direct.Priced
import FormalEVM.Market.Direct.Launch

namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Model Origin Live Bound Observed)
open DSL.Service (Answer)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Exchange.Full.Trade
set_option maxRecDepth 40000
set_option maxHeartbeats 900000

variable {o : Origin} {p : Process} {d : Snapshot} {k : Arm} {token : Address}
  {x ret : Nat} {xs : List Nat}

/-- Observe the actual static child, including depth refusal, malformed
    replies, child failure, and the complete nested observation trace. -/
theorem Checks.query {model : Model} (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.query,x::ret::xs,[]⟩)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code)
    (fail : ∀ ex, PeerCall.result ex = none →
      let ans : Answer := .abi (Wire.decode .uint ex).reply
      model [ans] = some (⟨.failure .empty,[.call (Request.read token p.env.owner) ans]⟩,o.source))
    (next : ∀ q a n, Query.Preserved p q token x ret xs a n →
      Checks o q [.call (Request.read token p.env.owner) (.abi (.returned n))]
        (fun rs => model (.abi (.returned n)::rs))) :
    Checks o p [] model := by
  have bound : Bound o p (Request.read token p.env.owner) (Query.child p token) :=
    ⟨h.same,h.rw,Request.balance p token⟩
  unfold Checks
  rw [Query.checked h.img (by rw [cpu]) (by rw [cpu]) slot width valid o.entry]
  unfold Query.invoke
  dsimp only
  split
  · exact .fault
  split
  · exact .fault
  split
  · rename_i depth
    have denied : p.journal.depth+1 > 1024 := depth
    have seen := Observed.refused bound (.inl denied)
    apply Handles.answered (q:=StaticRead.declined (Query.ready p) token (x::ret::xs))
      seen (List.append_nil _).symm
    exact .rejected (fail .exception rfl)
  cases ran : run (Query.entry p token) (Query.child p token) with
  | none => exact .missing bound ran
  | some a =>
    let fin := Query.finish p token x ret xs a
    have seen : Observed o (Request.read token p.env.owner) (.abi (Wire.decode .uint a.exit).reply)
        (⟨.staticCall,Query.child p token,a.exit,a.gasLeft⟩ :: a.observed) :=
      Observed.launched bound ran
    apply Handles.answered (q:=fin) seen rfl
    simp only [Option.bind_some,Gate.settle]
    cases got : PeerCall.result a.exit with
    | none => exact .rejected (fail a.exit got)
    | some n =>
      have value : Wire.decode .uint a.exit = .value n := by
        unfold PeerCall.result at got
        cases dec : Wire.decode .uint a.exit <;> rw [dec] at got <;>
          simp only [Option.some.injEq,reduceCtorEq] at got <;> simp_all only
      rw [value]
      simp only [Option.isSome_some,↓reduceIte]
      split
      · exact .fault
      exact next _ a n (Query.preserved ran got x ret xs)

theorem stillLive {q : Process} {a : Outcome} {r : Nat}
    (h : Live o p o.source) (after : Query.Preserved p q token x ret xs a r) :
    Live o q o.source ∧ snapshot q = snapshot p := by
  refine ⟨⟨after.image.trans h.img,after.owner.trans h.same,?_,
    after.readOnly.trans h.rw,after.locked.mpr h.busy,h.rep.same after.storage,h.valid⟩,?_⟩
  · rw [after.frame]; exact h.direct
  · unfold snapshot
    rw [after.input,after.sender,after.balance,after.owner,after.ledger]

end FormalEVM.Market.Direct
