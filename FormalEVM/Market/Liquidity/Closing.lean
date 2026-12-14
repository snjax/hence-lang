import FormalEVM.Market.Liquidity.Run

namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Service (Answer)
open DSL.Exchange.Full.Liquidity (Trace)
set_option maxHeartbeats 900000
set_option maxRecDepth 48000

variable {o : Origin} {tr : Trace} {p q : Process} {model : Model}
  {obs xs : List Observation} {c : DSL.Service.Invocation} {answer : Answer}
  {asset : Address} {r : Transfer.Request} {ret eth tokens shares : Nat}
  {tail : List Nat} {mem : Bytes}

theorem Handles.answered {a : Option Outcome} (seen : Observed o c answer xs)
    (same : q.observations = obs ++ xs)
    (next : Handles o q.observations (tr ++ [.call c answer]) (fun rs => model (answer::rs)) a) :
    Handles o obs tr model a := by
  rw [same] at next
  exact .head seen (fun _ => rfl) next

theorem Prepared.check (h : Prepared p asset r ret tail)
    (self : p.env.owner = o.pool) (rw : p.env.readOnly = false) (fit : r.amount < 2^256)
    (fail : ∀ ex, Wire.decode .bool ex ≠ .value 1 →
      let ans : Answer := .abi (Wire.decode .bool ex).reply
      model [ans] = some (⟨.failure .empty,tr ++ [.call (Request.write asset r) ans]⟩,o.source))
    (next : ∀ a, Answered p asset r ret tail a → Wire.decode .bool a.exit = .value 1 →
      Checks o (Token.resumed p asset r ret tail a)
        (tr ++ [.call (Request.write asset r) (.abi (.returned 1))])
        (fun rs => model (.abi (.returned 1)::rs))) :
    Checks o p tr model := by
  let q := Token.ready p asset r ret tail
  have bound : Bound o p (Request.write asset r) (Transfer.child q asset r) :=
    ⟨self,rw,Request.token p asset fit ret tail⟩
  unfold Checks
  rw [h.eval]
  unfold invokeToken
  dsimp only
  split
  · exact .fault
  split
  · exact .fault
  split
  · rename_i depth
    have seen : Observed o (Request.write asset r) (.abi .reverted) [] := by
      have h := Observed.refused bound (.inl depth)
      cases r <;> exact h
    apply Handles.answered (q:=Transfer.declined q asset r (ret::tail)) seen (List.append_nil _).symm
    exact .rejected (fail .exception (by decide))
  cases ran : run (Transfer.entry (Token.ready p asset r ret tail) asset)
      (Transfer.child (Token.ready p asset r ret tail) asset r) with
  | none => exact .missing bound ran
  | some a =>
    let fin := Transfer.finish q asset r (ret::tail) a
    have seen : Observed o (Request.write asset r) (.abi (Wire.decode .bool a.exit).reply)
        (⟨.call 0,Transfer.child q asset r,a.exit,a.gasLeft⟩ :: a.observed) := by
      have h := Observed.launched bound ran
      unfold q at *
      cases r <;> exact h
    apply Handles.answered (q:=fin) seen rfl
    simp only [Option.bind_some,Gate.settle]
    by_cases ok : Wire.decode .bool a.exit = .value 1
    · rw [ok,ite_eq_left (by decide)]
      split
      · exact .fault
      exact next a ran ok
    rw [ite_eq_right (by simpa using ok)]
    exact .rejected (fail a.exit ok)

theorem checkSend (img : image p = code) (cpu : p.cpu = paying p mem eth tokens shares)
    (size : mem.length = 64) (self : p.env.owner = o.pool) (rw : p.env.readOnly = false)
    (fail : ∀ ex : Exit, ex.success = false →
      let ans := Exchange.Payment.reply ex
      model [ans] = some (⟨.failure .empty,
        tr ++ [.call (Exchange.Payment.request p.env.sender eth) ans]⟩,o.source))
    (next : ∀ a, run (Send.entry p p.env.sender eth) (Send.child p p.env.sender eth) = some a →
      a.exit.success = true → Checks o (afterSend p eth tokens shares a)
        (tr ++ [.call (Exchange.Payment.request p.env.sender eth) (Exchange.Payment.reply a.exit)])
        (fun rs => model (Exchange.Payment.reply a.exit::rs))) :
    Checks o p tr model := by
  have bound : Bound o p (Exchange.Payment.request p.env.sender eth)
      (Send.child p p.env.sender eth) :=
    ⟨self,rw,(Request.payment p p.env.sender eth).1⟩
  unfold Checks
  rw [send img cpu size]
  unfold invokeSend
  dsimp only
  split
  · exact .fault
  split
  · rename_i denied
    apply Handles.answered (q:=Send.declined p p.env.sender eth [eth,tokens,shares])
      (.refused bound denied) (List.append_nil _).symm
    simp only [Send.settle,Bool.false_eq_true,↓reduceIte]
    split
    · exact .fault
    exact .revert (fail .exception rfl)
  cases ran : run (Send.entry p p.env.sender eth) (Send.child p p.env.sender eth) with
  | none => exact .missing bound ran
  | some a =>
    apply Handles.answered (q:=Send.finish p p.env.sender eth [eth,tokens,shares] a)
      (.launched bound ran) rfl
    cases ok : a.exit.success <;> simp only [Option.bind_some,Send.settle,ok,Bool.false_eq_true,↓reduceIte]
    · split
      · exact .fault
      exact .revert (fail a.exit ok)
    · split
      · exact .fault
      exact next a ran ok

end FormalEVM.Market.Liquidity
