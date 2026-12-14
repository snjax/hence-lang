import FormalEVM.Token.Execute

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (bal sendPlan sendNext)
set_option maxRecDepth 16000
set_option maxHeartbeats 110000
attribute [local irreducible] arg Move.Expected Move.Paid

private theorem send {i : Input} {keys : Scope} {s : DSL.State} {st : Storage.State}
    {e : Storage.Env} {dst n : Nat} (bad : e.caller ≠ 0)
    (result : Move.Expected keys i e st s s e.caller dst n) :
    Receipt keys .bool i e st s (sendPlan s e.caller dst n e.static).toOutcome
      (sendNext s e.caller dst n e.static) := by
  by_cases zero : dst = 0
  · simpa [sendPlan,sendNext,Move.Expected,bad,zero] using result
  by_cases low : s (bal e.caller) < n
  · have lack := Nat.not_le.mpr low
    simpa [sendPlan,sendNext,Move.Expected,bad,zero,low,lack] using result
  have funds := Nat.le_of_not_lt low
  cases ro : e.static <;>
    simpa [sendPlan,sendNext,Move.Expected,Move.Paid,bad,zero,low,funds,ro] using result

theorem transferReceipt {i : Input} {keys : Scope} {s : DSL.State} {st : Storage.State}
    {e : Storage.Env} (ok : Decodes .transfer i) (pre : DSL.Examples.Token.invariant s)
    (rep : Represents keys st s) (layout : Move.Layout keys e.caller (arg i 4)) :
    Receipt keys .bool i e st s (sendPlan s e.caller (arg i 4) (arg i 36) e.static).toOutcome
      (sendNext s e.caller (arg i 4) (arg i 36) e.static) := by
  have prefixPath : Storage.Plain code i e {} st 104 ⟨373,[arg i 4],[]⟩ st :=
    Storage.Path.ofPure (decoded ok)
  have check := Move.sender i e st (arg i 4)
  by_cases bad : e.caller = 0
  · rw [ite_eq_left bad] at check
    obtain ⟨_,path,halt⟩ := invalidSenderPath i e st [arg i 4] [] (by simp) (by simp)
    simp [sendPlan,sendNext,bad]
    have wire : ErrorData (.typed "ERC20InvalidSender" [0]) (write 4 (methodID "ERC20InvalidSender(address)") ++ write 32 0) := .address (name := "ERC20InvalidSender") (a := 0) (by decide +kernel)
    exact Receipt.ofRevert ((prefixPath.trans check).trans path) halt wire
  rw [ite_eq_right bad] at check
  have p := (prefixPath.trans check).trans (Move.start i e st (arg i 4))
  have result := Move.execute (s := s) p (.inl rfl) rfl rep layout (fun _ _ => rfl)
    (.inl ⟨ok,.inl rfl⟩) (.inl ⟨ok,.inr rfl⟩) pre
  exact send bad result

end FormalEVM.Token
