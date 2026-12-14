import FormalEVM.Token.Move
import FormalEVM.Token.Decode

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (bal sendPlan sendNext)
set_option maxRecDepth 16000
set_option maxHeartbeats 240000

namespace Move
variable {i : Input} {e : Storage.Env} {entry st : Storage.State} {keys : Scope}
  {s mid : DSL.State} {cost need n src dst : Nat} {m : Bytes}

/-- A failure restores the entry state, including any allowance that has
    already been written in the transferFrom prefix. -/
def Expected (keys : Scope) (i : Input) (e : Storage.Env) (entry : Storage.State)
    (s mid : DSL.State) (src dst n : Nat) :=
  if dst = 0 then Receipt keys .bool i e entry s
      ⟨.failure (.typed "ERC20InvalidReceiver" [0]),[]⟩ s
  else if mid (bal src) < n then Receipt keys .bool i e entry s
      ⟨.failure (.typed "ERC20InsufficientBalance" [src,mid (bal src),n]),[]⟩ s
  else Paid keys i e entry s mid src dst n

structure Layout (keys : Scope) (src dst : Nat) : Prop where
  source : keys (.balance src)
  dest : keys (.balance dst)
  debit : Apart keys (.balance src)
  credit : Apart keys (.balance dst)

theorem execute
    (p : Storage.Path code i e {} entry cost need ⟨599,[n,src,dst],m⟩ st)
    (mem : Shaped m) (logs : st.logs = entry.logs)
    (rep : Represents keys st mid) (layout : Layout keys src dst)
    (keeps : Preserves i e entry st)
    (debits : Writable i e (balanceSlot src)) (credits : Writable i e (balanceSlot dst))
    (valid : DSL.Examples.Token.invariant mid) :
    Expected keys i e entry s mid src dst n := by
  have source := rep _ layout.source
  simp only [Cell.Matches,Cell.key,Cell.slot] at source
  have checked := receiver i e st n src dst m
  unfold Expected
  split
  next bad =>
    rw [ite_eq_left bad] at checked
    obtain ⟨_,path,halt⟩ := invalidReceiverPath i e st [n,src,dst] m (by simp) mem.small
    exact Receipt.ofRevert ((p.trans checked).trans path) halt (.address (by decide))
  next good =>
    rw [ite_eq_right good] at checked
    have test := amount i e st n src dst m
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at test
      have funds : n ≤ mid (bal src) := by omega
      rw [ite_eq_right (Nat.not_lt.mpr funds)]
      apply emit ((p.trans checked).trans test) mem logs keeps
      exact fun k hk => (rep k hk).skip funds (.inl zero)
    rw [ite_eq_right zero] at test
    obtain ⟨_,key⟩ := keyPath i e st n src dst mem
    have ready := ((p.trans checked).trans test).trans key
    have load := ready.trans (Storage.loadStep rfl (by simp))
    let a := balanceSlot src
    let u := st.touch a
    have untouched : Preserves i e entry u := fun k h => keeps k h
    let m' := write 32 src ++ write 32 0
    have checkFunds := check i e u (st.current a) a n src dst m'
    split
    next low =>
      have lack : st.current a < n := by rw [show st.current a = _ from source]; exact low
      rw [ite_eq_left lack] at checkFunds
      obtain ⟨_,path,halt⟩ := lowBalancePath i e u (st.current a) a n src dst src 0
      rw [← source]
      exact Receipt.ofRevert ((load.trans checkFunds).trans path) halt (.amount (by decide))
    next ok =>
      have funds : n ≤ mid (bal src) := Nat.le_of_not_lt ok
      have enough : ¬ st.current a < n := by rw [show st.current a = _ from source]; exact ok
      rw [ite_eq_right enough] at checkFunds
      have eq := same i e u (st.current a) a n src dst m'
      by_cases alias : dst = src
      · rw [ite_eq_left alias] at eq
        have done := ((load.trans checkFunds).trans eq).trans (self i e u _ _ _ _ _ _)
        apply emit done (.inr ⟨src,0,rfl⟩) logs untouched
        exact fun k hk => ((rep k hk).touch a).skip funds (.inr alias.symm)
      rw [ite_eq_right alias] at eq
      apply pay (st := u) (src := src) (dst := dst) (n := n) ((load.trans checkFunds).trans eq) logs untouched debits credits
      intro k hk
      exact ((rep k hk).touch a).move e valid funds source
        ((rep _ layout.dest).touch a) (layout.debit _ layout.dest)
        (layout.debit _ hk) (layout.credit _ hk)

end Move
end FormalEVM.Token
