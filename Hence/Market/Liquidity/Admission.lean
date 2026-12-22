import Hence.DSL.Exchange.Liquidity.Spec
import Hence.Market.LiquidityPaths
import Hence.Exchange.State
import Hence.IR.Region
import Hence.Proof.Arithmetic

/-! The liquidity entry tests consume different gas on malformed or
    unconfigured paths. Keep the exact SLOAD set, including the two extra
    cold slots only touched for a sufficiently funded first deposit. -/
namespace Hence.Market.Liquidity
open EVM Storage
open Token (arg)
open Exchange (factorySlot)
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

structure Checkpoint where
  gas : Nat
  cpu : Frame
  ledger : Storage.State

def loaded (s : Storage.State) (k : Nat) := sloadCost (s.warm k)

def fundedCheck (s : Storage.State) (i : Input) : Checkpoint :=
  let g := 3 + loaded s 1 + 16
  let t := s.touch 1
  let shares := s.current 1
  if shares = 0 then
    if 0 < arg i 36 ∧ seedMinimum ≤ i.value then
      let f := t.touch factorySlot
      let ok := s.current 0 ≠ 0 ∧ s.current factorySlot ≠ 0
      ⟨g+35+9+loaded t factorySlot+5+loaded f 0+19,
        ⟨if ok then 1555 else 63,[],[]⟩,f.touch 0⟩
    else ⟨g+35,⟨63,[],[]⟩,t⟩
  else
    ⟨g+43,⟨if 0 < arg i 4 ∧ 0 < arg i 36 ∧ 0 < i.value then 1608 else 63,[shares],[]⟩,t⟩

def issuedCheck (s : Storage.State) : Checkpoint :=
  ⟨3+loaded s 1+19,⟨if s.current 1 = 0 then 63 else 1817,[s.current 1],[]⟩,s.touch 1⟩

def addCheck (s : Storage.State) (i : Input) (now : Nat) : Checkpoint :=
  if now < arg i 68 ∧ 100 ≤ i.data.length then
    {fundedCheck s i with gas := 28+(fundedCheck s i).gas}
  else ⟨28,⟨63,[],[]⟩,s⟩

def removeCheck (s : Storage.State) (i : Input) (now : Nat) : Checkpoint :=
  if 0 < arg i 68 ∧ 0 < arg i 36 ∧ 0 < arg i 4 ∧ now < arg i 100 then
    {issuedCheck s with gas := 61+(issuedCheck s).gas}
  else ⟨61,⟨63,[],[]⟩,s⟩

private theorem freshTest (i : Input) :
    flag (read 32 (i.data.drop 36) = 0) ||| flag (i.value < read 4 (code.drop 1527)) = 0 ↔
        0 < arg i 36 ∧ seedMinimum ≤ i.value := by
  rw [show read 4 (code.drop 1527) = seedMinimum by decide +kernel]
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,arg]; omega

private theorem moreTest (i : Input) :
    flag (read 32 (i.data.drop 4) = 0) ||| (flag (read 32 (i.data.drop 36) = 0) |||
      flag (i.value = 0)) = 0 ↔ 0 < arg i 4 ∧ 0 < arg i 36 ∧ 0 < i.value := by
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,arg]; omega

theorem fundedPath (i : Input) (e : Storage.Env) (s : Storage.State) :
    let x := fundedCheck s i
    Storage.Plain code i e ⟨1517,[],[]⟩ s x.gas x.cpu x.ledger := by
  let t := s.touch 1
  let v := t.touch factorySlot
  have a := join (Paths.supplyAdd i e s) (IR.Region.load (pc := 1519) rfl (by decide))
  have b := join a (Paths.funded i e t (s.current 1))
  simp only [fundedCheck]
  by_cases z : s.current 1 = 0
  · rw [ite_eq_left z] at b ⊢
    have c := Paths.fresh i e t (s.current 1)
    simp only [freshTest] at c
    split
    next good =>
      rw [ite_eq_left good] at c
      have get : Storage.Plain code i e ⟨1541,[],[]⟩ t 9 ⟨1546,[factorySlot],[]⟩ t :=
        Paths.getFactory i e t
      have d := join (join (join b c) get) (IR.Region.load (pc := 1546) rfl (by decide))
      have f := join (join d (Paths.getToken i e v (s.current factorySlot)))
        (IR.Region.load (pc := 1549) rfl (by simp))
      have g := Paths.configured i e (v.touch 0) (s.current 0) (flag (s.current factorySlot = 0))
      simp only [Nat.or_eq_zero_iff,Proof.flag_zero] at g
      exact join f g
    next bad => rw [ite_eq_right bad] at c; exact join b c
  · rw [ite_eq_right z] at b ⊢
    have c := Paths.more i e t (s.current 1)
    simp only [moreTest] at c
    exact join b c

theorem issuedPath (i : Input) (e : Storage.Env) (s : Storage.State) :
    let x := issuedCheck s
    Storage.Plain code i e ⟨1809,[],[]⟩ s x.gas x.cpu x.ledger :=
  join (join (Paths.supplyRemove i e s) (IR.Region.load (pc := 1811) rfl (by decide)))
    (Paths.liquid i e (s.touch 1) (s.current 1))

theorem addPath (i : Input) (e : Storage.Env) (s : Storage.State) (now : Nat) :
    let x := addCheck s i now
    Storage.Plain code i e ⟨1508,[now,flag (i.data.length < 100)],[]⟩ s x.gas x.cpu x.ledger := by
  have test := Paths.addDate i e s now (flag (i.data.length < 100))
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_le,Nat.not_lt,gt_iff_lt] at test
  simp only [addCheck,arg]
  split at test
  next good => simp only [good]; exact join test (fundedPath i e s)
  next bad => simp only [bad,↓reduceIte]; exact test

theorem removePath (i : Input) (e : Storage.Env) (s : Storage.State) (now : Nat) :
    let x := removeCheck s i now
    Storage.Plain code i e ⟨1786,[now],[]⟩ s x.gas x.cpu x.ledger := by
  have test := Paths.removeDate i e s now
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_le,Nat.not_lt,gt_iff_lt,
    ← Nat.pos_iff_ne_zero] at test
  simp only [removeCheck,arg]
  split at test
  next good => simp only [good]; exact join test (issuedPath i e s)
  next bad => simp only [bad,↓reduceIte]; exact test

end Hence.Market.Liquidity
