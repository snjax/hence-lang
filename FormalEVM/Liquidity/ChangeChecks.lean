import FormalEVM.Liquidity.ChangeTrace
import FormalEVM.Liquidity.ChangeMath
import FormalEVM.Liquidity.ChangePaths

namespace FormalEVM.Liquidity.Change
open World World.Execution World.Calls DSL.Examples.Liquidity

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
attribute [local irreducible] arg

variable {s : DSL.State} {j : State} {f : Frame}

theorem calldata (f : Frame) (n : Nat) :
    EVM.read 32 ((Pure.input f).data.drop n) = arg (Pure.input f) n := by unfold arg; rfl

theorem touches (st : EVM.Storage.State) (k : Nat) :
    (st.touch k).current = st.current := rfl

theorem completeProvide (installed : j.ledger.code f.codeAt = code)
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24) :
    Complete .provide j f s := by
  have p := (Trace.start .provide j f).more installed (addStart _ _ _)
  have p := p.more installed (addSlot _ _ _)
  have p := p.more installed (EVM.Storage.loadStep rfl (by simp))
  rw [rep.issued] at p
  have p := p.more installed (active _ _ _ (S s))
  simp only [calldata,Nat.or_eq_zero_iff,Proof.flag_zero] at p
  by_cases live : 0 < S s ∧ 0 < units f
  case neg =>
    rw [ite_eq_right (by unfold units at live; omega)] at p
    exact p.reject (by simp) (fun ok => live ⟨ok.1,ok.2.1⟩)
  rw [ite_eq_left (by unfold units at live; omega)] at p
  have p := p.more installed (capacity _ _ _ (S s))
  simp only [calldata,← show units f = arg (Pure.input f) 4 from rfl,supplyCeiling cap,gt_iff_lt] at p
  by_cases limit : units f ≤ 10^36 - S s
  case neg =>
    rw [ite_eq_left (Nat.lt_of_not_ge limit)] at p
    exact p.reject (by simp) (fun ok => limit ok.2.2.1)
  rw [ite_eq_right (Nat.not_lt.mpr limit)] at p
  have p := p.more installed (provider _ _ _ (S s))
  have p := p.address installed rfl (by simp)
  have p := p.more installed (addSender _ _ _ f.owner.val f.sender.val
    (EVM.flag (f.sender.val = 0)) (S s))
  simp only [owner,Nat.or_eq_zero_iff,Proof.flag_zero] at p
  by_cases who : f.sender.val ≠ 0 ∧ f.sender.val ≠ 256
  case neg =>
    rw [ite_eq_right (by omega)] at p
    exact p.reject (by simp) (fun ok => who ⟨ok.2.2.2.1,ok.2.2.2.2.1⟩)
  rw [ite_eq_left (by omega)] at p
  have p := p.more installed (addKey _ _ _ (S s))
  have p := p.more installed (EVM.Storage.loadStep rfl (by simp))
  rw [touches,rep.reserves] at p
  let xy := V1.packedReserves (X s) (Y s)
  let a := charge (X s) (units f) (S s)
  let b := charge (Y s) (units f) (S s)
  have small : X s < 2^128 := by omega
  have left := addLow (Pure.input f) (context j f)
    (((project j f.owner).touch 1).touch 0) (V1.packedReserves (X s) (Y s)) (S s)
  rw [ite_eq_left (by decide),V1.unpackLow _ small] at left
  have p := p.more installed left
  have p := p.more installed (addUnitsA _ _ _ (X s) (S s) xy (S s))
  simp only [calldata] at p
  have p := p.more installed (addMultiplyA _ _ _ (units f) (X s) (S s) xy (S s))
  have p := p.more installed (addFirst _ _ _ _ (S s) xy (S s))
  rw [payment xBound cap live.1 limit] at p
  have p := p.more installed (maxA _ _ _ a xy (S s))
  simp only [calldata,gt_iff_lt] at p
  by_cases ha : a ≤ arg (Pure.input f) 36
  case neg =>
    rw [ite_eq_left (Nat.lt_of_not_ge ha)] at p
    exact p.reject (by simp) (fun ok => ha ok.2.2.2.2.2.1)
  rw [ite_eq_right (Nat.not_lt.mpr ha)] at p
  have p := p.more installed (addHigh _ _ _ a (V1.packedReserves (X s) (Y s)) (S s))
  rw [V1.unpackHigh _ small] at p
  have p := p.more installed (addUnitsB _ _ _ (Y s) (S s) a xy (S s))
  simp only [calldata] at p
  have p := p.more installed (addMultiplyB _ _ _ (units f) (Y s) (S s) a xy (S s))
  have p := p.more installed (addSecond _ _ _ _ (S s) a xy (S s))
  rw [payment yBound cap live.1 limit] at p
  have p := p.more installed (maxB _ _ _ b a xy (S s))
  simp only [calldata,gt_iff_lt] at p
  by_cases hb : b ≤ arg (Pure.input f) 68
  case neg =>
    rw [ite_eq_left (Nat.lt_of_not_ge hb)] at p
    exact p.reject (by simp) (fun ok => hb ok.2.2.2.2.2.2)
  rw [ite_eq_right (Nat.not_lt.mpr hb)] at p
  have good : Allowed .provide f s := ⟨live.1,live.2,limit,who.1,who.2,ha,hb⟩
  rw [Complete,ite_eq_left good]
  exact p.more installed (addLock _ _ _ b a xy (S s))

theorem completeRemove (installed : j.ledger.code f.codeAt = code)
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (pre : Valid s) (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24) :
    Complete .remove j f s := by
  have p := (Trace.start .remove j f).more installed (exitStart _ _ _)
  have p := p.more installed (burn _ _ _)
  rw [calldata] at p
  have p := p.address installed rfl (by simp)
  have p := p.more installed (exitSender _ _ _ f.owner.val f.sender.val
    (EVM.flag (f.sender.val = 0) ||| EVM.flag (units f = 0)))
  simp only [owner,Nat.or_eq_zero_iff,Proof.flag_zero] at p
  by_cases who : 0 < units f ∧ f.sender.val ≠ 0 ∧ f.sender.val ≠ 256
  case neg =>
    rw [ite_eq_right (by omega)] at p
    exact p.reject (by simp) (fun ok => who ⟨ok.1,ok.2.2.1,ok.2.2.2.1⟩)
  rw [ite_eq_left (by omega)] at p
  have p := p.more installed (heldSlot _ _ _)
  rw [show (context j f).caller = f.sender.val from rfl,key _ f.sender.isLt] at p
  have p := p.more installed (EVM.Storage.loadStep rfl (by simp))
  rw [rep.units _ f.sender.isLt] at p
  let lp := U s f.sender.val
  have p := p.more installed (held _ _ _ lp)
  simp only [calldata,← show units f = arg (Pure.input f) 4 from rfl,gt_iff_lt] at p
  by_cases limit : units f ≤ lp
  case neg =>
    rw [ite_eq_left (Nat.lt_of_not_ge limit)] at p
    exact p.reject (by simp) (fun ok => limit ok.2.1)
  rw [ite_eq_right (Nat.not_lt.mpr limit)] at p
  have fits := Nat.le_trans limit (pre.limit _)
  have p := p.more installed (exitSlot _ _ _ lp)
  have p := p.more installed (EVM.Storage.loadStep rfl (by simp))
  rw [touches,rep.issued] at p
  have p := p.more installed (exitKey _ _ _ (S s) lp)
  have p := p.more installed (EVM.Storage.loadStep rfl (by simp))
  rw [touches,touches,rep.reserves] at p
  let xy := V1.packedReserves (X s) (Y s)
  let a := payout (X s) (units f) (S s)
  let b := payout (Y s) (units f) (S s)
  have small : X s < 2^128 := by omega
  have p := p.more installed (exitLow _ _ _ (V1.packedReserves (X s) (Y s)) (S s) lp)
  rw [ite_eq_left (by decide),V1.unpackLow _ small] at p
  have p := p.more installed (exitUnitsA _ _ _ (X s) (S s) xy (S s) lp)
  rw [calldata] at p
  have p := p.more installed (exitFirst _ _ _ (units f) (X s) (S s) xy (S s) lp)
  rw [withdrawn xBound cap fits] at p
  have p := p.more installed (minA _ _ _ a xy (S s) lp)
  rw [calldata] at p
  by_cases ha : arg (Pure.input f) 36 ≤ a
  case neg =>
    rw [ite_eq_left (Nat.lt_of_not_ge ha)] at p
    exact p.reject (by simp) (fun ok => ha ok.2.2.2.2.1)
  rw [ite_eq_right (Nat.not_lt.mpr ha)] at p
  have p := p.more installed (exitHigh _ _ _ a (V1.packedReserves (X s) (Y s)) (S s) lp)
  rw [V1.unpackHigh _ small] at p
  have p := p.more installed (exitUnitsB _ _ _ (Y s) (S s) a xy (S s) lp)
  rw [calldata] at p
  have p := p.more installed (exitSecond _ _ _ (units f) (Y s) (S s) a xy (S s) lp)
  rw [withdrawn yBound cap fits] at p
  have p := p.more installed (minB _ _ _ b a xy (S s) lp)
  simp only [calldata,validLimit] at p
  by_cases hb : arg (Pure.input f) 68 ≤ b ∧ 0 < a + b
  case neg =>
    rw [ite_eq_right hb] at p
    exact p.reject (by simp) (fun ok => hb ok.2.2.2.2.2)
  rw [ite_eq_left hb] at p
  have good : Allowed .remove f s := ⟨who.1,limit,who.2.1,who.2.2,ha,hb⟩
  rw [Complete,ite_eq_left good]
  exact p.more installed (exitLock _ _ _ b a xy (S s) lp)

theorem complete (d : Side) (installed : j.ledger.code f.codeAt = code)
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (pre : Valid s) (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24) :
    Complete d j f s := by
  cases d with
  | provide => exact completeProvide installed rep owner cap xBound yBound
  | remove => exact completeRemove installed rep owner pre cap xBound yBound

end FormalEVM.Liquidity.Change
