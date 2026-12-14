import FormalEVM.Liquidity.TransferBody
import FormalEVM.Liquidity.Entry
import FormalEVM.World.StraightStorage

namespace FormalEVM.Liquidity.LP
open World World.Execution World.Calls DSL.Examples.Liquidity
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

variable {j : State} {f : Frame} {s : DSL.State}
attribute [local irreducible] arg entryCost

private def base := entryCost .transfer + 11

private def ready (j : State) (f : Frame) :=
  point j f base (afterAddress (context j f) (arg (Pure.input f) 4))

private theorem lead (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .transfer (Pure.input f)) :
    (base ≤ f.gas → Path (Execution.start j f) (ready j f)) ∧
    (f.gas < base → eval j (Execution.start j f) = some ⟨j,.exception,0,[]⟩) := by
  let p := beginBody j f .transfer
  let dst := arg (Pure.input f) 4
  let cpu : EVM.Frame := ⟨352,[dst,EVM.flag (dst = 0),dst],[]⟩
  let q := next p 9 cpu j
  have prefixPath : Straight p 9 q := by
    apply Straight.unchanged
    rw [show image p = code from installed]
    exact LP.start _ _ _ dst
  have stepAddress := step_address (p := q) (by
    unfold opcode
    rw [show image q = code from installed]
    rfl)
  have h : Straight p 11 (ready j f) := by
    have composed := prefixPath.trans (Straight.single stepAddress (by decide) (by
      change [f.owner.val,dst,EVM.flag (dst = 0),dst].length ≤ 1024
      simp))
    have gas : f.gas - entryCost .transfer - 9 - 2 = f.gas - base := by
      unfold base
      omega
    simp only [p,q,next,beginBody,point,gas] at composed
    exact composed
  have entered := enter installed free ok
  have gas : p.env.gas = f.gas - entryCost .transfer := rfl
  unfold base
  constructor
  · intro enough
    exact (entered.1 (by omega)).trans (h.path (by omega))
  intro low
  by_cases small : f.gas < entryCost .transfer
  · exact entered.2 small
  exact entered.1 (by omega) _ _ (h.low (by omega) j)

def Agrees (j : State) (f : Frame) : Result → Prop
  | .commit st => ∃ cost need, cost ≤ need ∧ run j f =
      if f.gas < need then some ⟨j,.exception,0,[]⟩
      else some ⟨patch j f.owner st,.returned (EVM.write 32 1),f.gas-cost,[]⟩
  | .reject => ∃ cost, run j f =
      if f.gas < cost then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-cost,[]⟩
  | .fault => run j f = some ⟨j,.exception,0,[]⟩

/-- One and the same gas threshold works for every budget at this frame.
    Its witness is obtained from the concrete storage path. -/
private def AllGas (j : State) (f : Frame) : Result → Prop
  | .commit st => ∃ cost need, cost ≤ need ∧ ∀ gas, run j {f with gas} =
      if gas < need then some ⟨j,.exception,0,[]⟩
      else some ⟨patch j f.owner st,.returned (EVM.write 32 1),gas-cost,[]⟩
  | other => Agrees j f other

private theorem current {r : Result} (h : AllGas j f r) : Agrees j f r := by
  cases r with
  | commit st =>
    obtain ⟨cost,need,le,fee⟩ := h
    exact ⟨cost,need,le,fee f.gas⟩
  | reject | fault => exact h

private theorem reach {cost need : Nat} {cpu : EVM.Frame} {st : EVM.Storage.State}
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .transfer (Pure.input f))
    (path : EVM.Storage.Path code (Pure.input f) (context j f)
      (afterAddress (context j f) (arg (Pure.input f) 4)) (project j f.owner) cost need cpu st) :
    (base + need ≤ f.gas → Path (Execution.start j f)
      (applyStorage (ready j f) cost cpu st)) ∧
    (f.gas < base + need → eval j (Execution.start j f) = some ⟨j,.exception,0,[]⟩) := by
  let p := ready j f
  have segment : EVM.Storage.Path (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) cost need cpu st := by
    rw [show image p = code from installed]
    exact path
  have pre := lead installed free ok
  have gas : p.env.gas = f.gas - base := rfl
  constructor
  · intro enough
    exact (pre.1 (by omega)).trans (Path.storage (p := p) segment (by omega))
  intro low
  by_cases small : f.gas < base
  · exact pre.2 small
  exact pre.1 (by omega) _ _ (storage_short segment (by omega) j)

private theorem atEnd {exit : Result} (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .transfer (Pure.input f))
    (h : Ends (Pure.input f) (context j f) (afterAddress (context j f) (arg (Pure.input f) 4))
      (project j f.owner) exit) : AllGas j f exit := by
  have initial : run j f = eval j (Execution.start j f) := by
    simp only [run,native,Bool.false_eq_true,↓reduceIte]
    rfl
  have done (cost : Nat) (cpu : EVM.Frame) (st : EVM.Storage.State) :
      let q := applyStorage (ready j f) cost cpu st
      EVM.Storage.step (image q) (Pure.input q.env) (context q.journal q.env)
        q.cpu (project q.journal q.env.owner) =
      EVM.Storage.step code (Pure.input f) (context j f) cpu st := by
    dsimp only
    rw [show image (applyStorage (ready j f) cost cpu st) = code from installed]
    change EVM.Storage.step code (Pure.input f) (context j f) cpu
      (project (patch j f.owner st) f.owner) = _
    rw [project_patch]
  cases h with
  | @success cost need cpu st path stop =>
    refine ⟨base+cost,base+need,Nat.add_le_add_left path.cost_le_need _,?_⟩
    intro gas
    let frame := { f with gas }
    have r := reach (f := frame) installed free ok path
    split
    · next low =>
      have h : run j frame = eval j (Execution.start j frame) := by
        simp only [run,show precompile frame.codeAt = false from native,Bool.false_eq_true,↓reduceIte]
        rfl
      exact h.trans (r.2 low)
    next enough =>
      let q := applyStorage (ready j frame) cost cpu st
      have last : step q = .halt (.returned (EVM.write 32 1)) (gas-(base+cost)) := by
        have endStep : EVM.Storage.step (image q) (Pure.input q.env) (context q.journal q.env)
            q.cpu (project q.journal q.env.owner) = .halt 0 false (EVM.write 32 1) :=
          (done cost cpu st).trans stop
        rw [step,endStep]
        simp only [Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,Bool.false_eq_true]
        rw [← Nat.sub_sub]
        rfl
      exact run_of_path (f := frame) native (r.1 (Nat.le_of_not_gt enough)) (halt last j)
  | @refused cost cpu st path stop =>
    have r := reach installed free ok path
    refine ⟨base+cost,?_⟩
    split
    · next low => exact initial.trans (r.2 low)
    next enough =>
      let q := applyStorage (ready j f) cost cpu st
      have last : step q = .halt (.reverted []) (f.gas-(base+cost)) := by
        rw [step,done cost cpu st,stop]
        simp only [Nat.not_lt_zero,↓reduceIte,Nat.sub_zero]
        rw [← Nat.sub_sub]
        rfl
      exact run_of_path native (r.1 (Nat.le_of_not_gt enough)) (halt last j)
  | @exception cost need cpu st path stop =>
    have r := reach installed free ok path
    by_cases low : f.gas < base+need
    · exact initial.trans (r.2 low)
    have last : step (applyStorage (ready j f) cost cpu st) = .halt .exception 0 := by
      rw [step,done cost cpu st,stop]
    exact run_of_path native (r.1 (Nat.le_of_not_gt low)) (halt last j)

theorem post_represents {st : EVM.Storage.State} {e : EVM.Storage.Env} {dst n : Nat}
    (rep : Represents st s) (caller : e.caller < 2^160) (clean : dst < 2^160)
    (fits : n ≤ U s e.caller) :
    Represents (post st e dst n) (transfer s e.caller dst n) := by
  unfold post
  by_cases zero : n = 0
  · rw [ite_eq_left zero,show transfer s e.caller dst n = s from by
      subst n
      funext k
      simp [transfer,DSL.move,DSL.credit,DSL.replace]
      <;> split <;> simp_all]
    exact rep.same (by intros; rfl)
  rw [ite_eq_right zero]
  by_cases self : e.caller = dst
  · rw [ite_eq_left self,← self,transfer,DSL.move_self fits]
    exact rep.same (by intros; rfl)
  rw [ite_eq_right self]
  exact (rep.moved (e := e) caller clean n).same (by intros; rfl)

theorem post_logs (st : EVM.Storage.State) (e : EVM.Storage.Env) (dst n : Nat) :
    (post st e dst n).logs =
      st.logs ++ [⟨e.self,[topic,e.caller,dst],EVM.write 32 n⟩] := by
  unfold post
  split <;> first | rfl | split <;> rfl

/-- Complete frame from byte 0. The cap is a reachable-state condition on
    total LP units and implies both local no-overflow bounds. -/
private theorem transfer_all (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (pool : f.owner.val = 256) (free : Free j f) (ok : Decodes .transfer (Pure.input f))
    (rep : Represents (project j f.owner) s) (pre : Valid s) (cap : S s ≤ 10^36) :
    let dst := arg (Pure.input f) 4
    let n := arg (Pure.input f) 36
    AllGas j f (if f.sender.val ≠ 0 ∧ dst ≠ 0 ∧ dst ≠ 256 ∧ n ≤ U s f.sender.val then
      if f.readOnly then .fault
      else .commit (post (project j f.owner) (context j f) dst n)
    else .reject) := by
  have clean := (clean_iff _ _).mp ok.2.2 rfl
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide : 0 < 2^160)] at clean
  have small (x : Nat) (hx : x < 2^160) :
      (project j f.owner).current (slotOf x) ≤ 10^36 := by
    rw [rep.units x hx]
    exact Nat.le_trans (pre.limit x) cap
  have h := LP.body (i := Pure.input f) (e := context j f)
    (dst := arg (Pure.input f) 4) (n := arg (Pure.input f) 36)
    (by unfold arg; rfl) (by unfold arg; rfl) f.sender.isLt clean
    (small _ f.sender.isLt) (small _ clean)
  have endResult := atEnd native installed free ok h
  rw [result,rep.units (context j f).caller f.sender.isLt,show (context j f).self = 256 from pool] at endResult
  exact endResult

/-- Complete frame from byte 0. The cap is a reachable-state condition on
    total LP units and implies both local no-overflow bounds. -/
theorem transfer_run (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (pool : f.owner.val = 256) (free : Free j f) (ok : Decodes .transfer (Pure.input f))
    (rep : Represents (project j f.owner) s) (pre : Valid s) (cap : S s ≤ 10^36) :
    let dst := arg (Pure.input f) 4
    let n := arg (Pure.input f) 36
    Agrees j f (if f.sender.val ≠ 0 ∧ dst ≠ 0 ∧ dst ≠ 256 ∧ n ≤ U s f.sender.val then
      if f.readOnly then .fault
      else .commit (post (project j f.owner) (context j f) dst n)
    else .reject) :=
  current (transfer_all native installed pool free ok rep pre cap)

theorem progress (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (pool : f.owner.val = 256) (free : Free j f) (ok : Decodes .transfer (Pure.input f))
    (rep : Represents (project j f.owner) s) (pre : Valid s) (cap : S s ≤ 10^36)
    (rw : f.readOnly = false)
    (sender : f.sender.val ≠ 0) (dst : arg (Pure.input f) 4 ≠ 0)
    (other : arg (Pure.input f) 4 ≠ 256)
    (funds : arg (Pure.input f) 36 ≤ U s f.sender.val) :
    ∃ cost need, cost ≤ need ∧ ∀ gas, need ≤ gas →
      run j {f with gas} = some
        ⟨patch j f.owner (post (project j f.owner) (context j f)
           (arg (Pure.input f) 4) (arg (Pure.input f) 36)),
         .returned (EVM.write 32 1),gas-cost,[]⟩ := by
  have h := transfer_all native installed pool free ok rep pre cap
  dsimp only at h
  rw [ite_eq_left ⟨sender,dst,other,funds⟩,ite_eq_right (by simp [rw])] at h
  obtain ⟨cost,need,le,meter⟩ := h
  exact ⟨cost,need,le,fun gas hg => (meter gas).trans (ite_eq_right (Nat.not_lt_of_ge hg))⟩

end FormalEVM.Liquidity.LP
