import FormalEVM.Liquidity.Change
import FormalEVM.Liquidity.Revert
import FormalEVM.Proof.Blocks

namespace FormalEVM.Liquidity.Change
open World World.Execution World.Calls DSL.Examples.Liquidity

def cursor (d : Side) (j : State) (f : Frame) (g : Nat) (a : EVM.Frame)
    (st : EVM.Storage.State) :=
  point (patch j f.owner st) f (entryCost (methodOf d) + g) a

def Trace (d : Side) (j : State) (f : Frame) (g : Nat) (a : EVM.Frame)
    (st : EVM.Storage.State) : Prop :=
  Straight (beginBody j f (methodOf d)) g (cursor d j f g a st)

def Rejected (d : Side) (j : State) (f : Frame) : Prop :=
  ∃ g stack t, Trace d j f g ⟨58,stack,[]⟩ t ∧ stack.length ≤ 1022

def Complete (d : Side) (j : State) (f : Frame) (s : DSL.State) : Prop :=
  if Allowed d f s then
    Trace d j f (bodyCost d f (project j f.owner)) (target d f s)
      (warmed d f (project j f.owner))
  else Rejected d j f

variable {j : State} {f : Frame} {d : Side} {g h : Nat} {a b : EVM.Frame}
    {st t : EVM.Storage.State} {s : DSL.State} {stack : List Nat}

theorem Trace.start (d : Side) (j : State) (f : Frame) :
    Trace d j f 0 (body (Pure.input f) (methodOf d)) (project j f.owner) := by
  unfold Trace cursor
  rw [patch_project,Nat.add_zero]
  exact ⟨fun _ _ _ h => h,fun low => by omega,by simp [beginBody],rfl⟩

theorem Trace.more (lead : Trace d j f g a st)
    (installed : j.ledger.code f.codeAt = code)
    (path : EVM.Storage.Plain code (Pure.input f) (context j f) a st h b t) :
    Trace d j f (g+h) b t := by
  let p := cursor d j f g a st
  have localPath : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) h b t := by
    rw [show image p = code from installed,show project p.journal p.env.owner = st from
      project_patch j f.owner st]
    exact path
  unfold Trace at lead ⊢
  simpa only [p,cursor,point,applyStorage,patch_patch,Nat.sub_sub,Nat.add_assoc] using
    lead.trans (Straight.storage (p := p) localPath)

theorem Trace.address {pc : Nat} (lead : Trace d j f g ⟨pc,stack,[]⟩ st)
    (installed : j.ledger.code f.codeAt = code)
    (op : (code[pc]?.getD 0).toNat = 0x30) (small : stack.length + 1 ≤ 1024) :
    Trace d j f (g+2) ⟨pc+1,f.owner.val::stack,[]⟩ st := by
  let p := cursor d j f g ⟨pc,stack,[]⟩ st
  have addr := step_address (p := p) (by rw [opcode,show image p = code from installed]; exact op)
  unfold Trace at lead ⊢
  simpa only [p,cursor,point,next,Nat.sub_sub,Nat.add_assoc] using
    lead.trans (Straight.single addr (by decide) small)

theorem Trace.reject (lead : Trace d j f g ⟨58,stack,[]⟩ st)
    (small : stack.length ≤ 1022) (bad : ¬ Allowed d f s) : Complete d j f s := by
  rw [Complete,ite_eq_right bad]
  exact ⟨_,_,_,lead,small⟩

theorem rejectedOfTrace (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (methodOf d) (Pure.input f))
    (failed : Rejected d j f) :
    ∃ fee, run j f = if f.gas < fee then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-fee,[]⟩ := by
  obtain ⟨g,stack,t,mid,small⟩ := failed
  unfold Trace at mid
  let q := cursor d j f g ⟨58,stack,[]⟩ t
  have lead := enter installed free ok
  have tail := revertEmpty (p := q) installed rfl small j
  have gas : (beginBody j f (methodOf d)).env.gas = f.gas - entryCost (methodOf d) := rfl
  have paid : q.env.gas = f.gas - (entryCost (methodOf d) + g) := rfl
  rw [paid] at tail
  refine ⟨entryCost (methodOf d) + g + 5, ?_⟩
  rw [run,native]
  change eval j (start j f) = _
  split
  next low =>
    by_cases low1 : f.gas < entryCost (methodOf d)
    · exact lead.2 low1
    have path := lead.1 (Nat.le_of_not_gt low1)
    by_cases low2 : (beginBody j f (methodOf d)).env.gas < g
    · exact path j _ (mid.low low2 j)
    rw [ite_eq_left (by omega)] at tail
    exact path j _ (mid.path (by omega) j _ tail)
  next enough =>
    rw [ite_eq_right (by omega),Nat.sub_sub] at tail
    exact lead.1 (by omega) j _ (mid.path (by omega) j _ tail)

end FormalEVM.Liquidity.Change
