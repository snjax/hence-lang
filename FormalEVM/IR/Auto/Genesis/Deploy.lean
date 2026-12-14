import FormalEVM.IR.Auto.Genesis.Creator

namespace FormalEVM.IR.Auto.Genesis
open EVM Proof.Inventory.Boot
open Flexible (legacy start destination rejectFee)

private def table (g : Genesis) : DSL.Inventory.Scheme := ⟨"",[],g.fixed,[]⟩

/-- The literal-only constructor retains its original checker. A creator
    store can have a stipend guard, covered by the code deposit. -/
def checked (g : Genesis) (slot : String → Nat) (c rt : Bytes) : Bool :=
  if g.callers.isEmpty then Flexible.checked (table g) slot c rt else
  let fixedPC := after slot g.callers (start c)
  let endPC := lastPC slot g.fixed fixedPC
  !legacy c && decide (c.length ≤ 49152) && Deployment.validCode rt &&
  decide (2301 ≤ Deployment.deposit rt) && Flexible.header c &&
  installs slot c g.callers (start c) && writes slot c g.fixed fixedPC &&
  trailer c rt endPC && decide (offset endPC rt.length ≤ destination c)

def cost (g : Genesis) (slot : String → Nat) (c rt : Bytes)
    (sender : Nat) (s : Storage.State) :=
  (if legacy c then 19 else 15) + fee slot sender g.callers s +
    charges slot g.fixed (stamp slot sender g.callers s) + returnFee rt.length

def receipt (g : Genesis) (slot : String → Nat) (c rt : Bytes)
    (sender addr value gas : Nat) (access : Deployment.AccessList) : Deployment.Receipt :=
  let intrinsic := Deployment.base c + Deployment.accessFee access
  let s := Deployment.initial addr access
  if value = 0 then
    Deployment.install gas intrinsic (intrinsic + cost g slot c rt sender s + Deployment.deposit rt)
      rt (apply slot g sender s)
  else Deployment.reject gas intrinsic (intrinsic + rejectFee c) []

variable {c rt : Bytes} {g : Genesis} {slot : String → Nat}

/-- When a write has a separate stipend guard, out of gas may occur at
    the write itself or at code deposit. The resulting receipt is identical. -/
private theorem installed {sender addr paid need : Nat} {s : Storage.State}
    {access : Deployment.AccessList} {f : Frame}
    (small : c.length ≤ 49152) (valid : Deployment.validCode rt = true)
    (zero : s.refund = 0) (lim : need ≤ paid + Deployment.deposit rt)
    (path : Storage.Path c ⟨[],0⟩ {caller := sender,self := addr}
      {} (Deployment.initial addr access) paid need f s)
    (halt : step c ⟨[],0⟩ f = .halt 0 false rt) (gas : Nat) :
    Deployment.run c sender addr 0 gas access =
      Deployment.install gas (Deployment.base c + Deployment.accessFee access)
        (Deployment.base c + Deployment.accessFee access + paid + Deployment.deposit rt) rt s := by
  unfold Deployment.run Deployment.install
  simp only [Nat.not_lt_of_ge small,false_or]
  split
  · rfl
  have enough := path.cost_le_need
  rw [Storage.finish path (Storage.step_halt halt)]
  simp only [Nat.add_zero, Nat.max_eq_left path.cost_le_need, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [ite_eq_left (by omega)]
    rfl
  rw [Deployment.finish,valid,zero]
  split
  · rw [ite_eq_right (by omega)]
    simp [Storage.cappedRefund]
    omega
  · next missing =>
      have h : ¬Deployment.deposit rt ≤ gas - (Deployment.base c + Deployment.accessFee access) - paid :=
        fun ok => missing ⟨rfl,ok⟩
      rw [ite_eq_left (by omega)]

theorem run (ok : checked g slot c rt = true)
    (keys : (g.targets.map slot).Nodup) (sender addr value gas access) :
    Deployment.run c sender addr value gas access = receipt g slot c rt sender addr value gas access := by
  by_cases no : g.callers = []
  · simp only [checked,no,List.isEmpty_nil,↓reduceIte] at ok
    have h : Fresh slot (table g).initial (Deployment.initial addr access) := by
      refine ⟨?_,fun _ _ => rfl⟩
      simpa [targets,table,no,List.map_map,Function.comp_def] using keys
    rw [Flexible.runFresh ok sender addr value gas access h]
    simp only [Flexible.receipt,Flexible.cost,post,table,receipt,cost,apply,no,stamp,fee,Nat.add_zero]
  have active : g.callers.isEmpty = false := List.isEmpty_eq_false_iff.mpr no
  simp only [checked,active,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mode,small⟩,valid⟩,deposit⟩,head⟩,owners⟩,stores⟩,endCode⟩,_⟩ := ok
  have pre := Flexible.branch head value
  simp only [receipt,cost,rejectFee,mode,Bool.false_eq_true,↓reduceIte]
  by_cases z : value = 0
  · subst value
    rw [ite_eq_left rfl] at pre ⊢
    obtain ⟨h,r⟩ := fresh (s := Deployment.initial addr access) sender keys (fun _ => rfl)
    obtain ⟨n,body,lim⟩ := path (s := Deployment.initial addr access) (i := ⟨[],0⟩)
      sender addr owners
    have wrote := ((Storage.Path.ofPure pre).trans body).trans (pathWrites sender addr h stores)
    obtain ⟨last,halt⟩ := copy endCode ⟨[],0⟩
    refine installed small valid r ?_ (wrote.trans (Storage.Path.ofPure last)) halt gas
    omega
  · rw [ite_eq_right z] at pre ⊢
    exact Deployment.reversion small (Region.abort (Bool.and_eq_true_iff.mp head).2
      (by simp) (Storage.Path.ofPure pre)) gas

end FormalEVM.IR.Auto.Genesis
