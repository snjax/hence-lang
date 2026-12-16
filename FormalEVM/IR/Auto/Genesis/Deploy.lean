import FormalEVM.IR.Auto.Genesis.Install
import FormalEVM.IR.Auto.Genesis.Creator

namespace FormalEVM.IR.Auto.Genesis
open EVM Proof.Inventory.Boot
open Flexible (legacy start destination rejectFee)

private def table (g : Genesis) : DSL.Inventory.Scheme := ⟨"",[],g.fixed,[]⟩

/-- The literal-only constructor retains its original checker. A creator
    store can have a stipend guard, covered by the code deposit. -/
def checked (g : Genesis) (slot : String → Nat) (c rt : Bytes) : Bool :=
  if g.callers = [] ∧ g.endowed = [] then Flexible.checked (table g) slot c rt else
  let fixedPC := after slot g.callers (start c)
  let bankPC := lastPC slot g.fixed fixedPC
  let endPC := Endow.after g.endowed bankPC
  !legacy c && decide (c.length ≤ 49152) && Deployment.validCode rt &&
  decide (2301 ≤ Deployment.deposit rt) && Flexible.header c &&
  installs slot c g.callers (start c) && writes slot c g.fixed fixedPC &&
  Endow.writes c g.endowed bankPC &&
  trailer c rt endPC && decide (offset endPC rt.length ≤ destination c)

def cost (g : Genesis) (slot : String → Nat) (c rt : Bytes)
    (sender : Nat) (s : Storage.State) :=
  (if legacy c then 19 else 15) + fee slot sender g.callers s +
    charges slot g.fixed (stamp slot sender g.callers s) +
    Endow.fee sender g.endowed (scalars slot g sender s) + returnFee rt.length

def receipt (g : Genesis) (slot : String → Nat) (c rt : Bytes)
    (sender addr value gas : Nat) (access : Deployment.AccessList) : Deployment.Receipt :=
  let intrinsic := Deployment.base c + Deployment.accessFee access
  let s := Deployment.initial addr access
  if value = 0 then
    Deployment.install gas intrinsic (intrinsic + cost g slot c rt sender s + Deployment.deposit rt)
      rt (apply slot g sender s)
  else Deployment.reject gas intrinsic (intrinsic + rejectFee c) []

variable {c rt : Bytes} {g : Genesis} {slot : String → Nat}

theorem run (ok : checked g slot c rt = true)
    (keys : (g.targets.map slot).Nodup) (sender addr value gas access) :
    Deployment.run c sender addr value gas access = receipt g slot c rt sender addr value gas access := by
  by_cases no : g.callers = [] ∧ g.endowed = []
  · simp only [checked,ite_eq_left no] at ok
    have h : Fresh slot (table g).initial (Deployment.initial addr access) := by
      refine ⟨?_,fun _ _ => rfl⟩
      simpa [targets,table,no.1,List.map_map,Function.comp_def] using keys
    rw [Flexible.runFresh ok sender addr value gas access h]
    simp only [Flexible.receipt,Flexible.cost,post,table,receipt,cost,apply,scalars,no.1,no.2,
      Endow.apply,Endow.fee,stamp,fee,Nat.add_zero]
  simp only [checked,ite_eq_right no,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨mode,small⟩,valid⟩,deposit⟩,head⟩,owners⟩,stores⟩,grants⟩,endCode⟩,_⟩ := ok
  have pre := Flexible.branch head value
  simp only [receipt,cost,rejectFee,mode,Bool.false_eq_true,↓reduceIte]
  by_cases z : value = 0
  · subst value
    rw [ite_eq_left rfl] at pre ⊢
    obtain ⟨h,r⟩ := fresh (s := Deployment.initial addr access) sender keys (fun _ => rfl)
    obtain ⟨n,body,lim⟩ := path (s := Deployment.initial addr access) (i := ⟨[],0⟩)
      sender addr owners
    have wrote := ((Storage.Path.ofPure pre).trans body).trans (pathWrites sender addr h stores)
    obtain ⟨_,endow,bound,back⟩ := Endow.path
      (s := scalars slot g sender (Deployment.initial addr access)) (i := ⟨[],0⟩)
      sender addr grants
    obtain ⟨last,halt⟩ := copy endCode ⟨[],0⟩
    refine installed small valid (back.trans r) ?_ ((wrote.trans endow).trans (Storage.Path.ofPure last)) halt gas
    omega
  · rw [ite_eq_right z] at pre ⊢
    exact Deployment.reversion small (Region.abort (Bool.and_eq_true_iff.mp head).2
      (by simp) (Storage.Path.ofPure pre)) gas

end FormalEVM.IR.Auto.Genesis
