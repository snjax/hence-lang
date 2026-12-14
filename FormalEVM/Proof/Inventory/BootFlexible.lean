import FormalEVM.Proof.Inventory.Boot

/- A short constructor can borrow an existing empty-revert arm from the
   embedded runtime. Both the immediate and the JUMPDEST check use the
   full initcode, including the instructions before the runtime image. -/
namespace FormalEVM.Proof.Inventory.Boot.Flexible
open EVM IR.Region DSL.Inventory

def legacy (c : Bytes) := (c[1]?.getD 0).toNat == 0x15
def destination (c : Bytes) := read (width (c[1]?.getD 0).toNat) (c.drop 2)
def start (c : Bytes) := advance 1 (destination c) + 1

def header (c : Bytes) :=
  let dst := destination c
  sees c 0 [.op 0x34] && literal c 1 dst && decide (dst ≠ 0) &&
    sees c (advance 1 dst) [.op 0x57] && IR.Region.reject c dst

def checked (d : Scheme) (slot : String → Nat) (c rt : Bytes) :=
  if legacy c then Boot.checked d slot c rt else
  let pc := lastPC slot d.initial (start c)
  decide (c.length ≤ 49152) && Deployment.validCode rt && header c &&
    writes slot c d.initial (start c) && trailer c rt pc &&
    decide (offset pc rt.length ≤ destination c)

def cost (d : Scheme) (slot : String → Nat) (c rt : Bytes)
    (addr : Nat) (access : Deployment.AccessList) :=
  (if legacy c then 19 else 15) + charges slot d.initial (Deployment.initial addr access) +
    returnFee rt.length

def rejectFee (c : Bytes) := if legacy c then 22 else 20

def receipt (d : Scheme) (slot : String → Nat) (c rt : Bytes)
    (addr value gas : Nat) (access : Deployment.AccessList) : Deployment.Receipt :=
  let intrinsic := Deployment.base c + Deployment.accessFee access
  if value = 0 then
    Deployment.install gas intrinsic (intrinsic + cost d slot c rt addr access + Deployment.deposit rt)
      rt (post d slot addr access)
  else Deployment.reject gas intrinsic (intrinsic + rejectFee c) []

variable {d : Scheme} {slot : String → Nat} {c rt : Bytes}

private theorem branch (h : header c = true) (value : Nat) :
    Path c ⟨[],value⟩ {} 15 ⟨if value = 0 then start c else destination c,[],[]⟩ := by
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,p⟩,nz⟩,j⟩,r⟩ := h
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at a j
  have paid := push (i := ⟨[],value⟩) (xs := [value]) p (by simp)
  rw [pushFee,ite_eq_right nz] at paid
  have dst := of_decide_eq_true (Bool.and_eq_true_iff.mp r).2
  refine Path.first (g := 2) (b := ⟨1,[value],[]⟩) ?_ (by simp) ?_
  · change step c ⟨[],value⟩ ⟨0,[],[]⟩ = _
    simp only [step,a.1]
  exact paid.trans (extra := 10) (.first (Steps.conditional j.1 dst) (by simp) (.refl _))

theorem runFresh (h : checked d slot c rt = true)
    (sender addr value gas : Nat) (access : Deployment.AccessList)
    (fresh : Fresh slot d.initial (Deployment.initial addr access)) :
    Deployment.run c sender addr value gas access =
      receipt d slot c rt addr value gas access := by
  by_cases old : legacy c = true
  · simp only [checked,old,↓reduceIte] at h
    rw [Boot.runFresh h sender addr value gas access fresh]
    simp only [receipt,Boot.receipt,cost,Boot.cost,rejectFee,old,↓reduceIte]
  rw [checked, ite_eq_right old] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨small,code⟩,head⟩,stores⟩,endCode⟩,_⟩ := h
  simp only [receipt,cost,rejectFee,ite_eq_right old]
  have pre := branch head value
  by_cases z : value = 0
  · subst value
    rw [ite_eq_left rfl] at pre ⊢
    refine Deployment.success small code (refund fresh) ?_ gas
    intro budget
    have writesDone := Storage.join (Storage.Path.ofPure pre) (pathWrites sender addr fresh stores)
    obtain ⟨last,halt⟩ := copy endCode ⟨[],0⟩
    exact Storage.stop (Storage.join writesDone (Storage.Path.ofPure last))
      (Storage.step_halt halt) budget
  · rw [ite_eq_right z] at pre ⊢
    exact Deployment.reversion small (IR.Region.abort (Bool.and_eq_true_iff.mp head).2
      (by simp) (Storage.Path.ofPure pre)) gas

end FormalEVM.Proof.Inventory.Boot.Flexible
