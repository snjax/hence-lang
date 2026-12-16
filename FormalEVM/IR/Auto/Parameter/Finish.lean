import FormalEVM.IR.Auto.Parameter.Entry

namespace FormalEVM.IR.Auto.Parameter
open EVM Region

variable {c m data rt : Bytes} {i : Input} {pc k x sender addr paid : Nat}
    {s : Storage.State} {stack : List Nat} {access : Deployment.AccessList}

theorem abortPlain (arm : reject c pc = true) (lim : stack.length ≤ 1022)
    (path : Storage.Plain c ⟨[],0⟩ {caller := sender,self := addr} {} (Deployment.initial addr access)
      paid ⟨pc,stack,m⟩ (Deployment.initial addr access)) (small : c.length ≤ 49152) (gas : Nat) :
    Deployment.run c sender addr 0 gas access =
      Deployment.reject gas (Deployment.base c + Deployment.accessFee access)
        (Deployment.base c + Deployment.accessFee access + (paid+5)) [] := by
  simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at arm
  obtain ⟨⟨a,b,d,f,_⟩,_⟩ := arm
  have pre : Path c ⟨[],0⟩ ⟨pc,stack,m⟩ 5 ⟨pc+3,0::0::stack,m⟩ := by
    refine Path.first (g := 1) (b := ⟨pc+1,stack,m⟩) ?_ (by simp; omega) ?_
    · simp only [step,a]
    refine Path.first (g := 2) (b := ⟨pc+2,0::stack,m⟩) ?_ (by simp; omega) ?_
    · simp only [step,b]
    refine Path.first (g := 2) (b := ⟨pc+3,0::0::stack,m⟩) ?_ (by simp; omega) (.refl _)
    simp only [step,d]
  refine Deployment.reversion small (fun budget =>
    Storage.stop (Storage.join path (Storage.Path.ofPure pre)) (Storage.step_halt ?_) budget) gas
  simp [step,f,expand,slice]

theorem abortWithMemory (arm : reject c pc = true) (lim : stack.length ≤ 1022)
    (path : Path c ⟨[],0⟩ {} paid ⟨pc,stack,m⟩) (small : c.length ≤ 49152)
    (sender addr gas : Nat) (access : Deployment.AccessList) :
    Deployment.run c sender addr 0 gas access =
      Deployment.reject gas (Deployment.base c + Deployment.accessFee access)
        (Deployment.base c + Deployment.accessFee access + (paid+5)) [] :=
  abortPlain arm lim (Storage.Path.ofPure path) small gas

theorem release (op : (c[pc]?.getD 0).toNat = 0xf3) (rt data : Bytes) :
    step c i ⟨pc,[0,rt.length],rt ++ data⟩ = .halt 0 false rt := by
  have le : words rt.length ≤ words (rt ++ data).length := by
    simp only [words,List.length_append]
    omega
  have fit : memCost rt.length ≤ memCost (rt ++ data).length :=
    Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.div_le_div_right (Nat.pow_le_pow_left le _))
  rw [List.length_append] at fit
  simp [step,op,expand,slice,Nat.sub_eq_zero_of_le fit]

def spent (paid key x : Nat) (s : Storage.State) :=
  paid + 3 + price s {} key x + 2

/-- The store is checked even for zero values. An access list may change
    its price and leave the stipend condition as a separate obligation. -/
theorem save (ok : sees c pc (install k) = true)
    (before : Path c ⟨[],0⟩ {} paid ⟨pc,[x,rt.length],rt ++ data⟩)
    (small : c.length ≤ 49152) (valid : Deployment.validCode rt = true)
    (deposit : 2301 ≤ Deployment.deposit rt)
    (sender addr gas : Nat) (access : Deployment.AccessList) :
    let s := Deployment.initial addr access
    let base := Deployment.base c + Deployment.accessFee access
    Deployment.run c sender addr 0 gas access =
      Deployment.install gas base (base + spent paid k x s + Deployment.deposit rt)
        rt (s.store {} k x) := by
  simp only [install,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨p,a⟩,st,z,out,_⟩ := ok
  have key : Path c ⟨[],0⟩ ⟨pc,[x,rt.length],rt ++ data⟩ 3
      ⟨pc+2,[k,x,rt.length],rt ++ data⟩ := by
    exact .first (Proof.Steps.push1 p a) (by simp) (.refl _)
  have value := store (i := ⟨[],0⟩) (mem := rt ++ data) (xs := [rt.length])
    (s := Deployment.initial addr access) (e := {caller := sender, self := addr})
    (k := k) (v := x) st rfl (by simp)
  let s := Deployment.initial addr access
  change Storage.Path _ _ _ _ _ (price s {} k x) (max 2301 (price s {} k x)) _
    (s.store {} k x) at value
  have endPC : Path c ⟨[],0⟩ ⟨pc+3,[rt.length],rt ++ data⟩ 2
      ⟨pc+4,[0,rt.length],rt ++ data⟩ := by
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,z]
  have path := ((Storage.Path.ofPure (before.trans key)).trans value).trans (Storage.Path.ofPure endPC)
  exact Genesis.installed small valid (by
    by_cases zero : x = 0 <;> simp [s,Deployment.initial,Storage.State.store,Storage.refundDelta,zero])
    (by omega) path (release out rt data) gas

end FormalEVM.IR.Auto.Parameter
