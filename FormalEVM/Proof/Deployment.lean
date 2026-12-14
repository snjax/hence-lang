import FormalEVM.EVM.Deployment
import FormalEVM.Certificates.Add
import FormalEVM.Certificates.Sub
import FormalEVM.Certificates.Mul
import FormalEVM.Certificates.Div

namespace FormalEVM.Proof.Deployment
open EVM EVM.Deployment Certificates
set_option maxRecDepth 12000

/-- Exact totals for any access list. An empty list gives the two supplied
    constants. Creation with value executes the certified nonpayable guard. -/
structure Price (c : DSL.Contract) (init rt : Bytes) (intrinsic paid : Nat) : Prop where
  initSpec : ∀ sender, DSL.Ty.address.fits sender = true → ∀ out s,
    c.initializes sender [] out s ↔ out = DSL.Outcome.ofValue (some 0) ∧ s = DSL.empty
  receipt : ∀ sender addr value gas access,
    EVM.Deployment.run init sender addr value gas access =
      if value = 0 then
        install gas (intrinsic + accessFee access) (paid + accessFee access)
          rt (initial addr access)
      else reject gas (intrinsic + accessFee access) (intrinsic + 20 + accessFee access) []

theorem ofBoot {c : DSL.Contract} {init rt : Bytes} {cost intrinsic paid : Nat}
    (initSpec : ∀ sender, DSL.Ty.address.fits sender = true → ∀ out s,
      c.initializes sender [] out s ↔ out = DSL.Outcome.ofValue (some 0) ∧ s = DSL.empty)
    (deploy : ∀ i gas, EVM.run init i gas = (boot rt cost i).settle gas)
    (prices : init.length ≤ 49152 ∧ validCode rt = true ∧ base init = intrinsic ∧
      intrinsic + cost + deposit rt = paid) : Price c init rt intrinsic paid := by
  obtain ⟨small,valid,basePrice,total⟩ := prices
  refine ⟨initSpec,?_⟩
  intro sender addr value gas access
  have path (budget : Nat) :
      Storage.run init ⟨[],value⟩ {caller := sender,self := addr} budget (initial addr access) =
        ((boot rt cost ⟨[],value⟩).settle budget,initial addr access) := by
    rw [Storage.run_ofPure,deploy]
    rw [deploy,Bill.settle]
    split <;> nofun
  split
  next zero =>
    have h := success (sender := sender) (addr := addr) (value := value) (access := access)
      (cost := cost) (post := initial addr access) small valid rfl (by
        intro budget
        rw [path]
        by_cases ample : budget < cost <;> simp [boot,zero,Bill.settle,ample]) gas
    rw [basePrice,show intrinsic + accessFee access + cost + deposit rt = paid + accessFee access
        by omega] at h
    exact h
  next nonzero =>
    have h := reversion (sender := sender) (addr := addr) (value := value) (access := access)
      (cost := 20) (data := []) small (by
        intro budget
        rw [path]
        by_cases ample : budget < 20 <;> simp [boot,nonzero,Bill.settle,ample]) gas
    rw [basePrice,Nat.add_right_comm intrinsic (accessFee access) 20] at h
    exact h

theorem derived {c : DSL.Contract} {init rt : Bytes} {name : String}
    {sig cost successFee failure intrinsic paid : Nat} {m : DSL.Method}
    (cert : Binary c name sig init rt cost successFee failure m)
    (prices : init.length ≤ 49152 ∧ validCode rt = true ∧ base init = intrinsic ∧
      intrinsic + cost + deposit rt = paid) : Price c init rt intrinsic paid :=
  ofBoot cert.initSpec cert.deploy prices

theorem add : Price Examples.Add Add.init Add.rt 53964 62607 :=
  derived Add.certified (by decide +kernel)

theorem sub : Price Examples.Sub Sub.init Sub.rt 53996 63039 :=
  derived Sub.certified (by decide +kernel)

theorem mul : Price Examples.Mul Mul.init Mul.rt 54078 64121 :=
  derived Mul.certified (by decide +kernel)

theorem div : Price Examples.Div Div.init Div.rt 53948 62391 :=
  derived Div.certified (by decide +kernel)

end FormalEVM.Proof.Deployment
