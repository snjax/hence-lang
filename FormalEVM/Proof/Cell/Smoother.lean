import FormalEVM.DSL.Examples.Smoother
import FormalEVM.Proof.Cell.Committed
import FormalEVM.Proof.Cell.Funded
import FormalEVM.Proof.Cell.Installed

namespace FormalEVM.Proof.Cell
open EVM
open DSL.Examples (Smoother)
open DSL.Examples.Smoother (level reference Envelope)
set_option maxRecDepth 10000

variable {prices : Prices} {init rt code : Bytes} {intrinsic paid fee : Nat}
  {creator account value budget used gas : Nat} {access : EVM.Deployment.AccessList}
  {s final : Storage.State} {calls : List Invocation} {rs : List Result}

theorem smootherTotal : Total Smoother.formula :=
  fun _ _ left right => ⟨_,Smoother.computes left right⟩

/-- All accepted samples are decoded from the actual machine exits,
    including when malformed, static or underfunded frames are interleaved. -/
structure Smoothed (ys : List Nat) (s final : Storage.State) : Prop where
  framed : ∀ k, k ≠ 0 → final.current k = s.current k
  word : final.current 0 < modulus
  exact : final.current 0 = ys.foldl Smoother.step 0
  error : ∃ r, (reference 0 ys).num = final.current 0 * 4^ys.length + r ∧
    r ≤ 3 * (4^ys.length - 3^ys.length) ∧ r < 3 * 4^ys.length

theorem Package.smooth (cert : Package prices Smoother init rt intrinsic paid fee)
    (sender : creator < 2^160)
    (created : EVM.Deployment.run init creator account value budget access = .created code s used)
    (addr : ∀ i ∈ calls, i.env.caller < 2^160)
    (run : series code s calls = (rs,final)) :
    value = 0 ∧ code = rt ∧ s = EVM.Deployment.initial account access ∧
      used = paid + EVM.Deployment.accessFee access ∧
      Smoothed (inputs "observe" calls rs) s final := by
  obtain ⟨zero,rfl,rfl,rfl,_,rep⟩ := cert.installed sender created
  obtain ⟨frame,t,post,history⟩ := cert.committed Smoother.shape addr (rep "level") run
  obtain ⟨result,_,bound⟩ := Smoother.history (by decide) history
  refine ⟨zero,rfl,rfl,rfl,frame,post.2,post.1.trans result,?_⟩
  rw [post.1]
  exact bound.error

/-- A complete run reaching the maximum rounding error at every k. All
    k sample calls receive a success receipt in separate fresh transactions.
    They leave the stored level at zero despite the constant signal 3. -/
theorem Package.smoothExtremal (cert : Package prices Smoother init rt intrinsic paid fee)
    (sender : creator < 2^160) (deploy : max intrinsic paid ≤ budget)
    (funds : 22113 + prices.updateCost + fee ≤ gas) (account k : Nat) :
    let ys := List.replicate k 3
    let calls := ys.map (encoded "observe" account creator gas)
    let start := EVM.Deployment.initial account []
    ∃ rs final,
      EVM.Deployment.run init creator account 0 budget [] = .created rt start paid ∧
      series rt start calls = (rs,final) ∧ Completed rs ∧ inputs "observe" calls rs = ys ∧
      final.current 0 = 0 ∧ (reference 0 ys).num = 3 * (4^k - 3^k) := by
  let ys := List.replicate k 3
  let steps := ys.map (encoded "observe" account creator gas)
  let initial := EVM.Deployment.initial account []
  have created : EVM.Deployment.run init creator account 0 budget [] = .created rt initial paid :=
    cert.deployment.created.mpr ⟨rfl,deploy,rfl,rfl,rfl⟩
  rcases run : series rt initial steps with ⟨os,t⟩
  obtain ⟨abstract,ideal⟩ := Smoother.extremal k
  have rep : Represents "level" initial DSL.empty := ⟨rfl,by change 0 < modulus; decide⟩
  obtain ⟨complete,eq⟩ := cert.funded Smoother.shape smootherTotal sender funds rep
    abstract.arguments run
  have addr : ∀ i ∈ steps, i.env.caller < 2^160 := by
    intro i member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    exact sender
  obtain ⟨_,_,_,_,actual⟩ := cert.smooth sender created addr run
  rw [eq] at actual
  have zero := (Smoother.history (by decide) abstract).1
  exact ⟨os,t,created,run,complete,eq,actual.exact.trans zero.symm,ideal⟩

end FormalEVM.Proof.Cell
