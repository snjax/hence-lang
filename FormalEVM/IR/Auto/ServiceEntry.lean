import FormalEVM.IR.Auto.ServiceInstall
import FormalEVM.IR.Auto.ServiceDecoder

/-! Contract-independent entry certificate. Clients supply the literal sources,
    both byte strings and the price. Compilation choices are witnesses, never
    parameters of the external statement. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution

structure Entry (raw : List Nat) (deps : Imports) (initcode rt : Bytes) (base total : Nat) : Prop where
  creation : Installation initcode rt base total
  source : ∃ p, Translation raw deps p ∧ p.valid = true ∧ p.receive.isSome = true
  decoding : ∃ q ts receiver hs rs, Decoding raw deps rt q ts receiver hs rs
  rollback : ∀ {p : Program}, Translation raw deps p →
    ∀ {j : State} {f : World.Frame}, j.ledger.code f.codeAt = rt →
    World.Calls.precompile f.codeAt = false →
    ServiceRoute.route p (World.Pure.input f) = (.invalid,[]) →
    ∃ gas, World.Execution.run j f =
      if f.gas < gas then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - gas,[]⟩

theorem entry {raw : List Nat} {deps : Imports} {initcode rt : Bytes} {base total : Nat}
    {q : Bucket.Plan} {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}
    (boot : Installation initcode rt base total)
    (decoded : Decoding raw deps rt q ts receiver hs rs) :
    Entry raw deps initcode rt base total := by
  obtain ⟨p,src,valid,recv,_⟩ := decoded.admission.router.elaborated
  exact ⟨boot, ⟨p,src,valid,recv⟩, ⟨q,ts,receiver,hs,rs,decoded⟩,
    fun {_} src {_ _} bytes ordinary bad => decoded.rejects src bytes ordinary bad⟩

end FormalEVM.IR.Auto.ServiceReplay
