import FormalEVM.Exchange.Table
import FormalEVM.Examples.ExchangeRouter
import FormalEVM.DSL.Exchange.Full
import FormalEVM.IR.ServiceRoute

namespace FormalEVM.Exchange.Service
open EVM IR IR.ServiceRoute DSL.Service

/-- The closed 16-method implementation has no receive arm. -/
def base : Program := {base := DSL.Exchange.program}

theorem valid : base.valid = true := by decide +kernel

theorem linked : Covers base plan := by
  apply covers (r := router)
  exact List.Perm.refl _

theorem registered (m : Method) : method m ∈ DSL.Exchange.program.contract.methods := by
  rw [← complete]
  exact List.mem_map_of_mem (router.complete m)

theorem member (m : Method) : endpoint (method m) ∈ base.endpoints :=
  inherited (p := base) (registered m)

variable {m : Method} {i : Input} {xs : List Nat}

theorem decodes :
    (i.value = 0 ∧ route base i = (.named (method m).name,xs)) ↔
      StaticABI.Decodes (method m) i ∧ xs = StaticABI.args (method m) i :=
  decodes_iff valid (linked.distinct checked) (member m)

theorem start (zero : i.value = 0) (named : route base i = (.named (method m).name,xs))
    (e : Storage.Env) (s : Storage.State) :
    xs = StaticABI.args (method m) i ∧ Reached code i e s 235 ⟨router.pc m,[],[]⟩ s :=
  ServiceRoute.start (r := router) (m := m) valid (linked.distinct checked) (member m) zero named e s

namespace Full
open DSL.Exchange.Full (program)
open Examples.ExchangeRouter (signatures)

/-- The checked full dispatcher has a different method order. Prove the
    permutation on complete canonical signatures before applying Keccak. -/
theorem same : (program.endpoints.map Endpoint.canonical).Perm signatures := by decide +kernel

theorem linked : Covers program Examples.ExchangeRouter.plan := by
  unfold Covers
  rw [Examples.ExchangeRouter.wired]
  have h := same.map methodID
  rw [List.map_map] at h
  exact h

theorem distinct : (program.endpoints.map tag).Nodup :=
  linked.distinct Examples.ExchangeRouter.checked

/-- Old calls reach exactly the same named methods and argument lists in
    the 34-method source. No condition is imposed on other calldata. -/
theorem preserves :
    route program i = (.named (method m).name,xs) ↔
    route base i = (.named (method m).name,xs) := by
  have mem : endpoint (method m) ∈ program.endpoints :=
    inherited (p := program) (registered m)
  exact (named_iff DSL.Exchange.Full.valid distinct mem).trans
    (named_iff Service.valid (Service.linked.distinct checked) (member m)).symm

theorem decodes :
    (i.value = 0 ∧ route program i = (.named (method m).name,xs)) ↔
      StaticABI.Decodes (method m) i ∧ xs = StaticABI.args (method m) i := by
  rw [preserves,Service.decodes]

open Examples
variable {e : Endpoint}

/-- The complete table certifies dispatch to an arm. The method body must
    still implement all argument checks and the corresponding action. -/
theorem selected (mem : e ∈ program.endpoints) :
    route program i = (.named e.name,xs) ↔
      (∃ arm, Bucket.select ExchangeRouter.plan i = some arm ∧ arm.tag = tag e) ∧
      decode e.types ((i.data.drop 4).map UInt8.toNat) = some xs :=
  selected_iff ExchangeRouter.checked linked DSL.Exchange.Full.valid mem

theorem enter (mem : e ∈ program.endpoints) (named : route program i = (.named e.name,xs)) :
    ∃ arm ∈ ExchangeRouter.plan.methods, arm.tag = tag e ∧
      Path ExchangeRouter.code i {} (Bucket.cost ExchangeRouter.plan i) ⟨arm.pc,[arm.tag],[]⟩ :=
  ServiceRoute.enter ExchangeRouter.checked linked DSL.Exchange.Full.valid mem named

theorem receive (empty : (route program i).1 = .empty) :
    Path ExchangeRouter.code i {} (Bucket.cost ExchangeRouter.plan i) ⟨869,[Region.sig i],[]⟩ :=
  ServiceRoute.receive ExchangeRouter.checked rfl empty

theorem invalid :
    route program i = (.invalid,[]) ↔
      (i.data ≠ [] ∧ Bucket.select ExchangeRouter.plan i = none) ∨
      ∃ arm, Bucket.select ExchangeRouter.plan i = some arm ∧ ∃ e ∈ program.endpoints,
        arm.tag = tag e ∧ decode e.types ((i.data.drop 4).map UInt8.toNat) = none :=
  invalid_iff ExchangeRouter.checked linked

end Full
end FormalEVM.Exchange.Service
