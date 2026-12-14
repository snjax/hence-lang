import FormalEVM.Registry.Paths
import FormalEVM.Registry.Model
import FormalEVM.World.PeerCall
import FormalEVM.Proof.WireWords

/-! The independent selector/decoder classifies every byte string. The
    child receives a newly canonicalized request, without any suffix. -/
namespace FormalEVM.Registry
open DSL.Service World World.Execution
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def getEndpoint : Endpoint := ⟨"getExchange",Exchange.Factory.signature.canonical,[.address]⟩
def setupEndpoint : Endpoint := ⟨"setup",setupABI.canonical,[.address]⟩

theorem endpoints (c : Config) : c.program.endpoints = [getEndpoint,setupEndpoint] := rfl

set_option maxHeartbeats 2200000 in
theorem setupSelector : EVM.methodID setupABI.canonical = 0x66d38203 := by decide +kernel

theorem unique (c : Config) : (c.program.endpoints.map IR.ServiceRoute.tag).Nodup := by
  rw [endpoints]
  change [EVM.methodID Exchange.Factory.signature.canonical,EVM.methodID setupABI.canonical].Nodup
  rw [Exchange.Factory.selector,setupSelector]
  decide

private theorem decode (c : Config) (e : Endpoint) (h : e ∈ c.program.endpoints)
    (types : e.types = [.address]) (i : EVM.Input) (xs : List Nat) :
    (i.value = 0 ∧ IR.ServiceRoute.route c.program i = (.named e.name,xs)) ↔
      allowed i ∧ EVM.read 4 i.data = IR.ServiceRoute.tag e ∧ xs = [arg i] := by
  rw [IR.ServiceRoute.named_iff c.valid (unique c) h,types]
  by_cases long : 4 ≤ i.data.length
  · rw [IR.ServiceRoute.decode_iff long]
    change (i.value = 0 ∧ 4 ≤ i.data.length ∧ EVM.read 4 i.data = IR.ServiceRoute.tag e ∧
      36 ≤ i.data.length ∧ (DSL.Ty.address.fits (arg i) && true) = true ∧ xs = [arg i]) ↔ _
    simp only [DSL.Ty.fits,Bool.and_true,decide_eq_true_eq,allowed,long]
    constructor
    · rintro ⟨z,_,sig,size,clean,rfl⟩;exact ⟨⟨z,size,clean⟩,sig,rfl⟩
    · rintro ⟨⟨z,size,clean⟩,sig,rfl⟩;exact ⟨z,trivial,sig,size,clean,rfl⟩
  · have short : ¬ 36 ≤ i.data.length := by omega
    simp [allowed,long,short]

theorem lookupABI (c : Config) (i : EVM.Input) (xs : List Nat) :
    (i.value = 0 ∧ IR.ServiceRoute.route c.program i = (.named "getExchange",xs)) ↔
      allowed i ∧ EVM.read 4 i.data = 0x06f2bf62 ∧ xs = [arg i] := by
  have h := decode c getEndpoint (by rw [endpoints]; exact .head _) rfl i xs
  rw [show IR.ServiceRoute.tag getEndpoint = 0x06f2bf62 from Exchange.Factory.selector] at h
  exact h

theorem setupABI_iff (c : Config) (i : EVM.Input) (xs : List Nat) :
    (i.value = 0 ∧ IR.ServiceRoute.route c.program i = (.named "setup",xs)) ↔
      allowed i ∧ EVM.read 4 i.data = 0x66d38203 ∧ xs = [arg i] := by
  have h := decode c setupEndpoint (by rw [endpoints]; exact .tail _ (.head _)) rfl i xs
  rw [show IR.ServiceRoute.tag setupEndpoint = 0x66d38203 from setupSelector] at h
  exact h

theorem setupChild (p : Process) (pool : Address) (i : EVM.Input)
    (ok : allowed i) (tag : EVM.read 4 i.data = 0x66d38203) :
    let child := PeerCall.child p pool 0 (i.data.take 36)
    let msg := request pool (arg i)
    IR.ServiceRoute.message msg = some (Pure.input child) ∧ msg.target = child.codeAt.val ∧
      msg.static p.env.readOnly = child.readOnly ∧ child.owner = child.codeAt ∧
      child.sender = p.env.owner := by
  have words : Wire.arguments setupABI.inputs [arg i] = some (EVM.write 32 (arg i)) := by
    simp [setupABI,Wire.arguments,Wire.pack,DSL.Ty.fits,ok.2.2]
  have size := ok.2.1
  have small : 4 ≤ i.data.length := by omega
  have full : 32 ≤ (i.data.drop 4).length := by simp;omega
  refine ⟨?_,rfl,by change Invocation.static p.env.readOnly _ = p.env.readOnly;cases p.env.readOnly <;> rfl,rfl,rfl⟩
  simp only [request,IR.ServiceRoute.message,words,setupSelector]
  change some (⟨EVM.write 4 0x66d38203 ++ EVM.write 32 (arg i),0⟩ : EVM.Input) = _
  have pair (m n : Nat) (d : Bytes) : d.take m ++ (d.drop m).take n = d.take (m+n) := by
    rw [← List.take_append_drop m (d.take (m+n)),List.take_take,List.drop_take,
      Nat.min_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  rw [←tag,arg,EVM.writeRead small,EVM.writeRead full,pair 4 32]
  rfl

end FormalEVM.Registry
