import FormalEVM.IR.Auto.FactoryRun

/-! Connect a checked creation and initialization receipt to a declarative
    registry. The certificate must supply the actual CALL, storage projection
    and address. No gas constants or template details are required here. -/
namespace FormalEVM.IR.Auto.FactoryAgreement
open World World.Execution FactoryEntry FactoryABI DSL.AtomicFactory

variable {cfg : Config} {j : State} {f : Frame} {asset addr : Address}

def effects (addr : Address) (call : Observation) : List WireEffect :=
  [.deployed addr.val, .call call.frame.owner.val call.frame.value call.frame.data
    (if call.exit.success then some (Calls.data call.exit) else none)]

structure Initializes (cfg : Config) (caller addr asset : Address) (call : Observation) : Prop where
  kind : call.kind = .call 0
  sender : call.frame.sender = caller
  target : call.frame.owner = addr
  image : call.frame.codeAt = addr
  value : call.frame.value = 0
  payload : call.frame.data = setupData cfg asset.val
  done : call.exit = .returned []

theorem wire {caller : Address} {call : Observation}
    (ok : Initializes cfg caller addr asset call) :
    (effects addr call).mapM (unpack cfg) = some [.deployed addr.val, .setup addr.val asset.val] := by
  have arg : EVM.read 32 ((setupData cfg asset.val).drop 4) = asset.val := by
    rw [show (setupData cfg asset.val).drop 4 = EVM.write 32 asset.val from rfl,
        EVM.read_write,Nat.mod_eq_of_lt (Nat.lt_trans asset.isLt (by decide))]
  have fits : DSL.Ty.address.fits asset.val = true := decide_eq_true asset.isLt
  rw [effects,ok.target,ok.value,ok.payload,ok.done]
  have step : unpack cfg (.call addr.val 0 (setupData cfg asset.val) (some [])) =
      some (.setup addr.val asset.val) := by simp [unpack,arg,fits,guard]
  simp only [List.mapM_cons, List.mapM_nil, Calls.data, Exit.success, ↓reduceIte,step]
  rfl

theorem decoded {i : EVM.Input} {key : Nat} (op : route cfg i = some (.create key)) :
    decode cfg i.data i.value = some (.create key) ∧ key ≠ 0 := by
  unfold route nonzero at op
  split at op <;> grind

def register (b : Registry) (asset addr : Address) : Registry :=
  fun k => if k = asset.val then addr.val else b k

/-- Require full equality of the new registry, including every unmentioned key. -/
theorem published {call : Observation} {post : State}
    (op : route cfg (Pure.input f) = some (.create asset.val))
    (free : book j f asset.val = 0) (valid : addr.val ≠ 0)
    (ok : Initializes cfg f.owner addr asset call)
    (store : book post f = register (book j f) asset addr) :
    transition cfg (book j f) f.data f.value (effects addr call) =
      some (book post f, reply addr.val) := by
  obtain ⟨req,nz⟩ := decoded op
  change decode cfg f.data f.value = _ at req
  have fits : DSL.Ty.address.fits addr.val = true := decide_eq_true addr.isLt
  rw [transition, req, wire ok, store]
  simp [commit, plan, free, valid, nz, fits, guard]
  rfl

end FormalEVM.IR.Auto.FactoryAgreement
