import FormalEVM.Registry.SetupPath

namespace FormalEVM.Registry.Setup
open World World.Execution
set_option maxRecDepth 64000
set_option maxHeartbeats 900000

variable {j : State} {f : Frame} {asset : Address}

/-- Exact all-gas lifting, including rollback of any SSTORE prefix. -/
theorem lift {cost : Nat} {rev : Bool} {post : EVM.Storage.State} {cpu : EVM.Frame}
    (img : j.ledger.code f.codeAt = Market.code) (ordinary : Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0) (req : Pure.input f = input asset)
    (path : EVM.Storage.Plain Market.code (input asset) (context j f) Market.origin
      (project j f.owner) cost cpu post)
    (stop : EVM.Storage.step Market.code (input asset) (context j f) cpu post =
      .halt 0 rev []) :
    run j f = some (if f.gas < 115+cost then ⟨j,.exception,0,[]⟩ else
      ⟨if rev then j else patch j f.owner post,
       if rev then .reverted [] else .returned [],f.gas-(115+cost),[]⟩) := by
  have gate : Gate.Installed (j.ledger.code f.codeAt) Market.reject := img ▸ Market.installed
  rw [gate.run_open ordinary free]
  by_cases low : f.gas < 115
  · rw [ite_eq_left low,ite_eq_left (show f.gas < 115+cost by omega)]
  rw [ite_eq_right low]
  have paid := path.terminal (entry:=project j f.owner) stop (Nat.lt_succ_self (f.gas-115))
  rw [Nat.add_zero,Nat.max_self,←img,←req] at paid
  split at paid
  next short =>
    rw [ite_eq_left (show f.gas < 115+cost by omega)]
    exact (eval_storage_at (j:=j) (f:=f) paid (by simp)).trans (by simp [observe,Pure.observed])
  next enough =>
    rw [ite_eq_right (show ¬ f.gas < 115+cost by omega)]
    refine (eval_storage_at (j:=j) (f:=f) paid (by simp)).trans ?_
    cases rev <;> simp [observe,Pure.observed,Nat.sub_sub]

def configured (j : State) (f : Frame) (asset : Address) :=
  patch j f.owner (Exchange.configured (project j f.owner) (context j f) asset.val)

theorem liftAt {cost : Nat} {rev : Bool} {post : EVM.Storage.State} {cpu : EVM.Frame}
    (img : j.ledger.code f.codeAt = Market.code) (ordinary : Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0) (req : Pure.input f = input asset)
    (minimum : 115 ≤ cost)
    (path : EVM.Storage.Plain Market.code (input asset) (context j f) Market.origin
      (project j f.owner) (cost-115) cpu post)
    (stop : EVM.Storage.step Market.code (input asset) (context j f) cpu post =
      .halt 0 rev []) :
    run j f = some (if f.gas < cost then ⟨j,.exception,0,[]⟩ else
      ⟨if rev then j else patch j f.owner post,
       if rev then .reverted [] else .returned [],f.gas-cost,[]⟩) := by
  have lifted := lift img ordinary free req path stop
  rw [Nat.add_sub_of_le minimum] at lifted
  exact lifted

theorem freshCallAt (img : j.ledger.code f.codeAt = Market.code)
    (ordinary : Calls.precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (req : Pure.input f = input asset) (nonzero : asset.val ≠ 0) (who : f.sender.val ≠ 0)
    (fresh : j.ledger.state.current f.owner = fun _ => 0)
    (original : j.ledger.state.original f.owner = fun _ => 0) (rw : f.readOnly = false) :
    run j f = some (if f.gas < setupCost (j.warmSlot f.owner) then ⟨j,.exception,0,[]⟩ else
      ⟨configured j f asset,.returned [],f.gas-setupCost (j.warmSlot f.owner),[]⟩) :=
  liftAt (cost:=setupCost (j.warmSlot f.owner)) (rev:=false) img ordinary free req
    (by unfold setupCost; omega) (writes nonzero who fresh original rw) (by rfl')

theorem freshCall (img : j.ledger.code f.codeAt = Market.code)
    (ordinary : Calls.precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (req : Pure.input f = input asset) (nonzero : asset.val ≠ 0) (who : f.sender.val ≠ 0)
    (fresh : j.ledger.state.current f.owner = fun _ => 0)
    (cold : j.warmSlot f.owner = fun _ => false)
    (original : j.ledger.state.original f.owner = fun _ => 0) (rw : f.readOnly = false) :
    run j f = some (if f.gas < 44496 then ⟨j,.exception,0,[]⟩ else
      ⟨configured j f asset,.returned [],f.gas-44496,[]⟩) := by
  have path := freshCallAt img ordinary free req nonzero who fresh original rw
  rw [cold] at path
  exact path

theorem repeatCallAt (img : j.ledger.code f.codeAt = Market.code)
    (ordinary : Calls.precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (req : Pure.input f = input asset)
    (present : j.ledger.state.current f.owner 0 ≠ 0) :
    run j f = some (if f.gas < repeatCost (j.warmSlot f.owner) then ⟨j,.exception,0,[]⟩ else
      ⟨j,.reverted [],f.gas-repeatCost (j.warmSlot f.owner),[]⟩) :=
  liftAt (cost:=repeatCost (j.warmSlot f.owner)) (rev:=true) img ordinary free req
    (by unfold repeatCost; omega) (repeatPath present) (by rfl')

theorem repeatCall (img : j.ledger.code f.codeAt = Market.code)
    (ordinary : Calls.precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (req : Pure.input f = input asset)
    (present : j.ledger.state.current f.owner 0 ≠ 0) (cold : j.warmSlot f.owner 0 = false) :
    run j f = some (if f.gas < 2366 then ⟨j,.exception,0,[]⟩ else
      ⟨j,.reverted [],f.gas-2366,[]⟩) := by
  have path := repeatCallAt img ordinary free req present
  rw [repeatCost,cold] at path
  exact path

end FormalEVM.Registry.Setup
