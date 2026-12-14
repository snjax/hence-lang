import FormalEVM.Registry.SetupRun

/-! Registry → Market setup. A cold entry consumes 179 gas before GAS,
2602 for GAS/CALL, the child cost and 16 on the successful return path.
The forwarded grant is capped separately by EIP-150. -/
namespace FormalEVM.Registry.Setup
open World World.Execution
attribute [local irreducible] run invoke Market.code
set_option maxRecDepth 32000
set_option maxHeartbeats 800000

def frame (reg sender asset : Address) (gas : Nat) : Frame :=
  ⟨reg,reg,sender,0,payload asset,gas,false⟩

def budget (gas : Nat) := gas-2781 - (gas-2781)/64

def child (reg pool asset : Address) (gas : Nat) : Frame :=
  ⟨pool,pool,reg,0,payload asset,budget gas,false⟩

def entry (j : State) (pool : Address) : State :=
  {j.touch pool with depth := j.depth+1}

def post (j : State) (reg pool asset : Address) : State :=
  let nested := configured (entry j pool) (child reg pool asset 0) asset
  {nested with depth := j.depth}

def seen (reg pool asset : Address) (gas : Nat) (ok : Bool) : Observation :=
  ⟨.call 0,child reg pool asset gas,if ok then .returned [] else .reverted [],
    budget gas - (if ok then 44496 else 2366)⟩

structure Site (c : Config) (j : State) (reg pool asset : Address) : Prop where
  valid : c.Valid
  registry : j.ledger.code reg = c.runtime
  market : j.ledger.code pool = Market.code
  normal : Calls.precompile reg = false
  native : Calls.precompile pool = false
  regOk : reg.val ≠ 0
  poolOk : pool.val ≠ 0
  tokenOk : asset.val ≠ 0
  lookup : c.lookup asset.val = pool
  depth : j.depth + 1 ≤ 1024
  cold : j.warm pool = false
  slots : j.warmSlot pool = fun _ => false
  free : j.ledger.state.transient pool 0 = 0

variable {c : Config} {j : State} {reg pool asset : Address} {gas : Nat}

theorem Site.enter (h : Site c j reg pool asset) (sender : Address) (enough : 2781 ≤ gas) :
    run j (frame reg sender asset gas) =
    (run (entry j pool) (child reg pool asset gas)).bind fun a =>
      settle j (PeerCall.finish (atGas j (frame reg sender asset gas) pool) pool 0 (payload asset)
        [pool.val] a) a.exit.success := by
  have good : allowed (input asset) :=
    ⟨rfl,by change 36 ≤ (payload asset).length; simp [payload],by rw [Registry.arg,arg];exact asset.isLt⟩
  have eq := correct (j:=j) (f:=frame reg sender asset gas) h.valid h.registry h.normal
  rw [execute] at eq
  have a : Registry.arg (input asset) = asset.val := arg _
  have tag0 : EVM.read 4 (input asset).data = 0x66d38203 := tag _
  rw [show Pure.input (frame reg sender asset gas) = input asset from rfl,
    ite_eq_left good,a,h.lookup,tag0,ite_eq_right (by decide : ¬(0x66d38203:Nat) = 0x06f2bf62),
    ite_eq_left ⟨rfl,h.poolOk⟩,ite_eq_right (show ¬ (frame reg sender asset gas).gas < 179 by
      change ¬gas < 179;omega),
    show (frame reg sender asset gas).data.take 36 = payload asset by
      apply List.take_of_length_le; simp [frame,payload]] at eq
  let p := atGas j (frame reg sender asset gas) pool
  have fee : PeerCall.fee p pool 0 = 2602 := by
    change 2 + ((if j.warm pool then 100 else 2600)+0) = _
    rw [h.cold]; rfl
  have legal : ¬ PeerCall.invalid p pool 0 := by
    rw [PeerCall.invalid,fee]
    have g : p.env.gas = gas-179 := rfl
    omega
  have go : ¬ PeerCall.denied p 0 :=
    fun bad => bad.elim (Nat.not_lt_of_ge h.depth) (Nat.not_lt_zero _)
  have grant : PeerCall.grant p pool 0 = budget gas := by
    rw [PeerCall.grant,PeerCall.reserve,fee,Calls.forwarded,show p.env.gas = gas-179 by rfl]
    change min _ _ + 0 = _
    unfold budget
    omega
  have same : PeerCall.child p pool 0 (payload asset) = child reg pool asset gas := by
    rw [PeerCall.child,grant]
    rfl
  rw [eq,invoke,ite_eq_right legal,ite_eq_right go,same]
  rfl

theorem Site.success (h : Site c j reg pool asset) (sender : Address)
    (fresh : j.ledger.state.current pool = fun _ => 0)
    (original : j.ledger.state.original pool = fun _ => 0)
    (enough : 48000 ≤ gas) :
    run j (frame reg sender asset gas) =
      some ⟨post j reg pool asset,.returned [],gas-47293,[seen reg pool asset gas true]⟩ := by
  have high : ¬budget gas < 44496 := by unfold budget; omega
  have call := freshCall (j:=entry j pool) (f:=child reg pool asset gas) (asset:=asset)
    h.market h.native h.free rfl h.tokenOk h.regOk fresh h.slots original rfl
  have cg : configured (entry j pool) (child reg pool asset gas) asset =
      configured (entry j pool) (child reg pool asset 0) asset := by
    simp only [configured,child,context]
  rw [show (child reg pool asset gas).gas = budget gas from rfl,ite_eq_right high,cg] at call
  rw [h.enter sender (by omega),call,Option.bind_some]
  let p := atGas j (frame reg sender asset gas) pool
  let a : Outcome := ⟨configured (entry j pool) (child reg pool asset 0) asset,.returned [],
    budget gas-44496,[]⟩
  let q := PeerCall.finish p pool 0 (payload asset) [pool.val] a
  have fee : PeerCall.fee p pool 0 = 2602 := by
    change 2 + ((if j.warm pool then 100 else 2600)+0) = _
    rw [h.cold]; rfl
  have reserve : PeerCall.reserve p pool 0 = budget gas := by
    rw [PeerCall.reserve,fee,Calls.forwarded,show p.env.gas = gas-179 by rfl]
    unfold budget; omega
  have left : q.env.gas = gas-47277 := by
    change gas-179-PeerCall.fee p pool 0-PeerCall.reserve p pool 0+(budget gas-44496) = _
    rw [fee,reserve]
    unfold budget at high ⊢
    omega
  have trace : q.observations = [seen reg pool asset gas true] := by
    change ([⟨.call 0,PeerCall.child p pool 0 (payload asset),.returned [],budget gas-44496⟩] : List Observation) = _
    rw [PeerCall.child,PeerCall.grant,reserve]
    rfl
  have saved : q.journal = post j reg pool asset := by
    dsimp only [q]
    rw [PeerCall.committed (a:=a) rfl]
    rfl
  change settle j q true = _
  rw [settle,ite_eq_left rfl,saved,returned,left,trace,ite_eq_right (by omega),
    show gas-47277-16 = gas-47293 by omega]

theorem Site.already (h : Site c j reg pool asset) (sender : Address)
    (present : j.ledger.state.current pool 0 ≠ 0) (enough : 6000 ≤ gas) :
    run j (frame reg sender asset gas) =
      some ⟨j,.reverted [],gas-5168,[seen reg pool asset gas false]⟩ := by
  have high : ¬budget gas < 2366 := by unfold budget; omega
  have call := repeatCall (j:=entry j pool) (f:=child reg pool asset gas) (asset:=asset)
    h.market h.native h.free rfl present (congrFun h.slots 0)
  rw [show (child reg pool asset gas).gas = budget gas from rfl,ite_eq_right high] at call
  rw [h.enter sender (by omega),call,Option.bind_some]
  let p := atGas j (frame reg sender asset gas) pool
  let a : Outcome := ⟨entry j pool,.reverted [],budget gas-2366,[]⟩
  let q := PeerCall.finish p pool 0 (payload asset) [pool.val] a
  have fee : PeerCall.fee p pool 0 = 2602 := by
    change 2 + ((if j.warm pool then 100 else 2600)+0) = _
    rw [h.cold]; rfl
  have reserve : PeerCall.reserve p pool 0 = budget gas := by
    rw [PeerCall.reserve,fee,Calls.forwarded,show p.env.gas = gas-179 by rfl]
    unfold budget; omega
  have left : q.env.gas = gas-5147 := by
    change gas-179-PeerCall.fee p pool 0-PeerCall.reserve p pool 0+(budget gas-2366) = _
    rw [fee,reserve]
    unfold budget at high ⊢
    omega
  have trace : q.observations = [seen reg pool asset gas false] := by
    change ([⟨.call 0,PeerCall.child p pool 0 (payload asset),.reverted [],budget gas-2366⟩] : List Observation) = _
    rw [PeerCall.child,PeerCall.grant,reserve]
    rfl
  change settle j q false = _
  rw [settle,ite_eq_right (by decide : false ≠ true),Gate.rejected,left,trace,
    ite_eq_right (by omega),show gas-5147-21 = gas-5168 by omega]

end FormalEVM.Registry.Setup
