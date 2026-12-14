import FormalEVM.Market.Liquidity.Write

/-! The slippage tests are performed on the two checked quotients. Only the
    branch that survives slippage can touch the LP owner's balance. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open EVM (modulus)
open DSL.LP (supply balance)
open FormalEVM.Token (arg)
open LP (units)
set_option maxRecDepth 30000
set_option maxHeartbeats 360000

variable {p : Process} {eth tokens minted shares : Nat}
  {m : Bytes} {live : LP.Scope} {s : DSL.State}

def addLimitOk (i : EVM.Input) (tokens minted : Nat) :=
  tokens ≤ arg i 36 ∧ arg i 4 ≤ minted

def removeLimitOk (i : EVM.Input) (eth tokens : Nat) :=
  arg i 36 ≤ eth ∧ arg i 68 ≤ tokens

def holder (p : Process) := p.env.sender.val

def reading (p : Process) := 41+11+loaded (localState p) (units (holder p))+25

def touched (p : Process) := (localState p).touch (units (holder p))

def payableFrame (p : Process) (s : DSL.State) (m : Bytes) (eth tokens : Nat) :=
  EVM.Frame.mk 1874 [balance s (holder p),units (holder p),eth,tokens,supply s] m

theorem checkedAdd (img : image p = code) (cpu : p.cpu = ⟨1643,[tokens,minted,shares],m⟩)
    (wm : minted < modulus) (ws : shares < modulus) :
    (addLimitOk (input p) tokens minted ∧ shares + minted < modulus →
      Advances p 72 ⟨1667,[shares+minted,tokens,minted,shares],m⟩) ∧
    (¬(addLimitOk (input p) tokens minted ∧ shares + minted < modulus) → ∀ j,
      eval j p = Gate.rejected j p
        ((if tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted then 72 else 41)+5)) := by
  have start := Paths.addLimit (input p) (environment p) (localState p) tokens minted shares m
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,gt_iff_lt,Nat.not_lt] at start
  by_cases h : tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted
  · have yes := h.symm
    unfold arg at yes
    rw [ite_eq_left yes] at start
    have check := Paths.addFits (input p) (environment p) (localState p) tokens minted shares m
    rw [Nat.add_comm minted] at check
    by_cases fit : shares + minted < modulus
    · rw [Nat.mod_eq_of_lt fit,ite_eq_right (show ¬shares > shares + minted by omega)] at check
      exact ⟨fun _ => plain img cpu (EVM.Storage.join start check),fun bad => (bad ⟨h,fit⟩).elim⟩
    · have reduced : (shares + minted) % modulus = shares + minted - modulus := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (show shares > (shares + minted)%modulus by omega)] at check
      have path : Advances p 72 _ := plain img cpu (EVM.Storage.join start check)
      refine ⟨fun h' => (fit h'.2).elim,fun _ j => ?_⟩
      rw [ite_eq_left h]; exact path.declined img (by simp) j
  · have no := mt And.symm h
    unfold arg at no
    rw [ite_eq_right no] at start
    have path : Advances p 41 _ := plain img cpu start
    refine ⟨fun h' => (h h'.1).elim,fun _ j => ?_⟩
    rw [ite_eq_right h]; exact path.declined img (by simp) j

theorem checkedRemove (img : image p = code)
    (cpu : p.cpu = ⟨1845,[eth,tokens,supply s],m⟩)
    (rep : Exchange.Represents live (localState p) s) :
    (removeLimitOk (input p) eth tokens ∧ arg (input p) 4 ≤ balance s (holder p) →
      Gate.Linear p (reading p)
        (applyStorage p (reading p) (payableFrame p s m eth tokens) (touched p))) ∧
    (¬(removeLimitOk (input p) eth tokens ∧ arg (input p) 4 ≤ balance s (holder p)) → ∀ j,
      eval j p = Gate.rejected j p
        ((if arg (input p) 36 ≤ eth ∧ arg (input p) 68 ≤ tokens then reading p else 41)+5)) := by
  have start := Paths.removeLimit (input p) (environment p) (localState p) eth tokens (supply s) m
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,gt_iff_lt,Nat.not_lt] at start
  by_cases h : arg (input p) 36 ≤ eth ∧ arg (input p) 68 ≤ tokens
  · have yes := h.symm
    unfold arg at yes
    rw [ite_eq_left yes] at start
    have addr : (environment p).caller < 2^160 := p.env.sender.isLt
    have mid := Paths.removeOwner (input p) (environment p) (localState p) eth tokens (supply s) m
    rw [LP.unitKey addr] at mid
    have pre := EVM.Storage.join (EVM.Storage.join start mid) (IR.Region.load (pc:=1865) rfl (by simp))
    let k := units (holder p)
    have funds : (localState p).current k = balance s (holder p) := rep.lp.funds _ addr
    have post := Paths.removeFunds (input p) (environment p) (touched p)
      ((localState p).current k) k eth tokens (supply s) m
    have path := EVM.Storage.join pre post
    change EVM.Storage.Plain _ _ _ _ _ (reading p)
      ⟨if (localState p).current k < arg (input p) 4 then 63 else 1874,
        [(localState p).current k,k,eth,tokens,supply s],m⟩ (touched p) at path
    rw [←img,←cpu,funds] at path
    by_cases enough : arg (input p) 4 ≤ balance s (holder p)
    · rw [ite_eq_right (Nat.not_lt_of_le enough)] at path
      exact ⟨fun _ => Gate.Linear.storage path,fun bad => (bad ⟨h,enough⟩).elim⟩
    · rw [ite_eq_left (Nat.lt_of_not_ge enough)] at path
      have trace := Gate.Linear.storage (p:=p) path
      have deny : Gate.Deny (image (applyStorage p (reading p)
          ⟨63,[balance s (holder p),k,eth,tokens,supply s],m⟩ (touched p))) 63 := by
        change Gate.Deny (image p) 63; rw [img]; exact Guards.deny
      refine ⟨fun h' => (enough h'.2).elim,fun _ j => ?_⟩
      rw [ite_eq_left h]
      exact deny.linear trace rfl (by simp) j
  · have no := mt And.symm h
    unfold arg at no
    rw [ite_eq_right no] at start
    have path : Advances p 41 _ := plain img cpu start
    refine ⟨fun h' => (h h'.1).elim,fun _ j => ?_⟩
    rw [ite_eq_right h]; exact path.declined img (by simp) j

end FormalEVM.Market.Liquidity
