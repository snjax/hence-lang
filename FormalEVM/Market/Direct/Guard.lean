import FormalEVM.Market.Direct.Entry
import FormalEVM.Market.Direct.Economic
import FormalEVM.Market.Direct.Lock

namespace FormalEVM.Market.Direct
open EVM World.Execution DSL.Exchange DSL.Exchange.Full.Trade
set_option maxRecDepth 48000
set_option maxHeartbeats 1400000
attribute [local irreducible] arg Reaches

namespace Named

def recipientOK (d : Snapshot) (side : Direction) (to : Bool) :=
  if to then
    let r := arg d (argAt side)
    decide (r < 2^160 ∧ r ≠ d.owner ∧ r ≠ 0)
  else true

def arriveAbort (d : Snapshot) (side : Direction) (e : Exact) (to : Bool) :=
  if gate d side e to then
    gateFee side + if to then (if decide (arg d (argAt side) < 2^160) then 58 else 28) else 13
  else gateFee side

def frontAbort (d : Snapshot) (side : Direction) (e : Exact) (to : Bool) (checks : Nat) :=
  if gate d side e to && recipientOK d side to then
    gateFee side + (if to then 69 else 13) + checks
  else arriveAbort d side e to

theorem arrive (d : Snapshot) (sig : Nat) (side : Direction) (e : Exact) (to : Bool) :
    Reaches d ⟨(arm side e to).pc,[sig],[]⟩ ⟨target side e,[delivered d side to],[]⟩
      (gate d side e to && recipientOK d side to) (gateFee side + if to then 69 else 13)
      (arriveAbort d side e to) := by
  cases to
  · have move := (enter d sig side e false).thenDo rfl (.arrived (swap d side e))
    simp only [recipientOK,delivered,arriveAbort,Bool.false_eq_true,↓reduceIte]
    exact move
  · have path := (canonical d side e).thenDo rfl (destination d side e (arg d (argAt side)))
    have final := path.extend (pass d side e (arg d (argAt side)))
    have move := (enter d sig side e true).thenDo rfl final
    simp only [recipientOK,delivered,arriveAbort,ite_true,Bool.decide_and]
    exact move

theorem choice (d : Snapshot) (side : Direction) :
    recipientOK d side true = true ↔
    arg d (argAt side) < 2^160 ∧ arg d (argAt side) ≠ d.owner ∧ arg d (argAt side) ≠ 0 := by
  simp only [recipientOK,ite_true,decide_eq_true_eq]

theorem implicit_choice (d : Snapshot) (side : Direction) : recipientOK d side false = true := rfl

end Named

def checkFee : Arm → Nat
  | .ether .input to => 24 + (if to then 69 else 13) + 59
  | .ether .output to => 24 + (if to then 69 else 13) + 45
  | .token .input to => 29 + (if to then 69 else 13) + 49
  | .token .output to => 29 + (if to then 69 else 13) + 37
  | .receive => 47

def abortFee (d : Snapshot) : Arm → Nat
  | .receive => 47
  | .ether .input to => Named.frontAbort d .ethToToken .input to
      (if decide (d.time ≤ arg d 36) then 59 else 25)
  | .ether .output to => Named.frontAbort d .ethToToken .output to 45
  | .token .input to => Named.frontAbort d .tokenToEth .input to 49
  | .token .output to => Named.frontAbort d .tokenToEth .output to 37

theorem Reaches.replace {d : Snapshot} {a b : Frame} {ok ok' : Bool} {g fee : Nat}
    (h : Reaches d a b ok g fee) (eq : ok = ok') : Reaches d a b ok' g fee := eq ▸ h

theorem recipient_some (d : Snapshot) (n : Nat) :
    recipient (env d) (some n) = true ↔ n ≠ d.owner ∧ n ≠ 0 := by
  simp only [recipient,decide_eq_true_eq]
  rfl

theorem recipient_none (d : Snapshot) : recipient (env d) none = true := rfl

open Named in
private theorem checkedEther (d : Snapshot) (e : Exact) (to : Bool) :
    (gate d .ethToToken e to && recipientOK d .ethToToken to &&
      decide (d.time ≤ arg d 36 ∧ 0 < arg d 4 ∧ 0 < d.input.value)) =
    (Arm.ether e to).accepted d := by
  cases to
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,ite_true,ite_false,Bool.false_eq_true,
      true_or,and_true,true_and,eq_self,Arm.accepted,Arm.clean,
      Arm.order,Order.active,recipient_some,recipient_none,gate,arm,choice,implicit_choice,argAt]
    simp only [env,and_assoc,and_comm]

open Named in
private theorem checkedToken (d : Snapshot) (e : Exact) (to : Bool) :
    (gate d .tokenToEth e to && recipientOK d .tokenToEth to &&
      decide (d.time ≤ arg d 68 ∧ 0 < arg d 4 ∧ (e = .output ∨ 0 < arg d 36))) =
    (Arm.token e to).accepted d := by
  cases to
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,ite_true,ite_false,Bool.false_eq_true,
      false_or,true_and,eq_self,reduceCtorEq,Arm.accepted,Arm.clean,
      Arm.order,Order.active,recipient_some,recipient_none,gate,arm,choice,implicit_choice,argAt]
    simp only [env,and_assoc,and_left_comm,and_comm]

open Named

private theorem choiceD (to : Bool) (x defaultVal : Nat) :
    (if to then some x else none).getD defaultVal = if to then x else defaultVal := by
  cases to <;> rfl
private theorem stackEI (d : Snapshot) (to : Bool) :
    (Arm.ether .input to).stack d = [arg d 4,delivered d .ethToToken to] :=
  congrArg (fun r => [arg d 4,r]) (choiceD to (arg d 68) d.caller)

private theorem stackEO (d : Snapshot) (to : Bool) :
    (Arm.ether .output to).stack d = [delivered d .ethToToken to] :=
  congrArg (fun r => [r]) (choiceD to (arg d 68) d.caller)

private theorem stackT (d : Snapshot) (e : Exact) (to : Bool) :
    (Arm.token e to).stack d = [delivered d .tokenToEth to] := by
  cases e <;> exact congrArg (fun r => [r]) (choiceD to (arg d 100) d.caller)

theorem inspected (k : Arm) (d : Snapshot) (sig : Nat) :
    Reaches d ⟨k.pc,[sig],[]⟩ ⟨k.acquire,k.stack d,[]⟩ (k.accepted d) (checkFee k) (abortFee d k) := by
  cases k <;> (try cases ‹Exact›)
  case receive =>
    simpa only [Arm.accepted,Arm.width,Arm.clean,Arm.order,Order.active,env,
      Nat.zero_le,decide_true,Bool.true_and] using! receive d sig
  case ether.input to =>
    have h := (arrive d sig .ethToToken .input to).thenDo rfl
      (ethInput d (delivered d .ethToToken to))
    have eq := checkedEther d .input to
    have pass := h.replace eq
    rw [stackEI]
    exact pass
  case ether.output to =>
    have h := (arrive d sig .ethToToken .output to).thenDo rfl
      (ethOutput d (delivered d .ethToToken to))
    have eq := checkedEther d .output to
    have pass := h.replace eq
    rw [stackEO]
    exact pass
  case token.input to =>
    have h := (arrive d sig .tokenToEth .input to).thenDo rfl
      (tokenInput d (delivered d .tokenToEth to))
    have eq := checkedToken d .input to
    simp only [reduceCtorEq,false_or] at eq
    have pass := h.replace eq
    rw [stackT]
    exact pass
  case token.output to =>
    have h := (arrive d sig .tokenToEth .output to).thenDo rfl
      (tokenOutput d (delivered d .tokenToEth to))
    have eq := checkedToken d .output to
    simp only [eq_self,true_or,and_true] at eq
    have pass := h.replace eq
    rw [stackT]
    exact pass

theorem declined {p : Process} {sig : Nat} {d : Snapshot} {k : Arm}
    (img : image p = code) (snap : snapshot p = d) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (bad : k.accepted d = false) (j : State) :
    ∃ g, g ≤ checkFee k + 5 ∧ eval j p = Gate.rejected j p g :=
  (inspected k d sig).rejected bad img snap cpu j

theorem malformed {p : Process} {sig : Nat} {d : Snapshot} {k : Arm}
    (img : image p = code) (snap : snapshot p = d) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (bad : ¬ (k.width ≤ d.input.data.length ∧ k.clean d = true)) (j : State) :
    ∃ g, g ≤ checkFee k + 5 ∧ eval j p = Gate.rejected j p g := by
  apply declined img snap cpu _ j
  have off : (decide (k.width ≤ d.input.data.length) && k.clean d) = false :=
    Bool.eq_false_iff.mpr (by simpa using bad)
  rw [Arm.accepted,off,Bool.false_and]

end FormalEVM.Market.Direct
