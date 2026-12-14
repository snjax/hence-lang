import FormalEVM.LP.Layout
import FormalEVM.LP.Decode
import FormalEVM.IR.Bounded

namespace FormalEVM.LP
open EVM IR
open Token (Method arg)
set_option maxHeartbeats 450000
set_option maxRecDepth 12000

/-- A sufficient gross frame budget, before any refund. -/
def reserve := 76000

def Uses (live : Scope) (e : Storage.Env) (i : Input) : Method → Prop
  | .allowance => live (arg i 4) (arg i 36)
  | .approve => live e.caller (arg i 4)
  | .transferFrom => live (arg i 4) e.caller
  | _ => True

def topic (name : String) := keccak (name ++ "(address,address,uint256)").toUTF8.toList

def logged (s : Storage.State) (e : Storage.Env) (name : String) (a b n : Nat) : Storage.State :=
  {s with logs := s.logs ++ [⟨e.self,[topic name,a,b],write 32 n⟩]}

def spent (s : Storage.State) (e : Storage.Env) (a n : Nat) :=
  let k := limit a e.caller
  (s.touch k).store e k (s.current k - n)

/-- Successful physical effects include exact warm keys, transaction-relative
    refunds and logs. This also constrains slots outside the LP projection. -/
def commit (s : Storage.State) (e : Storage.Env) (i : Input) : Method → Storage.State
  | .totalSupply => s.touch 1
  | .balanceOf => s.touch (units (arg i 4))
  | .allowance => s.touch (limit (arg i 4) (arg i 36))
  | .approve =>
    logged (s.store e (limit e.caller (arg i 4)) (arg i 36)) e "Approval" e.caller (arg i 4) (arg i 36)
  | .transfer =>
    logged (moved s e e.caller (arg i 4) (arg i 36)) e "Transfer" e.caller (arg i 4) (arg i 36)
  | .transferFrom =>
    logged (spent (moved s e (arg i 4) (arg i 36) (arg i 68)) e (arg i 4) (arg i 68))
      e "Transfer" (arg i 4) (arg i 36) (arg i 68)
  | _ => s

inductive Emitted (e : Storage.Env) (s : Storage.State) : List DSL.Effect → List Storage.Log → Prop
  | none : Emitted e s [] s.logs
  | event {name : String} {a b n : Nat}
      (declared : (⟨name,[.address,.address,.uint],[true,true,false]⟩ : DSL.Event) ∈
        DSL.LP.contract.events) :
      Emitted e s [.log name [a,b,n]] (s.logs ++ [⟨e.self,[topic name,a,b],write 32 n⟩])

inductive RealizationFrom (origin : Frame) (c : Bytes) (live : Scope) (e : Storage.Env) (i : Input) (m : Method)
    (st : Storage.State) (s : DSL.State) : DSL.Outcome × DSL.State → Prop
  | success {t : DSL.State} {x : Nat} {trace : List DSL.Effect}
      (fits : x < modulus) (valid : DSL.LP.Valid t) (rep : Represents live (commit st e i m) t)
      (logs : Emitted e st trace (commit st e i m).logs)
      (done : FinishedFrom origin c i e st reserve false (write 32 x) (commit st e i m)) :
      RealizationFrom origin c live e i m st s (⟨.success x,trace⟩,t)
  | failure (done : FinishedFrom origin c i e st reserve true [] st) :
      RealizationFrom origin c live e i m st s (DSL.LP.failed .empty s)
  | staticViolation (ro : e.static = true) (done : ∀ gas, Storage.drive c i e st (gas+1) gas origin st = (.exception,st)) :
      RealizationFrom origin c live e i m st s (DSL.LP.failed .staticViolation s)

abbrev Realization := RealizationFrom {}
abbrev Realizes := Realization code

theorem beginCall {m : Method} {i : Input} (ok : Decodes m i) (e : Storage.Env) (st : Storage.State) :
    Reached code i e st 119 ⟨resume m,stack m i,[]⟩ st :=
  Reached.start (decode ok e st) (by cases m <;> decide)

theorem subWord {v n : Nat} (fit : v < modulus) (h : n ≤ v) :
    (v + modulus - n) % modulus = v - n := by
  rw [Nat.add_comm,Nat.add_sub_assoc h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

end FormalEVM.LP
