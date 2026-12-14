import FormalEVM.World.CallProof
import FormalEVM.Certificates.Add

namespace FormalEVM.World.Examples.ExternalAdd

set_option maxRecDepth 8000
set_option maxHeartbeats 350000

open Calls
open FormalEVM.Certificates.Add

def core : Bytes := [0x81,0x01,0x80,0x91,0x11]

theorem shared : (rt.drop 6).take 5 = core := by rfl

def sum (x y : Nat) := (x + y) % EVM.modulus
def overflow (x y : Nat) := EVM.flag (x > sum x y)

/-- Checked addition inlined into any continuing block. It leaves the
    overflow flag on top, followed by the sum and untouched caller stack. -/
theorem inline_block (i : EVM.Input) (x y fuel paid : Nat)
    (tail mem : Bytes) (stack : List Nat) (room : stack.length ≤ 1021) :
    EVM.replay (core ++ tail) i (fuel + 5) paid ⟨0, y :: x :: stack, mem⟩ =
    EVM.replay (core ++ tail) i fuel (paid + 15)
      ⟨5, overflow x y :: sum x y :: stack, mem⟩ := by
  rw [Proof.advance (fr := ⟨1,x :: y :: x :: stack,mem⟩) (g := 3) (by rfl) (by simp; omega)]
  rw [Proof.advance (fr := ⟨2,sum x y :: x :: stack,mem⟩) (g := 3) (by rfl) (by simp; omega)]
  rw [Proof.advance (fr := ⟨3,sum x y :: sum x y :: x :: stack,mem⟩) (g := 3) (by rfl) (by simp; omega)]
  rw [Proof.advance (fr := ⟨4,x :: sum x y :: sum x y :: stack,mem⟩) (g := 3) (by rfl) (by simp; omega)]
  rw [Proof.advance (fr := ⟨5,overflow x y :: sum x y :: stack,mem⟩) (g := 3) (by rfl) (by simp; omega)]

def checked (i : EVM.Input) : Option Nat :=
  if overflow (Proof.x i) (Proof.y i) = 0 then some (sum (Proof.x i) (Proof.y i)) else none

theorem inline_spec (i : EVM.Input) : Proof.output method i = checked i :=
  Proof.addition (Proof.xWord i) (Proof.yWord i)

/-- Wire validation, including selector, precedes interpreting the block. -/
def estimate (i : EVM.Input) : EVM.Bill :=
  if i.value = 0 ∧ 68 ≤ i.data.length ∧
      EVM.read 4 i.data = EVM.methodID method.toSignature.canonical then
    match checked i with
    | some z => ⟨89, false, EVM.write 32 z⟩
    | none => ⟨81, true, []⟩
  else ⟨81, true, []⟩

theorem quote_matches (i : EVM.Input) : Proof.quote 0x771602f7 method 89 81 i = estimate i := by
  unfold estimate Proof.quote
  rw [inline_spec, certified.selectorID]
  cases checked i <;> rfl

/-- Any entered runtime frame, any caller, calldata, value, mode and gas.
    The only premises are actual entry and ordinary installation. -/
theorem linked {S O} {p : Running S O} {t : Ticket S O}
    (start : beginCall p = .entered t) (ordinary : precompile t.child.codeAt = false)
    (installed : t.entry.ledger.code t.child.codeAt = rt) :
    execute pureBody p = some (.next (finishCall t
      (Pure.expected (estimate (Pure.input t.child)) t.entry t.child.gas))) := by
  rw [← quote_matches]
  exact run_certified start ordinary installed certified.call

inductive Mode where
  | call | staticCall | delegateCall
  deriving Repr, DecidableEq

def Mode.op : Mode → UInt8
  | .call => 0xf1
  | .staticCall => 0xfa
  | .delegateCall => 0xf4

def Mode.kind : Mode → Kind
  | .call => .call 0
  | .staticCall => .staticCall
  | .delegateCall => .delegateCall

/-- Zero-value, depth-zero call site at pc 0. Input occupies memory from
    byte zero; output may overwrite its first 32 bytes after child return. -/
structure Site where
  input : Bytes
  gas : Nat
  request : Nat
  warm : Bool
  deriving Repr, DecidableEq

def host : Address := 256
def library : Address := 512
def sender : Address := 768

def stack (mode : Mode) (s : Site) : List Nat :=
  [s.request, library.val] ++ (if mode = .call then [0] else []) ++
    [0, s.input.length, 0, 32]

def parent (mode : Mode) (s : Site) : Running Unit Unit :=
  { env := ⟨host,host,sender,0,[],s.gas,false⟩
    cpu := ⟨0,stack mode s,s.input⟩
    journal := { ledger := { state := (), code := fun a =>
        if a = host then [mode.op] else if a = library then rt else [] },
                 warm := fun a => a == host || (a == library && s.warm) } }

def message (mode : Mode) (s : Site) : Message :=
  ⟨mode.kind, library, s.request, 0, s.input.length, 0, 32, []⟩

def size (s : Site) := 32 * EVM.words (max s.input.length 32)

def fee (s : Site) :=
  EVM.memCost (size s) - EVM.memCost s.input.length + (if s.warm then 100 else 2600)

def grant (s : Site) := forwarded (s.gas - fee s) s.request

def child (mode : Mode) (s : Site) : Frame :=
  match mode with
  | .call => ⟨library,library,host,0,s.input,grant s,false⟩
  | .staticCall => ⟨library,library,host,0,s.input,grant s,true⟩
  | .delegateCall => ⟨host,library,sender,0,s.input,grant s,false⟩

def ticket (mode : Mode) (s : Site) : Ticket Unit Unit :=
  let p := parent mode s
  let paused := {p with
    cpu := ⟨1,[],EVM.slice s.input 0 (size s)⟩
    env := {p.env with gas := s.gas - fee s - grant s}
    journal := p.journal.touch library}
  ⟨paused, message mode s, child mode s⟩

theorem parent_opcode (mode : Mode) (s : Site) :
    beginCall (parent mode s) = invoke (parent mode s) (message mode s) := by
  cases mode <;> rfl

theorem expansion (mode : Mode) (s : Site) :
    (message mode s).memorySize (parent mode s).cpu.memory = size s := by
  have zero (n : Nat) : endOf 0 n = n := by unfold endOf; split <;> omega
  simp only [Message.memorySize, parent, message, size, zero]
  congr 2
  omega

theorem charges (mode : Mode) (s : Site) :
    overhead (parent mode s) (message mode s) = fee s := by
  unfold overhead
  rw [expansion]
  cases mode <;> rfl

theorem copy (s : Site) : EVM.slice (EVM.slice s.input 0 (size s)) 0 s.input.length = s.input := by
  have large : s.input.length ≤ size s := by unfold size EVM.words; omega
  simp [EVM.slice, List.take_of_length_le large]

theorem bind (mode : Mode) (s : Site) :
    beginCall (parent mode s) =
      if s.gas < fee s then .exception else .entered (ticket mode s) := by
  rw [parent_opcode, invoke, charges, expansion]
  change (if s.gas < fee s then _ else _) = _
  by_cases low : s.gas < fee s
  · rw [ite_eq_left low, ite_eq_left low]
  · rw [ite_eq_right low, ite_eq_right low]
    dsimp only
    rw [show (parent mode s).cpu.memory = s.input from rfl,
      show (message mode s).inOffset = 0 from rfl,
      show (message mode s).inSize = s.input.length from rfl, copy]
    cases mode <;> rfl

def expected (mode : Mode) (s : Site) : Result Unit Unit :=
  if s.gas < fee s then .exception else
  let t := ticket mode s
  .next (finishCall t (Pure.expected (estimate ⟨s.input,0⟩) t.entry (grant s)))

/-- Exact execution with arbitrary calldata, parent gas, child gas request
    and account warmth, including malformed calldata and exceptional halt. -/
theorem all_modes (mode : Mode) (s : Site) :
    execute pureBody (parent mode s) = some (expected mode s) := by
  by_cases low : s.gas < fee s
  · simp [execute, bind, low, expected]
  · have start : beginCall (parent mode s) = .entered (ticket mode s) := by
      rw [bind, ite_eq_right low]
    have ordinary : precompile (ticket mode s).child.codeAt = false := by cases mode <;> rfl
    have installed : (ticket mode s).entry.ledger.code (ticket mode s).child.codeAt = rt :=
      by cases mode <;> rfl
    rw [linked start ordinary installed, expected, ite_eq_right low]
    cases mode <;> rfl

structure Receipt where
  gas : Nat
  status : Nat
  data : Bytes
  deriving Repr, DecidableEq

def observe : Result Unit Unit → Option Receipt
  | .exception => none
  | .next q => some ⟨q.env.gas, q.cpu.stack.headD 0, q.returnData⟩

def prediction (s : Site) : Option Receipt :=
  let b := estimate ⟨s.input,0⟩
  if s.gas < fee s then none
  else if grant s < b.cost then some ⟨s.gas - fee s - grant s, 0, []⟩
  else some ⟨s.gas - fee s - b.cost, if b.reverted then 0 else 1, b.data⟩

/-- No call-mode premise. Only the extra parent fee separates the
    successful entered child from its instruction-level cost. -/
theorem receipt (mode : Mode) (s : Site) :
    Option.map observe (execute pureBody (parent mode s)) = some (prediction s) := by
  rw [all_modes]
  unfold expected prediction
  generalize estimate ⟨s.input,0⟩ = b
  dsimp only
  split
  · rfl
  · unfold Pure.expected
    split
    · rfl
    · have bound : grant s ≤ s.gas - fee s := by unfold grant forwarded; omega
      rw [show s.gas - fee s - b.cost = s.gas - fee s - grant s + (grant s - b.cost) by omega]
      cases b with
      | mk cost reverted data => cases reverted <;> rfl

theorem admitted (i : EVM.Input) (ctx : DSL.Context)
    (args : ctx.args = [Proof.x i,Proof.y i]) (senderOK : DSL.Ty.address.fits ctx.sender = true)
    (out : DSL.Outcome) (next : DSL.State) :
    FormalEVM.Examples.Add.admits "add" ctx [] out next ↔
      out = DSL.Outcome.ofValue (checked i) ∧ next = ctx.read := by
  rw [certified.spec i ctx args senderOK, inline_spec]

end FormalEVM.World.Examples.ExternalAdd
