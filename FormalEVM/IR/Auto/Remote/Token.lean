import FormalEVM.IR.Auto.Remote.Call
import FormalEVM.World.AbiAck

/-! Link arbitrary static ABI products to a zero-value mutable CALL. The
    convention for empty replies is an explicit part of the checked site.
    A valid acknowledgment is not proof of the child's business effect. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Token
open EVM World World.Execution DSL.Fixed AbiCall
set_option maxHeartbeats 450000
set_option maxRecDepth 9000

def decode (e : Exit) : Reply :=
  let out := Calls.data e
  if e.success then
    if out.length = 0 then .returned []
    else if out.length = 32 then
      let n := EVM.read 32 out
      if n < 2 then .returned [n] else .malformed
    else .malformed
  else .reverted

def accepts (compat : Bool) : Reply → Bool
  | .returned [1] => true
  | .returned [] => compat
  | _ => false

theorem allowed (mode : Ack) (ex : Exit) :
    mode.allowed ex = accepts mode.compat (decode ex) := by
  unfold Ack.allowed trueWord decode
  dsimp only
  generalize (Calls.data ex).length = len
  generalize EVM.read 32 (Calls.data ex) = v
  cases ex.success
  · rfl
  by_cases empty : len = 0
  · simp [empty,accepts]
  by_cases full : len = 32
  · by_cases fits : v < 2
    · have two : v = 0 ∨ v = 1 := by omega
      rcases two with z|z <;> simp [full,z,accepts]
    · have bad : v ≠ 1 := by omega
      simp [full,fits,bad,accepts]
  · simp [empty,full,accepts]

/-- Same policies as the DSL's success/failure callback, polymorphic in its
    remaining computation. -/
def resume {α : Type} (compat : Bool) (k : DSL.Fixed.Flow α) : Reply → DSL.Fixed.Flow α
  | .returned [1] => k
  | .returned [] => if compat then k else .fail
  | _ => .fail

theorem resume_eq {α : Type} (mode : Ack) (ex : Exit) (k : DSL.Fixed.Flow α) :
    resume mode.compat k (decode ex) = if mode.allowed ex then k else .fail := by
  rw [allowed]
  cases decode ex with
  | returned words =>
    match words with
    | [] => rfl
    | [1] => rfl
    | 0 :: _ => rfl
    | 1 :: _ :: _ => rfl
    | (_+2) :: _ => rfl
  | _ => rfl

def check (mode : Ack) (c : EVM.Bytes) (labels : List Nat) (pc d ret : Nat) :=
  Region.sees c pc [.op 90,.op 241] && mode.check c labels (pc+2) d ret

/-- The slot at offset zero is the low-aligned selector. After a previous
    longer request any number of complete scratch words may remain. -/
def words (req : Request) (scratch : List Nat) := encoded req ++ scratch

def stack (req : Request) (mode : Ack) (ret : Nat) (xs : List Nat) :=
  req.target::0::28::(4+32*req.args.length)::0::32::mode.rest req.target ret xs

def valid (req : Request) :=
  !req.method.view && req.method.valid && req.method.accepts req.args &&
    decide (req.method.outputs = [.scalar .bool]) && decide (req.target < 2^160)

structure Site (p : Process) (req : Request) (mode : Ack) (pc d ret : Nat)
    (xs scratch : List Nat) : Prop where
  code : check mode (image p) (EVM.jumpdests (image p)) pc d ret = true
  typed : valid req = true
  cpu : p.cpu = ⟨pc,stack req mode ret xs,payload (words req scratch)⟩
  room : (mode.rest req.target ret xs).length ≤ 1017

variable {p : Process} {req : Request} {mode : Ack} {pc d ret : Nat} {xs scratch : List Nat}

theorem Site.bound (site : Site p req mode pc d ret xs scratch) : req.target < 2^160 := by
  have ok := site.typed
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

theorem window (req : Request) (scratch : List Nat) :
    ((payload (words req scratch)).drop 28).take (calldata req).length = calldata req := by
  change ((payload (methodID req.method.canonical :: (req.args ++ scratch))).drop 28).take _ = _
  rw [packed]
  have all : payload (req.args ++ scratch) = payload req.args ++ payload scratch := by simp [payload]
  rw [all,←List.append_assoc]
  exact List.take_left

theorem Site.message (site : Site p req mode pc d ret xs scratch) :
    AbiCall.Site p ⟨req.target,site.bound⟩ (calldata req) (mode.rest req.target ret xs) 28 := by
  have code := (Bool.and_eq_true _ _).mp site.code |>.1
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at code
  have len : (calldata req).length = 4+32*req.args.length := by
    rw [calldata,List.length_append,write_length,payload_size]
  constructor
  · rw [opcode,site.cpu];exact code.1
  · rw [site.cpu]
    have op := code.2
    cases eq : (image p)[pc+1]? with
    | none => rw [eq] at op; contradiction
    | some b => rw [eq] at op; exact congrArg some (UInt8.toNat_inj.mp op)
  · rw [site.cpu,len];rfl
  · rw [site.cpu];exact window req scratch
  · rw [site.cpu];simp [words,encoded];omega
  · exact site.room

theorem Site.execute (site : Site p req mode pc d ret xs scratch) (j : State) :
    let target : Address := ⟨req.target,site.bound⟩
    let rest := mode.rest req.target ret xs
    eval j p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then
        mode.settle j (declined p target rest) ret xs .refused
      else (run (entry p target) (child p target (calldata req))).bind
        (fun a => mode.settle j (finish p target (calldata req) rest a) ret xs a.exit) := by
  apply site.message.ack (d:=d)
  rw [site.cpu]
  exact ((Bool.and_eq_true _ _).mp site.code).2

end FormalEVM.IR.Auto.FrameProof.Remote.Token
