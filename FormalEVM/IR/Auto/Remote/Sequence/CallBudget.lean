import FormalEVM.IR.Auto.Remote.Fault
import FormalEVM.IR.Auto.Remote.Sequence.Core

/-! Charge the concrete GAS/CALL pair and its ABI return guard. The depth
failure has no child, a missing child has no verdict, and a rejected result
pays the five-gas revert path as well as the acknowledgement guard. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed AbiCall
set_option maxHeartbeats 900000

variable {init : State} {p : Process} {target : Address} {req : Request}
  {mode : Ack} {ret gas : Nat} {xs : List Nat} {a o : Outcome}

def moveBill (init : State) (p : Process) (target : Address) (req : Request)
    (ret : Nat) (xs : List Nat) (mode : Ack) : Payment := fun gas =>
  let q := fund p gas
  let rest := mode.rest req.target ret xs
  if gas < fee q target then some ⟨init,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then mode.settle init (declined q target rest) ret xs .refused
  else (run (entry q target) (child q target (calldata req))).bind fun a =>
    mode.settle init (finish q target (calldata req) rest a) ret xs a.exit

theorem moveBill.eq {pc d : Nat} {scratch : List Nat} (init : State)
    (site : Token.Site p req mode pc d ret xs scratch) :
    payment init p = moveBill init p ⟨req.target,site.bound⟩ req ret xs mode := by
  funext gas
  have hp : Token.Site (fund p gas) req mode pc d ret xs scratch :=
    ⟨site.code,site.typed,site.cpu,site.room⟩
  exact hp.execute init

def replyGas (mode : Ack) (ex : Exit) :=
  if mode.allowed ex then mode.price ex else mode.price ex + 5

def moveGap (p : Process) (target : Address) (req : Request) (ret : Nat)
    (xs : List Nat) (mode : Ack) : Prop :=
  let rest := mode.rest req.target ret xs
  if p.env.gas < fee p target then True
  else if p.journal.depth+1 > 1024 then
    (declined p target rest).env.gas < replyGas mode .refused
  else ∃ a, run (entry p target) (child p target (calldata req)) = some a ∧
    (finish p target (calldata req) rest a).env.gas < replyGas mode a.exit

def moveBack (p : Process) (target : Address) (req : Request) (ret : Nat)
    (xs : List Nat) (mode : Ack) (a : Outcome) :=
  skip (finish p target (calldata req) (mode.rest req.target ret xs) a)
    (mode.price a.exit) ret xs

structure Accepted (p : Process) (target : Address) (req : Request)
    (ret : Nat) (xs : List Nat) (mode : Ack) (a : Outcome) : Prop where
  paid : fee p target ≤ p.env.gas
  depth : p.journal.depth+1 ≤ 1024
  ran : run (entry p target) (child p target (calldata req)) = some a
  allowed : mode.allowed a.exit = true
  budget : mode.price a.exit ≤
    (finish p target (calldata req) (mode.rest req.target ret xs) a).env.gas

private theorem settleShort {ex : Exit} (h : mode.settle init p ret xs ex = some o)
    (exception : o.exit = .exception) :
    p.env.gas < replyGas mode ex ∨ (mode.allowed ex = true ∧ mode.price ex ≤ p.env.gas ∧
      eval init (skip p (mode.price ex) ret xs) = some o) := by
  unfold Ack.settle at h
  unfold replyGas
  split at h
  next allowed =>
    rw [ite_eq_left allowed]
    split at h
    · exact .inl (by assumption)
    · exact .inr ⟨allowed,Nat.le_of_not_lt (by assumption),h⟩
  next bad => rw [ite_eq_right bad]; exact .inl (lowReject h exception)

theorem moveShort (h : moveBill init p target req ret xs mode gas = some o)
    (exception : o.exit = .exception) :
    let q := fund p gas
    moveGap q target req ret xs mode ∨ ∃ a, Accepted q target req ret xs mode a ∧
      eval init (moveBack q target req ret xs mode a) = some o := by
  intro q
  unfold moveBill at h
  unfold moveGap
  dsimp only at h ⊢
  change (if gas < fee q target then _ else _) = some o at h
  change (if gas < fee q target then _ else _) ∨ _
  split at h
  next low => rw [ite_eq_left low]; exact .inl trivial
  next paid =>
    rw [ite_eq_right paid]
    split at h
    next depth =>
      rw [ite_eq_left depth]
      rcases settleShort h exception with low | ⟨yes,_⟩
      · exact .inl low
      · contradiction
    next ready =>
      rw [ite_eq_right ready]
      cases ran : run (entry q target) (child q target (calldata req)) with
      | none => rw [ran] at h; contradiction
      | some a =>
        rw [ran,Option.bind_some] at h
        rcases settleShort h exception with low | ⟨ok,budget,ev⟩
        · exact .inl ⟨a,rfl,low⟩
        · exact .inr ⟨a,⟨Nat.le_of_not_lt paid,Nat.le_of_not_lt ready,ran,ok,budget⟩,ev⟩

private theorem settleLow {ex : Exit} (low : p.env.gas < replyGas mode ex) :
    mode.settle init p ret xs ex = some ⟨init,.exception,0,p.observations⟩ := by
  unfold replyGas at low
  split at low <;> simp [Ack.settle, *,Gate.rejected]

theorem moveGap.exhausts (low : moveGap (fund p gas) target req ret xs mode) :
    ∃ obs, moveBill init p target req ret xs mode gas = some ⟨init,.exception,0,obs⟩ := by
  unfold moveGap at low
  unfold moveBill
  dsimp only at low ⊢
  change (if gas < fee (fund p gas) target then _ else _) at low
  split at low
  next cheap => exact ⟨_,ite_eq_left cheap⟩
  next enough =>
    rw [ite_eq_right enough]
    split at low
    next deep =>
      rw [ite_eq_left deep,settleLow low]
      exact ⟨_,rfl⟩
    next ready =>
      obtain ⟨a,h,under⟩ := low
      rw [ite_eq_right ready,h,Option.bind_some,settleLow under]
      exact ⟨_,rfl⟩

theorem Accepted.bill (cont : Accepted (fund p gas) target req ret xs mode a) :
    moveBill init p target req ret xs mode gas =
      eval init (moveBack (fund p gas) target req ret xs mode a) := by
  unfold moveBill
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr (show fee (fund p gas) target ≤ gas from cont.paid)),
    ite_eq_right (Nat.not_lt.mpr cont.depth),cont.ran,Option.bind_some,Ack.settle,
    ite_eq_left cont.allowed,ite_eq_right (Nat.not_lt.mpr cont.budget)]
  rfl

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
