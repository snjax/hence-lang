import FormalEVM.V1.Commit
import FormalEVM.World.StraightStorage
import FormalEVM.V1.Restore

namespace FormalEVM.V1.Commit
open World World.Execution DSL.Examples.V1
open EVM.Storage (Meter)
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def publish (p : Process) (post : EVM.Storage.State) :=
  writeTransient (patch p.journal p.env.owner post) p.env.owner 0 0

def receipt (p : Process) (m : Meter) (post : EVM.Storage.State)
    (data : EVM.Bytes) (entry : State) : Outcome :=
  if p.env.gas < m.need then ⟨entry,.exception,0,p.observations⟩
  else ⟨publish p post,.returned data,p.env.gas - m.cost,p.observations⟩

variable {p : Process}

/-- One proof for both release points. An SSTORE can have a nonzero
    stipend guard. Clearing the transient lock and returning pay their
    own gas. Failure at any point restores the enclosing checkpoint. -/
theorem release {m : Meter} {post : EVM.Storage.State} {pc extra : Nat}
    {rest : List Nat} {mem output : EVM.Bytes} {last : EVM.Frame}
    (installed : image p = code) (w : p.env.readOnly = false)
    (path : EVM.Storage.Measured code (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) m ⟨pc,0::0::rest,mem⟩ post)
    (op : (code[pc]?.getD 0).toNat = 0x5d) (small : rest.length ≤ 1024)
    (leave : ∀ i e st, EVM.Storage.Plain code i e ⟨pc+1,rest,mem⟩ st extra last st)
    (done : ∀ i, EVM.step code i last = .halt 0 false output)
    (entry : State) :
    eval entry p = some (receipt p (m.seq (.fixed (100+extra))) post output entry) := by
  rw [←installed] at path
  let q := applyStorage p m.cost ⟨pc,0::0::rest,mem⟩ post
  have store := step_tstore (p := q) (k := 0) (v := 0) (stack := rest) (by
    rw [opcode,show image q = code from installed]; exact op) rfl w
  let r := next q 100 ⟨pc+1,rest,mem⟩ (publish p post)
  have unlock : Straight q 100 r := Straight.single store (by decide) small
  have endPath : EVM.Storage.Plain (image r) (Pure.input r.env) (context r.journal r.env)
      r.cpu (project r.journal r.env.owner) extra last (project r.journal r.env.owner) := by
    rw [show image r = code from installed]; exact leave _ _ _
  have tail := unlock.trans (Straight.unchanged endPath)
  have gas : q.env.gas = p.env.gas - m.cost := rfl
  rw [receipt]
  split
  next low =>
    change p.env.gas < max m.need (m.cost + (100+extra)) at low
    by_cases short : p.env.gas < m.need
    · exact storage_short path short entry
    exact Path.storage path (Nat.le_of_not_gt short) entry _ (tail.low (by omega) entry)
  next funds =>
    change ¬ p.env.gas < max m.need (m.cost + (100+extra)) at funds
    let t := next r extra last r.journal
    have stop := halt_pure (p := t) (cost := 0) (data := output) (revert := false)
      (by rw [show image t = code from installed]; exact done _) (Nat.zero_le _)
    have endGas : t.env.gas - 0 = p.env.gas - (m.cost + (100+extra)) := by
      change p.env.gas - m.cost - 100 - extra - 0 = _
      rw [Nat.sub_zero,Nat.sub_sub,Nat.sub_sub]
    rw [endGas] at stop
    exact (Path.storage path (by omega)).trans (tail.path (by omega)) entry _ (halt stop entry)

def seedReceipt (p : Process) (entry : State) :=
  let i := Pure.input p.env
  let e := context p.journal p.env
  let s := project p.journal p.env.owner
  let a := arg i 4
  let b := arg i 36
  let fee := seedFee e s (packedReserves a b)
  receipt p (fee.seq (.fixed 100)) (seeded e s a b) [] entry

theorem seedExec (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = seedStart (Pure.input p.env) (context p.journal p.env))
    (a : arg (Pure.input p.env) 4 < 2^128)
    (b : arg (Pure.input p.env) 36 < 2^128) (entry : State) :
    eval entry p = some (seedReceipt p entry) := by
  have path := seed (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w a b
  rw [←cpu] at path
  exact release (extra := 0) (last := ⟨455,[],seedMem p.env.owner.val
    (arg (Pure.input p.env) 4) (arg (Pure.input p.env) 36)⟩)
    (output := []) installed w path rfl (by decide) (fun _ _ _ => .refl _ _) (fun _ => rfl) entry

def tradeReceipt (p : Process) (d : Direction) (buy : Bool) (x y dx dy : Nat) (entry : State) :=
  let e := context p.journal p.env
  let s := project p.journal p.env.owner
  let fee := tradeFee e s d x y dx dy
  receipt p (fee.seq (.fixed 118)) (traded e s d x y dx dy) (reply buy dx dy) entry

variable {x y dx dy : Nat} {d : Direction} {buy : Bool}

theorem tradeExec (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = tradeStart (context p.journal p.env) d buy x y dx dy)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128) (entry : State) :
    eval entry p = some (tradeReceipt p d buy x y dx dy entry) := by
  have path := trade (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w d buy plus minus small
  rw [←cpu] at path
  exact release (extra := 18) installed w path rfl (by simp)
    (fun i e s => chooseReturn i e s buy dx dy) (fun i => returned i buy dx dy) entry

end FormalEVM.V1.Commit
