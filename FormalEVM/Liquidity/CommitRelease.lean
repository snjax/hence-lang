import FormalEVM.V1.CommitWorld
import FormalEVM.Liquidity.Code

namespace FormalEVM.Liquidity.Commit
open World World.Execution
open EVM.Storage (Meter)
open V1.Commit (receipt publish)
set_option maxRecDepth 16000
set_option maxHeartbeats 750000

variable {p : Process}

/-- All LP updates and swaps release the lock only after logging. An SSTORE can have a nonzero
    stipend guard. Clearing the transient lock and returning pay their
    own gas. Failure at any point restores the enclosing checkpoint. -/
theorem release {code : EVM.Bytes} {m : Meter} {post : EVM.Storage.State} {pc extra : Nat}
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

end FormalEVM.Liquidity.Commit
