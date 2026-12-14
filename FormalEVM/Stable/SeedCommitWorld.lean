import FormalEVM.Stable.SeedCommit
import FormalEVM.Stable.SeedCommitRelease
import FormalEVM.Stable.Paid

namespace FormalEVM.Stable.SeedCommit
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

def meter (p : Process) :=
  ((fee (context p.journal p.env) (project p.journal p.env.owner)
    (quantity (Pure.input p.env))).seq (.fixed 100))

def post (p : Process) :=
  seeded (context p.journal p.env) (project p.journal p.env.owner) (quantity (Pure.input p.env))

variable {p q : Process}
variable {e : EVM.Storage.Env} {st : EVM.Storage.State} {lots : Nat}

theorem rep (initial : StorageRep st DSL.empty) (sender : e.caller < 2^160)
    (limit : 3*(10^12*lots) < 2^96) :
    StorageRep (seeded e st (10^12*lots)) (DSL.Examples.Stable.seeded e.caller lots) := by
  constructor
  · intro asset known
    have notTotal : asset ≠ totalKey := by unfold totalKey EVM.modulus; omega
    have empty := initial.coin asset known
    simp [DSL.empty,V1.packedReserves] at empty
    simp only [seeded,appendLog,EVM.Storage.State.store,ite_eq_right notTotal,
      DSL.Examples.Stable.seeded,DSL.Examples.Stable.reserve,DSL.Examples.Stable.treasury,
      V1.packedReserves,empty]
    simp
    repeat' first | rfl | split | omega
  · intro asset _
    simp [DSL.Examples.Stable.seeded,DSL.Examples.Stable.reserve]
    split <;> omega
  · intro asset _
    simp [DSL.Examples.Stable.seeded,DSL.Examples.Stable.reserve,DSL.Examples.Stable.treasury]
  · simp [seeded,appendLog,EVM.Storage.State.store,DSL.Examples.Stable.seeded,
      DSL.Examples.Stable.reserve]
  · simpa [DSL.Examples.Stable.seeded,DSL.Examples.Stable.reserve] using limit
  · simpa [DSL.Examples.Stable.seeded,DSL.Examples.Stable.reserve] using sender

theorem bridge (paid : Batch.Kept [30,40,50] (Batch.c p).done p q) :
    q.cpu = start (Pure.input q.env) (context q.journal q.env) := by
  rw [paid.cpu,paid.env]
  simp only [Batch.c,Batch.seedC,Batch.pull,Batch.n,Transfer.done,V1.Packet.tail,
    V1.Packet.w2,V1.Packet.w3,↓reduceIte,start,memory,quantity,List.append_nil,List.append_assoc,
    Nat.mul_comm (10^12)]
  rfl

theorem execute (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = start (Pure.input p.env) (context p.journal p.env))
    (small : 3*quantity (Pure.input p.env) < 2^96) (entry : State) :
    eval entry p = some (V1.Commit.receipt p (meter p) (post p) [] entry) := by
  have path := commit (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w small p.env.sender.isLt
  rw [←cpu] at path
  exact release (extra := 0) (last := ⟨528,[],memory (Pure.input p.env) (context p.journal p.env)
    (3*quantity (Pure.input p.env))⟩)
    (output := []) installed w path rfl (by decide) (fun _ _ _ => .refl _ _) (fun _ => rfl) entry

end FormalEVM.Stable.SeedCommit
