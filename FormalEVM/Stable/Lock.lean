import FormalEVM.Stable.Packets

namespace FormalEVM.Stable.Batch
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem guardStep {i : EVM.Input} (cond : Nat) :
    EVM.step code i ⟨357,[54,cond],[]⟩ =
      .next 10 ⟨if cond = 0 then 358 else 54,[],[]⟩ := by
  have op : (code[357]?.getD 0).toNat = 0x57 := rfl
  have dest : 54 ∈ EVM.jumpdests code := by rw [destinations]; decide
  simp only [EVM.step,op,ite_eq_left dest]
  split <;> rfl

def fits (i : EVM.Input) := Token.arg i 4 * 10^12 < EVM.modulus

theorem scaled (i : EVM.Input) :
    EVM.Path code i ⟨342,[],[]⟩ 35
      ⟨if Token.arg i 4 * 10^12 < EVM.modulus then 358 else 54,[],[]⟩ := by
  let limit := (EVM.modulus - 1) / 10^12
  let n := Token.arg i 4
  have safe : (EVM.flag (n > limit) = 0) ↔ n * 10^12 < EVM.modulus := by
    unfold EVM.flag limit EVM.modulus
    split <;> omega
  refine .first (g := 3) (b := ⟨348,[10^12],[]⟩)
    (push5 rfl (by decide +kernel)) (by simp) ?_
  refine .first (g := 2) (b := ⟨349,[0,10^12],[]⟩) rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨350,[EVM.modulus-1,10^12],[]⟩) rfl (by simp) ?_
  refine .first (g := 5) (b := ⟨351,[limit],[]⟩) rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨353,[4,limit],[]⟩) rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨354,[n,limit],[]⟩) rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨355,[EVM.flag (n > limit)],[]⟩) rfl (by simp) ?_
  refine .first (g := 3) (b := ⟨357,[54,EVM.flag (n > limit)],[]⟩) rfl (by simp) ?_
  refine .first (g := 10) (guardStep _) (by simp) ?_
  simp only [safe]
  exact .refl _

variable {p : Process} {pc : Nat} {m : Bytes}

def locked (p : Process) (pc : Nat) (m : Bytes) :=
  next p 100 ⟨pc+1,[],m⟩ (writeTransient p.journal p.env.owner 0 1)

private theorem lockTag (installed : image p = code) (cpu : p.cpu = ⟨pc,[0,1],m⟩)
    (loc : pc = 341 ∨ pc = 1129) : opcode p = 0x5d := by
  rw [opcode,installed,cpu]
  rcases loc with rfl|rfl <;> rfl

theorem denied (installed : image p = code) (cpu : p.cpu = ⟨pc,[0,1],m⟩)
    (loc : pc = 341 ∨ pc = 1129) (ro : p.env.readOnly = true) : V1.Abort p :=
  V1.Abort.exception (halt (step_tstore_static (lockTag installed cpu loc)
    (show p.cpu.stack = 0::1::[] by rw [cpu]) ro))

theorem lock (installed : image p = code) (cpu : p.cpu = ⟨pc,[0,1],m⟩)
    (loc : pc = 341 ∨ pc = 1129) (ok : p.env.readOnly = false) :
    Straight p 100 (locked p pc m) := by
  have st := step_tstore (lockTag installed cpu loc)
    (show p.cpu.stack = 0::1::[] by rw [cpu]) ok
  rw [cpu] at st
  exact Straight.single st (by decide) (by simp)

def seedStart (p : Process) :=
  let q := locked p 341 []
  next q 35 ⟨358,[],[]⟩ q.journal

theorem entered (installed : image p = code) (cpu : p.cpu = ⟨341,[0,1],[]⟩)
    (ok : p.env.readOnly = false) (bound : fits (Pure.input p.env)) :
    Straight p 135 (seedStart p) := by
  refine (lock installed cpu (.inl rfl) ok).trans (more := 35) (Straight.plain ?_)
  rw [show image (locked p 341 []) = code from installed]
  have path := scaled (Pure.input p.env)
  unfold fits at bound
  rw [ite_eq_left bound] at path
  exact path

/-- The scaling check precedes the first external call, even if the ERC-20
    would accept an accidentally reduced amount. -/
theorem overflow (installed : image p = code) (cpu : p.cpu = ⟨341,[0,1],[]⟩)
    (large : ¬ fits (Pure.input p.env)) : V1.Abort p := by
  cases ro : p.env.readOnly with
  | true => exact denied installed cpu (.inl rfl) ro
  | false =>
    let q := locked p 341 []
    let r := next q 35 ⟨54,[],[]⟩ q.journal
    have last : Straight q 35 r := by
      apply Straight.plain
      rw [show image q = code from installed]
      have check := scaled (Pure.input p.env)
      unfold fits at large
      rw [ite_eq_right large] at check
      exact check
    rcases V1.aborted ((lock installed cpu (.inl rfl) ro).trans last) with abstain|path
    · exact abstain
    · exact (rejectTail (p := r) installed rfl (by change 0 ≤ 1022; decide)).prev path

end FormalEVM.Stable.Batch
