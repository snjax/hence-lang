import FormalEVM.Market.Token

namespace FormalEVM.Market.Token
open World World.Execution Transfer
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {p : Process} {token : Address} {r : Request} {ret : Nat} {tail : List Nat} {m : EVM.Bytes}

/-- Exact evaluation from the token helper entry through the checked
    return jump. Failed transfers roll back the whole enclosing call. A
    child outside the executable World fragment propagates `none`. -/
theorem checked (img : image p = code) (cpu : p.cpu = start r ret tail m)
    (mem : m.length = 64) (fit : r.amount < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (sender : same p r) (wide : tail.length ≤ 1016)
    (valid : ret ∈ EVM.jumpdests code) (j : State) :
    let q := ready p token r ret tail
    eval j p =
      if p.env.gas < cost p r then some ⟨j,.exception,0,p.observations⟩
      else if q.env.gas < fee q token then some ⟨j,.exception,0,q.observations⟩
      else if q.journal.depth+1 > 1024 then Gate.rejected j (declined q token r (ret::tail)) 46
      else (run (entry q token) (child q token r)).bind
        (fun a => Gate.settle j (finish q token r (ret::tail) a) ret tail
          (decide (Wire.decode .bool a.exit = .value 1)) 41 8) := by
  obtain ⟨path,site⟩ := prepared img cpu mem fit slot sender wide
  dsimp only
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    have sameImage : image (ready p token r ret tail) = code := img
    apply site.checked (reject := 63)
    · rw [sameImage]
      exact Guards.transfer
    · rw [sameImage]; exact valid

def resumed (p : Process) (token : Address) (r : Request) (ret : Nat)
    (tail : List Nat) (a : Outcome) : Process :=
  Gate.back (finish (ready p token r ret tail) token r (ret::tail) a) ret tail 49

theorem returned {a : Outcome} (img : image p = code)
    (site : Site (ready p token r ret tail) token r (ret::tail))
    (ran : run (entry (ready p token r ret tail) token)
      (child (ready p token r ret tail) token r) = some a) :
    let b := resumed p token r ret tail a
    image b = code ∧ b.cpu.pc = ret ∧ b.cpu.stack = tail ∧
    b.cpu.memory.length = 32 * EVM.words r.size ∧
    b.env = {p.env with gas := b.env.gas} := by
  refine ⟨(image_eq ran (ret::tail)).trans img,rfl,rfl,?_,rfl⟩
  rw [show (resumed p token r ret tail a).cpu.memory =
      Transfer.memory (ready p token r ret tail) a.exit from rfl,site.memory_length]
  exact congrArg (fun n => 32 * EVM.words n) r.bytes_length

end FormalEVM.Market.Token
