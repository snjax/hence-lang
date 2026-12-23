import Hence.World.Gate

/-! Rejection after arbitrary prefixes, including calls. Even after the inner
    call commits, REVERT restores the *outer* snapshot and keeps observations. -/
namespace Hence.World.Execution.Gate
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable [H : EVM.Hash]

variable {p q : Process} {s : List Nat} {m : Bytes} {cost d pc : Nat}

def rejected (j : State) (p : Process) (cost : Nat) : Option Outcome :=
  if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
  else some ⟨j,.reverted [],p.env.gas-cost,p.observations⟩

theorem Deny.linear (h : Deny (image q) d) (path : Linear p cost q)
    (cpu : q.cpu = ⟨d,s,m⟩) (room : s.length ≤ 1022) (j : State) :
    eval j p = rejected j p (cost+5) := by
  have tail : EVM.Path (image q) (Pure.input q.env) q.cpu 5 ⟨d+3,0::0::s,m⟩ := by
    rw [cpu]; exact h.path _ _ _ room
  have trace := path.trans (Linear.pure tail)
  let last := next q 5 ⟨d+3,0::0::s,m⟩ q.journal
  have stop : EVM.step (image last) (Pure.input last.env) last.cpu = .halt 0 true [] := by
    change EVM.step (image q) _ ⟨d+3,0::0::s,m⟩ = _
    simp only [EVM.step,h.revert]; rfl
  unfold rejected
  split
  · exact trace.low (by assumption) j
  next gas =>
    rw [trace.paid (Nat.le_of_not_lt gas) j]
    simpa only [last,next,path.gas,path.seen,Nat.sub_sub,Nat.sub_zero,close,Exit.success,
      ↓reduceIte,Bool.false_eq_true] using halt (halt_pure stop (Nat.zero_le _)) j

theorem Deny.eval (h : Deny (image p) d)
    (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost ⟨d,s,m⟩)
    (room : s.length ≤ 1022) (j : State) :
    Execution.eval j p = rejected j p (cost+5) :=
  h.linear (q:=next p cost ⟨d,s,m⟩ p.journal) (Linear.pure path) rfl room j

theorem Deny.jump (h : Deny (image p) d)
    (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost ⟨pc,d::s,m⟩)
    (op : ((image p)[pc]?.getD 0).toNat = 0x56)
    (valid : d ∈ EVM.jumpdests (image p))
    (room : s.length ≤ 1022) (j : State) :
    Execution.eval j p = rejected j p (cost+13) := by
  have last : EVM.Path (image p) (Pure.input p.env) ⟨pc,d::s,m⟩ 8 ⟨d,s,m⟩ := by
    refine EVM.Path.first (g:=8) (b:=⟨d,s,m⟩) ?_ (by simp; omega) (.refl _)
    simp only [EVM.step,op,ite_eq_left valid]
  exact h.eval (path.trans last) room j

end Hence.World.Execution.Gate
