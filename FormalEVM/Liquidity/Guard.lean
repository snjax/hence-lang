import FormalEVM.World.ExecutionOps
import FormalEVM.Liquidity.Code

namespace FormalEVM.Liquidity
open World World.Execution World.Calls

variable {j : State} {f : Frame}

def dispatch (j : State) (f : Frame) : Process :=
  {env := {f with gas := f.gas - 120}, cpu := ⟨7,[],[]⟩, journal := j}

private def point (j : State) (f : Frame) (cost : Nat) (cpu : EVM.Frame) : Process :=
  {env := {f with gas := f.gas - cost}, cpu, journal := j}

private theorem entry {b : EVM.Frame} {g : Nat}
    (installed : j.ledger.code f.codeAt = code)
    (tail : EVM.Path code (Pure.input f) ⟨2,[j.ledger.state.transient f.owner 0],[]⟩ g b) :
    (102 + g ≤ f.gas → Path (start j f) (point j f (102+g) b)) ∧
    (f.gas < 102 + g → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  let p := start j f
  let q := point j f 2 ⟨1,[0],[]⟩
  let r := point j f 102 ⟨2,[j.ledger.state.transient f.owner 0],[]⟩
  have first := step_pure (p := p) (cost := 2) (b := ⟨1,[0],[]⟩) (by
    rw [show image p = code from installed]; rfl)
  have second := step_tload (p := q) (k := 0) (stack := []) (by
    rw [opcode,show image q = code from installed]; rfl) rfl
  have pure : EVM.Path (image r) (Pure.input r.env) r.cpu g b := by
    rw [show image r = code from installed]
    exact tail
  by_cases small : f.gas < 2
  · exact ⟨fun _ => by omega, fun _ => short first small j⟩
  have pq : Path p q := Path.advance first (by decide) (Nat.le_of_not_gt small)
    (Nat.zero_le _) (by decide)
  by_cases low : f.gas - 2 < 100
  · exact ⟨fun _ => by omega, fun _ => pq j _ (short second low j)⟩
  have qr : Path q r := by
    have segment := Path.advance second (by decide) (show 100 ≤ q.env.gas from Nat.le_of_not_gt low)
      (Nat.zero_le _) (by simp)
    simpa only [q,r,point,next,Nat.sub_sub] using segment
  have pr := pq.trans qr
  constructor
  · intro enough
    have rb := Path.pure pure (by change g ≤ f.gas - 102; omega)
    apply pr.trans
    simpa only [r,point,next,Nat.sub_sub] using rb
  · intro low'
    exact pr j _ (pure_short pure (by change f.gas - 102 < g; omega) j)

private theorem guardPrefix (i : EVM.Input) (lock : Nat) :
    EVM.Path code i ⟨2,[lock],[]⟩ 8 ⟨6,[58,i.value ||| lock],[]⟩ := by
  apply EVM.Path.first (g := 2) (b := ⟨3,[i.value,lock],[]⟩) rfl (by simp)
  apply EVM.Path.first (g := 3) (b := ⟨4,[i.value ||| lock],[]⟩) rfl (by simp)
  apply EVM.Path.first (g := 3) (b := ⟨6,[58,i.value ||| lock],[]⟩) rfl (by simp)
  exact .refl _

private theorem route {i : EVM.Input} {lock : Nat} (x : lock = 0) (y : i.value = 0) :
    EVM.Path code i ⟨2,[lock],[]⟩ 18 ⟨7,[],[]⟩ := by
  apply (guardPrefix i lock).trans (extra := 10)
  rw [x,y]
  exact .cons (g := 10) (b := ⟨7,[],[]⟩) rfl (by decide) (.refl _)

theorem unlocked (installed : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (zero : f.value = 0) (enough : 120 ≤ f.gas) :
    Path (start j f) (dispatch j f) :=
  (entry installed (route free zero)).1 enough

theorem unlocked_short (installed : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (zero : f.value = 0) (low : f.gas < 120) :
    eval j (start j f) = some ⟨j,.exception,0,[]⟩ :=
  (entry installed (route free zero)).2 low

private theorem denied {i : EVM.Input} {lock : Nat} (h : lock ≠ 0 ∨ i.value ≠ 0) :
    EVM.Path code i ⟨2,[lock],[]⟩ 23 ⟨61,[0,0],[]⟩ := by
  have nonzero : i.value ||| lock ≠ 0 := by rw [Ne,Nat.or_eq_zero_iff]; omega
  apply (guardPrefix i lock).trans (extra := 15)
  apply EVM.Path.first (g := 10) (b := ⟨58,[],[]⟩) _ (by decide)
  · apply EVM.Path.first (g := 1) (b := ⟨59,[],[]⟩) rfl (by decide)
    apply EVM.Path.first (g := 2) (b := ⟨60,[0],[]⟩) rfl (by decide)
    apply EVM.Path.first (g := 2) (b := ⟨61,[0,0],[]⟩) rfl (by decide)
    exact .refl _
  · change (if i.value ||| lock = 0 then EVM.Action.next 10 ⟨7,[],[]⟩
              else if 58 ∈ EVM.jumpdests code then EVM.Action.next 10 ⟨58,[],[]⟩
              else .exception) = _
    rw [ite_eq_right nonzero,destinations,ite_eq_left (by decide)]

set_option maxRecDepth 4096 in
theorem blocked (installed : j.ledger.code f.codeAt = code)
    (blocked : j.ledger.state.transient f.owner 0 ≠ 0 ∨ f.value ≠ 0) :
    eval j (start j f) =
      if f.gas < 125 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-125,[]⟩ := by
  have pre := entry installed (denied blocked)
  split
  · next low => exact pre.2 low
  next enough =>
    let p := point j f 125 ⟨61,[0,0],[]⟩
    have reject := halt_pure (p := p) (revert := true) (cost := 0) (data := []) (by
      rw [show image p = code from installed]; rfl) (Nat.zero_le _)
    exact pre.1 (Nat.le_of_not_gt enough) _ _ (halt reject j)

/-- Every call on locked owner storage, including a static read or a delegate
    call, rolls back before dispatch. No storage read, log or child call can
    occur during the rejected invocation. -/
theorem locked (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (lock : j.ledger.state.transient f.owner 0 ≠ 0) :
    run j f =
      if f.gas < 125 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-125,[]⟩ := by
  rw [run, native]
  exact blocked installed (.inl lock)

end FormalEVM.Liquidity
