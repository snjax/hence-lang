import FormalEVM.Flash.Settlement

namespace FormalEVM.Flash.Loan
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

def tally (p : Process) := p.journal.ledger.state.current p.env.owner 0

def final (p : Process) (a n : Nat) : State :=
  let book := updated (project p.journal p.env.owner) (context p.journal p.env) a n
  writeTransient (patch p.journal p.env.owner book) p.env.owner 0 0

def price (p : Process) (n : Nat) :=
  (meter (project p.journal p.env.owner) (context p.journal p.env) n).cost + 106

theorem publish (p : Process) (a n : Nat) :
    (final p a n).ledger.state.current p.env.owner 0 = tally p + fee n ∧
    (final p a n).ledger.state.logs =
      p.journal.ledger.state.logs ++ [event p.env.owner.val a n] ∧
    phaseWord (final p a n) p.env = 0 ∧
    (final p a n).ledger.code = p.journal.ledger.code ∧
    ∀ other, other ≠ p.env.owner →
      (final p a n).ledger.state.current other = p.journal.ledger.state.current other := by
  simp [final,updated,writeTransient,phaseWord,patch,report,project,context,
    EVM.Storage.State.store,EVM.Storage.State.touch,tally]
  intro other ne
  simp [ne]

variable {p : Process} {a n due b : Nat}


private theorem unlock (installed : image p = code) (rw : p.env.readOnly = false)
    (cpu : p.cpu = ⟨450,[0,0],mem n due b⟩) :
    (V1.Abort p ∧ p.env.gas < 106) ∨ ∀ entry, eval entry p = some
      ⟨writeTransient p.journal p.env.owner 0 0,.returned (EVM.write 32 (fee n)),
        p.env.gas-106,p.observations⟩ := by
  let r := next p 100 ⟨451,[],mem n due b⟩ (writeTransient p.journal p.env.owner 0 0)
  let t := next r 6 ⟨455,[128,32],mem n due b⟩ r.journal
  have op : opcode p = 0x5d := by rw [opcode,installed,cpu]; rfl
  have h := step_tstore (k := 0) (v := 0) (stack := []) op (by rw [cpu]) rw
  rw [cpu] at h
  have unlock : Straight p 100 r := .single h (by decide) (by simp)
  have ret : Straight r 6 t := Straight.unchanged (by
    rw [show image r = code from installed]; exact Block.done _ _ _ _)
  by_cases low : p.env.gas < 106
  · exact .inl ⟨.exception ((unlock.trans ret).low low),low⟩
  have path := (unlock.trans ret).path (Nat.le_of_not_gt low)
  have stop := halt_pure (p := t) (revert := false) (cost := 0)
    (data := EVM.write 32 (fee n)) (by
      rw [show image t = code from installed]; exact paid _ n due b) (Nat.zero_le _)
  have gas : t.env.gas - 0 = p.env.gas - 106 := by
    change p.env.gas - 100 - 6 - 0 = _
    rw [Nat.sub_zero,Nat.sub_sub]
  rw [gas] at stop
  exact .inr (fun entry => path entry _ (halt stop entry))

theorem releaseExact (installed : image p = code) (rw : p.env.readOnly = false)
    (cpu : p.cpu = ⟨392,[],mem n due b⟩) (addr : arg (Pure.input p.env) 4 = a)
    (word : n < EVM.modulus) (low : tally p + fee n < EVM.modulus) :
    (V1.Abort p ∧ (p.env.gas < (meter (project p.journal p.env.owner)
      (context p.journal p.env) n).need ∨ p.env.gas < price p n)) ∨ ∀ entry, eval entry p =
      some ⟨final p a n,.returned (EVM.write 32 (fee n)),p.env.gas - price p n,p.observations⟩ := by
  let s := project p.journal p.env.owner
  let e := context p.journal p.env
  let m := meter s e n
  let after := updated s e a n
  let done := EVM.Frame.mk 450 [0,0] (mem n due b)
  have proof : EVM.Storage.Measured (image p) (Pure.input p.env) e p.cpu s m done after := by
    have h := commit (Pure.input p.env) e s n due b rw word low
    rw [addr] at h
    rw [installed,cpu]; exact h
  by_cases small : p.env.gas < m.need
  · exact .inl ⟨.exception (storage_short proof small),.inl small⟩
  let q := applyStorage p m.cost done after
  have path : Path p q := .storage proof (Nat.le_of_not_gt small)
  rcases unlock (p := q) (n := n) (due := due) (b := b) installed rw rfl with abort|success
  · have left : p.env.gas - m.cost < 106 := abort.2
    exact .inl ⟨abort.1.prev path,.inr (by
      change p.env.gas < m.cost + 106
      omega)⟩
  have gas : q.env.gas - 106 = p.env.gas - price p n := by
    change p.env.gas - m.cost - 106 = _
    rw [Nat.sub_sub]
    rfl
  refine .inr (fun entry => path entry _ ?_)
  rw [← gas]
  exact success entry

theorem release (installed : image p = code) (rw : p.env.readOnly = false)
    (cpu : p.cpu = ⟨392,[],mem n due b⟩) (addr : arg (Pure.input p.env) 4 = a)
    (word : n < EVM.modulus) (low : tally p + fee n < EVM.modulus) :
    V1.Abort p ∨ ∀ entry, eval entry p =
      some ⟨final p a n,.returned (EVM.write 32 (fee n)),p.env.gas - price p n,p.observations⟩ := by
  exact (releaseExact installed rw cpu addr word low).imp_left And.left

theorem unpaid (installed : image p = code) (cpu : p.cpu = ⟨456,[],mem n due b⟩)
    (fits : due < EVM.modulus) (word : b < EVM.modulus) :
    V1.Abort p ∨ ∀ entry, eval entry p =
      some ⟨entry,.reverted (errorBytes b due),p.env.gas - 38,p.observations⟩ := by
  let m := scratch [EVM.read 4 (code.drop 463),b,due,n,fee n,due]
  let q := next p 38 ⟨479,[28,68],m⟩ p.journal
  have build : Straight p 38 q := Straight.unchanged (by
    rw [installed,cpu]; exact Block.underpaid _ _ _ _ _ _ _ word fits)
  rcases V1.aborted build with stop|path
  · exact .inl stop
  have stop := halt_pure (p := q) (cost := 0) (data := errorBytes b due) (revert := true)
    (by rw [show image q = code from installed]; exact underpaid _ n due b) (Nat.zero_le _)
  exact .inr (fun entry => path entry _ (halt stop entry))

end FormalEVM.Flash.Loan
