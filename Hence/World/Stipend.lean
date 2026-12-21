import Hence.World.Fuel

/-! Effects of a child with at most 2300 gas in the supported Cancun machine.
    SSTORE requires 2301 gas and another transfer of ETH needs at least 9000.
    A child can still append logs, change transient storage and make calls.
    Nothing here requires the recipient to have empty code. -/
namespace Hence.World.Execution.Stipend
open Calls
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

/-- The starting journal already includes the CALL's value transfer. -/
structure Preserved (before after : State) : Prop where
  balance : after.ledger.balance = before.ledger.balance
  nonce : after.ledger.nonce = before.ledger.nonce
  code : after.ledger.code = before.ledger.code
  timestamp : after.ledger.state.timestamp = before.ledger.state.timestamp
  original : after.ledger.state.original = before.ledger.state.original
  current : after.ledger.state.current = before.ledger.state.current
  refund : after.ledger.state.refund = before.ledger.state.refund
  logs : ∃ tail, after.ledger.state.logs = before.ledger.state.logs ++ tail

variable {j k l : State} {p q : Process} {a : Outcome} {t : Call}

theorem Preserved.same (same : k.ledger = j.ledger) : Preserved j k := by
  constructor <;> rw [same] <;> try rfl
  exact ⟨[],(List.append_nil _).symm⟩

theorem Preserved.refl (j : State) : Preserved j j := .same rfl

theorem Preserved.trans (x : Preserved j k) (y : Preserved k l) : Preserved j l := by
  refine ⟨y.balance.trans x.balance,y.nonce.trans x.nonce,y.code.trans x.code,
    y.timestamp.trans x.timestamp,y.original.trans x.original,y.current.trans x.current,
    y.refund.trans x.refund,?_⟩
  obtain ⟨s,b⟩ := x.logs
  obtain ⟨u,c⟩ := y.logs
  exact ⟨s++u,by rw [c,b,List.append_assoc]⟩

private theorem storage {c i e f s g guard cpu out}
    (h : EVM.Storage.step c i e f s = .next g guard cpu out)
    (small : guard ≤ 2300) :
    out.current = s.current ∧ out.refund = s.refund ∧ ∃ tail, out.logs = s.logs ++ tail := by
  unfold EVM.Storage.step at h
  split at h <;> try contradiction
  · cases h; exact ⟨rfl,rfl,[],(List.append_nil _).symm⟩
  unfold EVM.Storage.extra at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals try cases h; exact ⟨rfl,rfl,[],(List.append_nil _).symm⟩
  · split at h <;> try contradiction
    cases h; contradiction
  · split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨rfl,rfl,_,rfl⟩

private def Safe (p : Process) : Action → Prop
  | .next q => Preserved p.journal q.journal
  | .enter t => beginCall p = .entered t
  | _ => True

private theorem advance_safe (p : Process) (g guard : Nat) (f : EVM.Frame) (j : State)
    (ok : guard ≤ p.env.gas → Preserved p.journal j) :
    Safe p (advance p g guard f j) := by
  unfold advance
  split
  · trivial
  · exact ok (by omega)

private theorem copy_safe (p : Process) (bs dst off size rest) {mem : Bool} :
    Safe p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact advance_safe _ _ _ _ _ (fun _ => .refl _)

private theorem refusal (h : beginCall p = .refused q) : Preserved p.journal q.journal := by
  unfold beginCall at h
  dsimp only at h
  split at h <;> try contradiction
  unfold invoke at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact .same rfl

private theorem extra_safe (p : Process) : Safe p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_safe _ _ _ _ _ (fun _ => .same rfl)
    | exact copy_safe ..
    | exact True.intro
    | skip
  · split
    · trivial
    · exact copy_safe ..
  · split
    · trivial
    · exact advance_safe _ _ _ _ _ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,[],(List.append_nil _).symm⟩)
  · split <;> first | exact True.intro | exact (by assumption : beginCall p = .entered _)
                     | apply refusal; assumption

private theorem safe (small : p.env.gas ≤ 2300) : Safe p (step p) := by
  unfold step
  split
  · next _ _ _ s h =>
      apply advance_safe
      intro paid
      obtain ⟨cur,ref,logs⟩ := storage h (Nat.le_trans paid small)
      refine ⟨rfl,rfl,rfl,rfl,rfl,?_,ref,logs⟩
      funext addr
      change (if addr = p.env.owner then s.current else _) = _
      split
      · subst addr; exact cur
      · rfl
  · split <;> exact True.intro
  · trivial
  · exact extra_safe p

theorem no_transfer (small : p.env.gas ≤ 2300) (h : beginCall p = .entered t) :
    t.msg.transfer = 0 := by
  have paid := (entered h).affordable
  unfold overhead at paid
  dsimp only at paid
  apply Classical.byContradiction
  intro nz
  rw [ite_eq_right nz] at paid
  omega

private theorem nested (small : p.env.gas ≤ 2300) (h : beginCall p = .entered t)
    (ok : Preserved t.entry a.pending) : Preserved p.journal (resume t a).journal := by
  have susp : t.suspended.journal.ledger = p.journal.ledger := by
    rw [(entered h).touch]; rfl
  have same : t.entry.ledger = p.journal.ledger := by
    simp only [Ticket.entry,Ledger.transfer,no_transfer small h,true_or,↓reduceIte,susp]
  apply Preserved.trans (Preserved.same (j:=p.journal) (k:=t.entry) same)
  have eq : (resume t a).journal.ledger = (a.finish t.suspended.journal).ledger := rfl
  unfold Attempt.finish at eq
  split at eq
  · exact ok.trans (.same eq)
  · exact .same (eq.trans (susp.trans same.symm))

private theorem preserved {n : Nat} (small : p.env.gas ≤ 2300) (prior : Preserved j p.journal)
    (ran : drive j n p = some a) : Preserved j a.pending := by
  induction n generalizing j p a with
  | zero => contradiction
  | succ n ih =>
    have ok := safe small
    rw [drive] at ran
    cases act : step p <;> rw [act] at ok ran <;> dsimp only [Safe] at ok ran
    case unsupported => contradiction
    case halt e left =>
      cases ran
      simp only [close]
      split
      · exact prior
      · exact .refl _
    case next q =>
      exact ih (Nat.le_trans (Nat.le_of_lt (next_lt act)) small) (prior.trans ok) ran
    case enter t =>
      split at ran
      · contradiction
      cases called : drive t.entry n (start t.entry t.child) with
      | none => rw [called] at ran; contradiction
      | some b =>
        rw [called] at ran
        change drive j n (resume t b) = some a at ran
        have low : (start t.entry t.child).env.gas ≤ 2300 :=
          Nat.le_trans (Nat.le_of_lt (child_gas ok)) small
        have effect := ih low (.refl _) called
        have paid : b.gasLeft ≤ t.child.gas := drive_metered called
        have less : (resume t b).env.gas < p.env.gas := decrease ok (a:=b) paid
        exact ih (Nat.le_trans (Nat.le_of_lt less) small) (prior.trans (nested small ok effect)) ran

theorem effects {f : Frame} (small : f.gas ≤ 2300) (ran : run j f = some a) :
    Preserved j a.pending := by
  unfold run at ran
  split at ran
  · contradiction
  · exact preserved (p:=start j f) small (.refl j) ran

end Hence.World.Execution.Stipend
