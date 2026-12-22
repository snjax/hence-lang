import Hence.IR.Auto.ServiceJournal
import Hence.World.GateFrame
import Std.Data.HashMap.Lemmas

/-! Input-only funding test for finite service histories. Reserve the
    entire transaction gas limit at the declared effective price plus
    attached value, separately for each sender. No receipt, reimbursement,
    incoming ETH or storage observation contributes to the budget. -/
namespace Hence.IR.Auto.ServiceReplay.Budget
open World World.Execution World.Calls
attribute [local irreducible] run

/-- A frame without an external fee need not scan calldata or access lists. -/
def maximum (i : Request) := match i.fee with
  | none => i.frame.value
  | some price => i.limit * price + i.frame.value

theorem maximum_eq (i : Request) : maximum i = i.limit * i.fee.getD 0 + i.frame.value := by
  cases h : i.fee <;> simp [maximum,h]

private abbrev Book := Std.HashMap Address Nat
@[inline] private def remaining (j : State) (b : Book) (x : Address) :=
  b[x]?.getD (j.ledger.balance x)
@[inline] private def reserve (j : State) (b : Book) (i : Request) :=
  let x := i.frame.sender
  b.insert x (remaining j b x - maximum i)

private def loop (j : State) (b : Book) : List Request → Bool
  | [] => true
  | i::xs =>
    decide (i.payable j) && (maximum i == 0 || (j.ledger.code i.frame.sender).isEmpty) &&
    decide (maximum i ≤ remaining j b i.frame.sender) && loop j (reserve j b i) xs

/-- For direct roots, every accepted envelope will be payable after any
    completed prefix. A code-bearing account may send free frame requests,
    but its own code could spend ETH, so no positive reserve relies on it. -/
def check (j : State) (xs : List Request) := loop j {} xs

variable {j k : State} {xs ys : List Request} {i : Request} {o : Outcome}

theorem free (h : xs.all (fun r => r.frame.value == 0 && r.fee.isNone) = true) :
    check j xs = true := by
  suffices ∀ b, loop j b xs = true from this {}
  induction xs with
  | nil => exact fun _ => rfl
  | cons i xs ih =>
    have pair := Bool.and_eq_true_iff.mp (List.all_cons .. ▸ h)
    have gratis : i.free := by simpa [Request.free] using pair.1
    simp [loop,gratis.payable j,maximum,gratis.1,gratis.2,ih pair.2]

theorem initial (ok : check j (xs ++ ys) = true) : check j xs = true := by
  suffices ∀ b, loop j b (xs ++ ys) = true → loop j b xs = true from this {} ok
  clear ok
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons i xs ih =>
    simp only [List.cons_append,loop,Bool.and_eq_true]
    exact fun _ h => ⟨h.1,ih _ h.2⟩

private theorem transfer (l : Ledger Accounts) (src dst x : Address) (n : Nat) :
    l.balance x ≤ (l.transfer src dst n).balance x + (if x = src then n else 0) := by
  unfold Ledger.transfer
  split
  · omega
  by_cases a : x = src
  · simp only [a,↓reduceIte]; omega
  simp only [a,↓reduceIte]
  split
  · rename_i b; rw [b]; omega
  · omega

private theorem emptyPending {f : Frame} (executed : Executed j f o)
    (empty : j.ledger.code f.codeAt = []) : o.pending = j := by
  have stop : step (start j f) = .halt (.returned []) f.gas := by
    rw [step,show image (start j f) = [] from empty]
    rfl
  obtain ⟨_|n,ran⟩ := executed.ran
  · contradiction
  rw [drive,stop] at ran
  cases ran
  rfl

private def Safe (x : Address) (n : Nat) (j : State) :=
  j.ledger.code x = [] ∧ n ≤ j.ledger.balance x

/-- CALL can send ETH to a code-free account but cannot execute a debit
    there. DELEGATECALL keeps the foreign storage owner. Prove this over
    both the nested execution and its continuation (including rollback). -/
private theorem protectedTree {p : Process} {x : Address} {n : Nat}
    (tree : Watched Executed j p o) (base : Safe x n j) (now : Safe x n p.journal)
    (away : p.env.owner ≠ x) : Safe x n o.pending := by
  induction tree with
  | next move _ ih =>
    have step := Gate.localStep move
    have still := step.foreign x (Ne.symm away)
    exact ih base ⟨still.code.trans now.1,still.balance.symm ▸ now.2⟩ (step.owner.symm ▸ away)
  | halt stop =>
    simp only [close]
    split <;> assumption
  | @enter j p t a b move ran _ _ _ ih rest =>
    have call := entered (entered_step move)
    have startOK : Safe x n t.entry := by
      refine ⟨by rw [child_code move]; exact now.1,?_⟩
      simp only [Ticket.entry,call.touch,call.owner,Journal.touch]
      apply Nat.le_trans now.2
      simpa [Ne.symm away] using transfer p.journal.ledger p.env.owner t.msg.target x t.msg.transfer
    have after : Safe x n b.pending := by
      by_cases here : t.child.owner = x
      · rw [emptyPending ran (by rw [Gate.route call.dispatch away here]; exact startOK.1)]
        exact startOK
      exact ih startOK startOK here
    apply rest base
    · change Safe x n (b.finish t.suspended.journal)
      unfold Attempt.finish
      split
      · exact after
      rw [call.touch]; exact now
    · change t.suspended.env.owner ≠ x
      rw [call.owner]; exact away

theorem noDebit {f : Frame} {x : Address} (direct : f.codeAt = f.owner)
    (empty : j.ledger.code x = []) (ran : run j f = some o) :
    j.ledger.balance x ≤ o.pending.ledger.balance x := by
  obtain ⟨exec,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
  by_cases here : f.owner = x
  · rw [emptyPending exec (by rw [direct,here]; exact empty)]
    exact Nat.le_refl _
  have safe : Safe x (j.ledger.balance x) j := ⟨empty,Nat.le_refl _⟩
  exact (protectedTree tree safe safe here).2

/-- The maximum debit of any code-free account is charged only on its
    own inputs, even when the execution receives ETH or spends all gas. -/
theorem bound {x : Address} (direct : i.frame.codeAt = i.frame.owner)
    (empty : j.ledger.code x = []) (ran : run (i.credit j) i.frame = some o) :
    j.ledger.balance x ≤ (i.settle j o).ledger.balance x +
      (if x = i.frame.sender then maximum i else 0) := by
  have same : (i.enter j).ledger.balance = j.ledger.balance := by
    unfold Invocation.enter; split <;> rfl
  have opening : j.ledger.balance x ≤ (i.before j).ledger.balance x +
      (if x = i.frame.sender then i.limit * i.fee.getD 0 else 0) := by
    cases fee : i.fee <;> by_cases h : x = i.frame.sender <;>
      simp [Request.before,same,h,fee] <;> omega
  have payment : (i.before j).ledger.balance x ≤ (i.credit j).ledger.balance x +
      (if x = i.frame.sender then i.frame.value else 0) :=
    transfer (i.before j).ledger i.frame.sender i.frame.owner x i.frame.value
  have runOK := noDebit (x := x) direct (by rw [i.images]; exact empty) ran
  let post := if i.keep then o.finish (i.before j) else i.before j
  have after : (i.before j).ledger.balance x ≤ post.ledger.balance x +
      (if x = i.frame.sender then i.frame.value else 0) := by
    unfold post Attempt.finish
    split
    · split <;> omega
    · omega
  have refund : post.ledger.balance x ≤ (i.settle j o).ledger.balance x := by
    cases fee : i.fee <;> by_cases h : x = i.frame.sender <;> simp [Request.settle,fee,post,h]
  rw [maximum_eq]
  by_cases h : x = i.frame.sender <;> simp only [h,↓reduceIte] at opening after refund ⊢ <;> omega

private def Covered (j : State) (b : Book) (k : State) :=
  k.ledger.code = j.ledger.code ∧
  ∀ x, j.ledger.code x = [] → remaining j b x ≤ k.ledger.balance x

private theorem extend {b : Book} (covered : Covered j b k)
    (direct : i.frame.codeAt = i.frame.owner) (ran : run (i.credit k) i.frame = some o) :
    Covered j (reserve j b i) (i.settle k o) := by
  refine ⟨(Request.installed ran).trans covered.1,?_⟩
  intro x empty
  have prev := covered.2 x empty
  have debit := bound (x := x) direct (by rw [covered.1]; exact empty) ran
  by_cases here : i.frame.sender = x
  · subst x
    simp [reserve,remaining] at debit prev ⊢
    omega
  · simp [reserve,remaining,Std.HashMap.getElem?_insert,here,Ne.symm here] at debit prev ⊢
    exact Nat.le_trans prev debit

/-- The admission algorithm is independent of the evaluator. This lemma
    connects it to the solvency obligation for any actual direct prefix. -/
theorem payable {qs : List RecordedCall} (ok : check j (xs ++ i::ys) = true)
    (direct : ∀ r ∈ xs, r.frame.codeAt = r.frame.owner)
    (played : driveJournal j xs = some (qs,k)) : i.payable k := by
  suffices ∀ b s, Covered j b s → loop j b (xs ++ i::ys) = true →
      driveJournal s xs = some (qs,k) → i.payable k from
    this {} j ⟨rfl,by simp [remaining]⟩ ok played
  clear played ok
  induction xs generalizing qs with
  | nil =>
    intro b s cover ok played
    cases played
    simp only [List.nil_append,loop,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
      beq_iff_eq,List.isEmpty_iff] at ok
    have limit : maximum i ≤ k.ledger.balance i.frame.sender := by
      rcases ok.1.1.2 with none|empty
      · rw [none]; exact Nat.zero_le _
      exact Nat.le_trans ok.1.2 (cover.2 _ empty)
    have initial := ok.1.1.1
    cases fee : i.fee <;> simp [Request.payable,maximum,fee,cover.1] at initial limit ⊢ <;> grind
  | cons h t ih =>
    intro b s cover ok played
    simp only [List.cons_append,loop,Bool.and_eq_true] at ok
    simp only [List.forall_mem_cons] at direct
    rw [driveJournal] at played
    split at played
    · contradiction
    simp only [bind,Option.bind,pure,Pure.pure] at played
    cases ran : run (h.credit s) h.frame with
    | none => rw [ran] at played; contradiction
    | some o =>
      rw [ran] at played
      cases tail : driveJournal (h.settle s o) t with
      | none => simp [tail] at played
      | some pair =>
        obtain ⟨_,_⟩ := pair
        simp only [tail] at played
        cases played
        exact ih direct.2 _ _ (extend cover direct.1 ran) ok.2 tail

end Hence.IR.Auto.ServiceReplay.Budget
