import Hence.IR.Auto.ServiceJournal
import Hence.IR.Auto.ServiceEffects
import Hence.Proof.Bundle.Launch
import Hence.World.Reentry

/-! ETH conservation on the shared journal. Check the initial allocation and
    the instruction boundaries of installed images once, independently of the
    number, order and recipients of the calls. The supply bound is mathematical.
    Only its sparse upper bound is ever evaluated. -/
namespace Hence.IR.Auto.ServiceReplay.Funds
open World World.Execution World.Calls Proof
attribute [local irreducible] run step
set_option maxRecDepth 5000

abbrev Book := Address → Nat

-- Keep the enormous enumeration opaque to reduction. This witness occurs
-- only in specifications, never in an executable check.
private noncomputable opaque addresses : {as : List Address // as.Nodup ∧ ∀ a, a ∈ as} :=
  ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩

noncomputable def total (b : Book) : Nat := (addresses.val.map b).sum

private def put (b : Book) (x : Address) (n : Nat) : Book :=
  fun a => if a = x then n else b a

private theorem replace (b : Book) (x : Address) (n : Nat) :
    total (put b x n) + b x = total b + n := by
  suffices aux : ∀ as : List Address, as.Nodup → x ∈ as →
      (as.map (put b x n)).sum + b x = (as.map b).sum + n from
    aux _ addresses.property.1 (addresses.property.2 _)
  intro as unique mem
  induction as with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons,List.sum_cons]
    by_cases eq : a = x
    · subst a
      have same : as.map (put b x n) = as.map b := by
        apply List.map_congr_left
        intro y inTail
        exact ite_eq_right (by intro h; exact off (h ▸ inTail))
      rw [same,show put b x n x = n from ite_eq_left rfl]
      omega
    · have := ih rest ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      rw [show put b x n a = b a from ite_eq_right eq]
      omega

attribute [local irreducible] total

theorem balance_le (b : Book) (x : Address) : b x ≤ total b := by
  have := replace b x 0
  omega

theorem total_mono {a b : Book} (le : ∀ x, a x ≤ b x) : total a ≤ total b := by
  unfold total
  generalize addresses.val = accounts
  induction accounts with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (le x) ih

/-- An initial sparse allocation can be bounded without enumerating the
    address space. Even duplicate rows only overestimate the actual total. -/
theorem total_lookup_le (rows : List (Address × Nat)) :
    total (fun a => (rows.lookup a).getD 0) ≤ (rows.map Prod.snd).sum := by
  induction rows with
  | nil =>
    unfold total
    change ((addresses.val.map (fun _ => 0 : Book)).sum ≤ 0)
    generalize addresses.val = as
    induction as <;> simp_all
  | cons pair tail ih =>
    obtain ⟨x,n⟩ := pair
    have eq : (fun a => (((x,n)::tail).lookup a).getD 0) =
        put (fun a => (tail.lookup a).getD 0) x n := by
      funext a
      by_cases h : a = x
      · simp [h,put]
      · simp [List.lookup_cons,show (a == x) = false by simpa using h,put,h]
    rw [eq,List.map_cons,List.sum_cons]
    have := replace (fun a => (tail.lookup a).getD 0) x n
    dsimp only
    omega

variable {src dst : Address} {v : Nat} {l : Ledger Accounts}

theorem transfer (paid : v ≤ l.balance src) (dst : Address) :
    total (l.transfer src dst v).balance = total l.balance ∧
      v ≤ (l.transfer src dst v).balance dst := by
  unfold Ledger.transfer
  split
  · next skip =>
    exact ⟨rfl,by rcases skip with rfl | rfl; exact Nat.zero_le _; exact paid⟩
  next diff =>
    have ne : src ≠ dst := fun e => diff (.inr e)
    let plus := put l.balance dst (l.balance dst + v)
    change total (put plus src (l.balance src - v)) = total l.balance ∧
      v ≤ put plus src (l.balance src - v) dst
    have h := replace plus src (l.balance src - v)
    rw [show plus src = l.balance src from ite_eq_right ne] at h
    have q : total plus + l.balance dst = total l.balance + (l.balance dst + v) :=
      replace l.balance dst _
    exact ⟨by omega,by simp [put,plus,Ne.symm ne]⟩

variable {j k : State} {f g : Frame} {p q : Process} {t : Call} {o : Outcome}

private theorem entry (move : step p = .enter t) :
    total t.entry.ledger.balance = total p.journal.ledger.balance ∧
      t.msg.transfer ≤ t.entry.ledger.balance t.msg.target := by
  have e := entered (entered_step move)
  unfold Ticket.entry
  rw [e.touch,e.owner]
  exact transfer e.funds _

private theorem returned (move : step p = .enter t) (o : Outcome)
    (child : total o.pending.ledger.balance = total t.entry.ledger.balance) :
    total (resume t o).journal.ledger.balance = total p.journal.ledger.balance := by
  change total (o.finish t.suspended.journal).ledger.balance = _
  unfold Attempt.finish
  split
  · exact child.trans (entry move).1
  · rw [(entered (entered_step move)).touch]; rfl

/-- Every successful or reverted invocation preserves the sum of balances
    *after* the value transfer. No assumption about child targets or CALL type. -/
theorem conserved (ran : run j f = some o) :
    total o.pending.ledger.balance = total j.ledger.balance := by
  have tree := (watchRun (protect := fun _ _ _ => True) (by intros; trivial) rfl ran).2.1
  suffices aux : ∀ {s : State} {p : Process} {o : Outcome},
      Watched (fun _ _ _ => True) s p o →
      total p.journal.ledger.balance = total s.ledger.balance →
      total o.pending.ledger.balance = total s.ledger.balance from aux tree rfl
  intro s p o tree
  induction tree with
  | next move _ ih => rw [(localEffects move).balance] at ih; exact ih
  | halt => intro h; simp only [close]; split <;> first | exact h | rfl
  | enter move _ _ _ _ child rest =>
    exact fun h => rest ((returned move _ (child rfl)).trans h)

private theorem reached {root} (path : Coverage.Reached root p) :
    total p.journal.ledger.balance = total root.journal.ledger.balance := by
  induction path with
  | start => rfl
  | next _ move ih => rw [(localEffects move).balance,ih]
  | returned _ move ran ih => exact (returned move _ (conserved ran)).trans ih

theorem descendant (node : Coverage.Descendant j f k g) :
    total k.ledger.balance = total j.ledger.balance := by
  induction node with
  | root => rfl
  | enter _ path move ih => exact (entry move).1.trans ((reached path).trans ih)

/-- Scan at legal instruction boundaries. A byte 0xf4 in PUSH data is fine.
    A DELEGATECALL to the current code can inherit a value already spent. -/
def noDelegate : Bytes → Bool := Coverage.scan (fun op => op != 0xf4) 0

theorem of_plan {sender l plan} (dep : Bundle.Deployed sender l plan j)
    (empty : ∀ a, l.code a = []) (checked : plan.all (fun d => noDelegate d.image) = true) :
    ∀ a, noDelegate (j.ledger.code a) = true := by
  intro a
  by_cases mem : a ∈ Bundle.sites plan
  · obtain ⟨d,inPlan,rfl⟩ := List.mem_map.mp mem
    rw [dep.installed d inPlan]
    exact List.all_eq_true.mp checked _ inPlan
  · rw [(dep.outside a mem).1,empty]; rfl

theorem noDelegate.normal (safe : noDelegate (j.ledger.code f.codeAt) = true)
    (path : Coverage.Reached (start j f) p) (move : step p = .enter t) :
    t.msg.kind ≠ .delegateCall := by
  have op := Coverage.current (path.covered (allowed:= fun n => n != 0xf4) safe rfl) rfl
  rw [show j.ledger.code f.codeAt = image p from path.same.symm] at op
  have parsed := (entered (entered_step move)).opcode
  unfold parse at parsed
  unfold image at op
  split at parsed <;> try contradiction
  · rw [← Parsed.call.inj parsed]; exact nofun
  · simp_all only [bne_self_eq_false,Bool.false_eq_true]
  · rw [← Parsed.call.inj parsed]; exact nofun

private theorem paidChild (move : step p = .enter t) (normal : t.msg.kind ≠ .delegateCall) :
    t.child.codeAt = t.child.owner ∧ t.child.value ≤ t.entry.ledger.balance t.child.owner := by
  have dispatch := (entered (entered_step move)).dispatch
  have funds := (entry move).2
  unfold Message.transfer at funds
  cases h : t.msg.kind <;> rw [h] at dispatch funds <;> try contradiction
  · simp only [Frame.child] at dispatch
    split at dispatch <;> try contradiction
    rw [← Option.some.inj dispatch]; exact ⟨rfl,funds⟩
  · rw [← Option.some.inj dispatch]; exact ⟨rfl,Nat.zero_le _⟩

theorem credited (safe : ∀ a, noDelegate (j.ledger.code a) = true)
    (root : f.value ≤ j.ledger.balance f.owner) (node : Coverage.Descendant j f k g) :
    g.value ≤ k.ledger.balance g.owner := by
  cases node with
  | root => exact root
  | enter before path move =>
    exact (paidChild move (noDelegate.normal (by rw [before.images]; exact safe _) path move)).2

/-- A direct transaction cannot delegate the storage of a non-delegating
    owner, even through a chain of untrusted peers. Only the image at the
    selected owner matters. -/
theorem creditedAt (direct : f.codeAt = f.owner)
    (root : f.value ≤ j.ledger.balance f.owner) (node : Coverage.Descendant j f k g)
    (safe : noDelegate (j.ledger.code g.owner) = true) :
    g.codeAt = g.owner ∧ g.value ≤ k.ledger.balance g.owner := by
  induction node with
  | root => exact ⟨direct,root⟩
  | @enter s h p t before path move ih =>
    apply paidChild move
    intro delegated
    have own : t.child.owner = h.owner :=
      (delegation (entered_step move) delegated).1.trans path.owner
    rw [own] at safe
    exact noDelegate.normal (by rw [before.images,(ih safe).1]; exact safe) path move delegated

def debit (i : Request) := i.limit * i.fee.getD 0

private theorem charged (b : Book) (x : Address) (cost value : Nat)
    (enough : cost + value ≤ b x) :
    total (put b x (b x - cost)) + cost = total b ∧
     value ≤ put b x (b x - cost) x := by
  have h := replace b x (b x - cost)
  rw [show put b x (b x - cost) x = b x - cost from ite_eq_left rfl]
  omega

private theorem preflight {i : Request} (pay : i.payable j) :
    total (i.before j).ledger.balance + debit i = total j.ledger.balance ∧
    i.frame.value ≤ (i.before j).ledger.balance i.frame.sender := by
  have same : (i.enter j).ledger.balance = j.ledger.balance := by
    unfold Invocation.enter; split <;> rfl
  unfold Request.payable at pay
  simp only [Request.before,same,debit]
  cases fee : i.fee <;> rw [fee] at pay
  · simp only [Option.getD_none,Nat.mul_zero,Nat.add_zero]
    exact ⟨trivial,pay.1⟩
  · rename_i price
    have funds : i.limit * price + i.frame.value ≤ j.ledger.balance i.frame.sender :=
      pay.2.2.2.2.2.2.2.2.2
    have eq : (fun a => if a = i.frame.sender then j.ledger.balance a - i.limit * price
        else j.ledger.balance a) = put j.ledger.balance i.frame.sender
        (j.ledger.balance i.frame.sender - i.limit * price) := by
      funext a
      by_cases h : a = i.frame.sender <;> simp [h,put]
    simp only [eq,↓reduceIte]
    simpa only [put,↓reduceIte,Option.getD_some] using charged _ _ _ _ funds

theorem opening {i : Request} (pay : i.payable j) :
    total (i.credit j).ledger.balance + debit i = total j.ledger.balance ∧
      i.frame.value ≤ (i.credit j).ledger.balance i.frame.owner := by
  obtain ⟨charged,ok⟩ := preflight pay
  obtain ⟨eq,funded⟩ := transfer (l := (i.before j).ledger) ok i.frame.owner
  exact ⟨(congrArg (· + debit i) eq).trans charged,funded⟩

/-- A checked adapter can also use settlement when execution preserves
    balances but changes the code map, as in a successful CREATE. -/
theorem settlementOfTotal {i : Request} (pay : i.payable j)
    (accounted : total o.pending.ledger.balance = total (i.credit j).ledger.balance) :
    total (i.settle j o).ledger.balance ≤ total j.ledger.balance := by
  let post := if i.keep then o.finish (i.before j) else i.before j
  have after : total post.ledger.balance + debit i = total j.ledger.balance := by
    unfold post Attempt.finish
    split
    · split
      · rw [accounted]
        exact (opening pay).1
      · exact (preflight pay).1
    · exact (preflight pay).1
  cases fee : i.fee with
  | none =>
    have same : (i.settle j o).ledger.balance = post.ledger.balance := by
      simp only [Request.settle,fee]; rfl
    rw [same]; omega
  | some price =>
    let rebate := (i.limit - i.used o post) * price
    have bounded : rebate ≤ debit i := by
      rw [show debit i = i.limit * price by simp [debit,fee]]
      exact Nat.mul_le_mul_right price (Nat.sub_le _ _)
    have same : (i.settle j o).ledger.balance = put post.ledger.balance i.frame.sender
        (post.ledger.balance i.frame.sender + rebate) := by
      simp only [Request.settle,fee]
      funext a
      by_cases h : a = i.frame.sender <;> simp [h,put,post,rebate]
    rw [same]
    have := replace post.ledger.balance i.frame.sender (post.ledger.balance i.frame.sender + rebate)
    omega

theorem settlement {i : Request} (pay : i.payable j)
    (ran : run (i.credit j) i.frame = some o) :
    total (i.settle j o).ledger.balance ≤ total j.ledger.balance :=
  settlementOfTotal pay (conserved ran)

/-- Even with delegation, settlement cannot mint ETH, and an entry into
    *any* frame (including one that later reverts) is bounded by the initial
    supply. The value guarantee here concerns top-level entries only. -/
theorem journal {xs : List Request} {qs : List RecordedCall}
    (played : driveJournal j xs = some (qs,k)) :
    total k.ledger.balance ≤ total j.ledger.balance ∧
    ∀ q ∈ qs, q.entry.ledger.code = j.ledger.code ∧
      q.frame.value ≤ q.entry.ledger.balance q.frame.owner ∧
      total q.entry.ledger.balance ≤ total j.ledger.balance := by
  induction xs generalizing j qs with
  | nil =>
    simp only [driveJournal,Option.some.injEq,Prod.mk.injEq] at played
    obtain ⟨rfl,rfl⟩ := played
    exact ⟨Nat.le_refl _,by simp⟩
  | cons i rest ih =>
    simp only [driveJournal,bind,Option.bind,pure,Pure.pure] at played
    split at played
    · contradiction
    next ok =>
      have pay := Classical.byContradiction ok
      split at played
      · contradiction
      next o ran =>
        dsimp only at played
        split at played
        · contradiction
        next result tail =>
          obtain ⟨_,_⟩ := result
          cases played
          obtain ⟨last,later⟩ := ih tail
          have paid := settlement pay ran
          refine ⟨Nat.le_trans last paid,?_⟩
          intro q mem
          rcases List.mem_cons.mp mem with rfl|mem
          · obtain ⟨bound,cover⟩ := opening pay
            exact ⟨i.images j,cover,Nat.le.intro bound⟩
          · obtain ⟨code,cover,bound⟩ := later q mem
            exact ⟨code.trans (Request.installed ran),cover,Nat.le_trans bound paid⟩

/-- Every frame is covered by the same initial checks. Self-calls with
    value still require the caller to have sufficient funds. -/
theorem history {xs : List Request} {qs : List RecordedCall}
    (small : total j.ledger.balance < EVM.modulus)
    (safe : ∀ a, noDelegate (j.ledger.code a) = true)
    (played : driveJournal j xs = some (qs,k)) :
    total k.ledger.balance ≤ total j.ledger.balance ∧
    ∀ q ∈ qs, ∀ ⦃s f⦄, Coverage.Descendant q.entry q.frame s f →
      f.value ≤ s.ledger.balance f.owner ∧ s.ledger.balance f.owner < EVM.modulus := by
  obtain ⟨last,frames⟩ := journal played
  refine ⟨last,?_⟩
  intro q mem s f node
  obtain ⟨code,paid,bound⟩ := frames q mem
  refine ⟨credited (by rw [code]; exact safe) paid node,?_⟩
  apply Nat.lt_of_le_of_lt (balance_le _ _)
  rw [descendant node]
  exact Nat.lt_of_le_of_lt bound small

end Hence.IR.Auto.ServiceReplay.Funds
