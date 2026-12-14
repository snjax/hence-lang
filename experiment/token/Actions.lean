import token.Ledger

namespace Fixed
open ERC20
set_option maxHeartbeats 2000000

-- Normalized intermediate form. The equivalence with the user-facing
-- equations and the invariant is proved in Certified.lean.
def Action (e : Env) (b b' : Book) : Request → Prop
  | .invalid => False
  | .approve s n => e.static = false ∧ balances b' = balances b ∧
      approve (allowances b) (allowances b') ⟨e.caller⟩ ⟨s⟩ n
  | .transfer d n => e.static = false ∧ allowances b' = allowances b ∧
      transfer (balances b) (balances b') ⟨e.caller⟩ ⟨d⟩ n
  | .transferFrom s d n => e.static = false ∧
      transferFrom (balances b) (balances b') (allowances b) (allowances b') ⟨s⟩ ⟨d⟩ ⟨e.caller⟩ n
  | _ => b' = b

def Enabled (e : Env) (b : Book) : Request → Prop
  | .invalid => False
  | .approve s _ => e.static = false ∧ e.caller ≠ 0 ∧ s ≠ 0
  | .transfer d n => e.static = false ∧ e.caller ≠ 0 ∧ d ≠ 0 ∧ n ≤ bal b e.caller
  | .transferFrom s d n => e.static = false ∧ s ≠ 0 ∧ d ≠ 0 ∧ n ≤ bal b s ∧
      e.caller ≠ 0 ∧ n ≤ allow b s e.caller
  | _ => True

def updates (e : Env) (b : Book) : Request → Writes
  | .approve s n => [(.allowance e.caller s,n)]
  | .transfer d n => deltasOf b e.caller d n
  | .transferFrom s d n => spendWrites b s e.caller n ++ deltasOf b s d n
  | _ => []

def Reply.success : Reply → Prop
  | .ok _ _ _ => True
  | _ => False

theorem successful (e : Env) (b : Book) (q : Request) :
    (spec e b q).success ↔ Enabled e b q := by
  cases q <;> simp only [Enabled,spec,payment] <;> try rfl
  all_goals grind [Reply.success]

theorem successful_updates (e : Env) (b : Book) (q : Request) (ok : (spec e b q).success) :
    (spec e b q).changes = updates e b q := by
  cases q <;> simp only [spec,payment] at ok ⊢ <;> try rfl
  all_goals grind [Reply.success,Reply.changes,updates]

theorem ext_book {b b' : Book} (hb : balances b = balances b')
    (ha : allowances b = allowances b') : b = b' := by
  funext i
  cases i with
  | balance x => exact congrFun hb ⟨x⟩
  | allowance x y => exact congrFun (congrFun ha ⟨x⟩) ⟨y⟩

theorem unique_move {b b' b'' : Balances} {s d : Account} {n : Nat}
    (h : transfer b b' s d n) (g : transfer b b'' s d n) : b' = b'' := by
  funext i
  exact Nat.add_right_cancel ((((Delta.pair ..).mp h.2.2).2 i).trans
    (((Delta.pair ..).mp g.2.2).2 i).symm)

theorem unique_approval {a a' a'' : Allowances} {o s : Account} {n : Nat}
    (h : approve a a' o s n) (g : approve a a'' o s n) : a' = a'' := by
  funext i j
  exact (h.2.2 i j).trans (g.2.2 i j).symm

variable {e : Env} {u : List Nat} {b b' b'' : Book} {q : Request} {s d c n : Nat}

theorem unique_action (h : Action e b b' q) (g : Action e b b'' q) : b' = b'' := by
  cases q <;> simp only [Action] at h g <;> try exact h.trans g.symm
  · exact ext_book (h.2.1.trans g.2.1.symm) (unique_approval h.2.2 g.2.2)
  · exact ext_book (unique_move h.2.2 g.2.2) (h.2.1.trans g.2.1.symm)
  · refine ext_book (unique_move h.2.1 g.2.1) ?_
    have h' := h.2.2
    have g' := g.2.2
    split at h'
    · rename_i test
      rw [ite_eq_left test] at g'
      exact h'.trans g'.symm
    · rename_i test
      rw [ite_eq_right test] at g'
      exact unique_approval h'.2 g'.2

theorem action_enabled (w : Well u b) (a : Action e b b' q) : Enabled e b q := by
  cases q <;> simp only [Action,Enabled] at a ⊢ <;> try trivial
  · exact ⟨a.1,fun h => a.2.2.1 (by simp [h,zero]),fun h => a.2.2.2.1 (by simp [h,zero])⟩
  · have tx := a.2.2
    exact ⟨a.1,fun h => tx.1 (by simp [h,zero]),fun h => tx.2.1 (by simp [h,zero]),
      ((Delta.pair ..).mp tx.2.2).1⟩
  · rename_i s d n
    have tx := a.2.1
    refine ⟨a.1,fun h => tx.1 (by simp [h,zero]),fun h => tx.2.1 (by simp [h,zero]),
      ((Delta.pair ..).mp tx.2.2).1,?_⟩
    have al := a.2.2
    split at al
    · rename_i inf
      change allow b s e.caller = unlimited at inf
      have bn : n ≤ bal b s := ((Delta.pair ..).mp tx.2.2).1
      have capped : bal b s ≤ supply := by
        by_cases hs : s ∈ u
        · rw [← w.total]; exact one_le b hs
        · have hz : bal b s = 0 := w.outside (.balance s) hs
          omega
      have cap : supply ≤ unlimited := by decide
      have pos : 0 < unlimited := by decide
      constructor
      · intro hz
        have := w.zeroAllow s e.caller (.inr hz)
        omega
      · omega
    · exact ⟨fun h => al.2.2.1 (by simp [h,zero]),al.1⟩

theorem moved (b : Book) (hs : s ≠ 0) (hd : d ≠ 0) (hn : n ≤ bal b s) :
    transfer (balances b) (balances (commit id b (deltasOf b s d n))) ⟨s⟩ ⟨d⟩ n := by
  refine ⟨by simp [zero,hs],by simp [zero,hd],(Delta.pair ..).mpr ⟨hn,?_⟩⟩
  rintro ⟨i⟩
  unfold deltasOf
  split <;> simp [balances,bal,commit,put] <;> unfold bal at hn <;> grind

theorem same_allow (b : Book) (s d n : Nat) :
    allowances (commit id b (deltasOf b s d n)) = allowances b := by
  funext i j
  unfold deltasOf
  split <;> simp [allowances,allow,commit,put]

theorem funded (b : Book) (s d n c : Nat) :
    balances (commit id b (spendWrites b s c n ++ deltasOf b s d n)) =
      balances (commit id b (deltasOf b s d n)) := by
  funext i
  unfold deltasOf spendWrites
  split <;> split <;> simp [balances,bal,commit,put]

theorem spent (b : Book) (s d n c : Nat) :
    allowances (commit id b (spendWrites b s c n ++ deltasOf b s d n)) =
    if allow b s c = unlimited then allowances b
    else approved (allowances b) ⟨s⟩ ⟨c⟩ (allow b s c - n) := by
  funext i j
  rcases i with ⟨i⟩
  rcases j with ⟨j⟩
  by_cases inf : allow b s c = unlimited
  · simp [inf,spendWrites,same_allow]
  rw [ite_eq_right inf]
  unfold deltasOf spendWrites
  split <;> split <;> simp [commit,allowances,allow,put,approved] <;> grind

theorem witness (en : Enabled e b q) : Action e b (commit id b (updates e b q)) q := by
  cases q <;> simp only [Enabled,Action,updates] at en ⊢ <;> try rfl
  · refine ⟨en.1,?_,by simp [zero,en.2.1],by simp [zero,en.2.2],?_⟩
    · funext i; simp [balances,bal,commit,put]
    · rintro ⟨i⟩ ⟨j⟩; simp [allowances,allow,commit,put]
  · exact ⟨en.1,same_allow ..,moved _ en.2.1 en.2.2.1 en.2.2.2⟩
  · rename_i s d n
    obtain ⟨ns,hs,hd,hb,hc,ha⟩ := en
    refine ⟨ns,?_,?_⟩
    · rw [funded]; exact moved b hs hd hb
    · rw [spent]
      change (if allow b s e.caller = unlimited then _ else _)
      split
      · simp_all
      · rename_i nf
        exact ⟨ha,approve_exact _ _ _ _ (by simp [zero,hs]) (by simp [zero,hc])⟩

theorem action_iff (w : Well u b) :
    (spec e b q).success ∧ (spec e b q).next b = b' ↔ Action e b b' q := by
  constructor
  · rintro ⟨ok,rfl⟩
    rw [Reply.next,successful_updates e b q ok]
    exact witness ((successful ..).mp ok)
  · intro a
    have en := action_enabled w a
    have ok := (successful ..).mpr en
    refine ⟨ok,?_⟩
    rw [Reply.next,successful_updates e b q ok]
    exact unique_action (witness en) a

end Fixed
