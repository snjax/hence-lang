import token.Actions
namespace Fixed
open ERC20
set_option maxHeartbeats 2000000

variable {u : List Nat} {e : Env} {b b' : Book} {q : Request}

-- Only approval can introduce an arbitrary amount into persistent storage.
def Fits : Request → Prop
  | .approve _ n => n ≤ unlimited
  | _ => True

theorem load_bound (bs : List UInt8) (v off : Nat) :
    (Dispatch.calldata bs v).load off < 2^256 := by
  let f := fun (acc i : Nat) => acc*256 + (bs[off+i]?.getD 0).toNat
  have aux (i : Nat) : (List.range i).foldl f 0 < 256^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.pow_succ]
      have lt := (bs[off+i]?.getD 0).toNat_lt
      unfold f at *
      omega
  exact aux 32

theorem decode_fits (bs : List UInt8) (v : Nat) : Fits (decode (Dispatch.calldata bs v)) := by
  have h := load_bound bs v 36
  have a : (Dispatch.calldata bs v).load 36 ≤ unlimited := by unfold unlimited FixedToken.unlimited; omega
  unfold decode
  split
  · trivial
  · split
    · unfold parse
      split <;> first | exact a | trivial
    · trivial

theorem local_updates (cov : Covers u e.caller q) : Local u (updates e b q) := by
  cases q <;> simp only [updates,Covers] at cov ⊢
  all_goals try simp only [deltasOf,spendWrites]
  all_goals repeat' split
  all_goals simp [Local,used] <;> grind

theorem local_spec (b : Book) (cov : Covers u e.caller q) : Local u (spec e b q).changes := by
  by_cases h : (spec e b q).success
  · rw [successful_updates _ _ _ h]; exact local_updates cov
  cases eq : spec e b q <;> simp [eq,Reply.success,Reply.changes,Local] at *

theorem same_mass (u : List Nat) (eq : balances b' = balances b) : mass u b' = mass u b := by
  have hb : bal b' = bal b := by funext i; exact congrFun eq ⟨i⟩
  rw [mass,hb]; rfl

theorem move_zero {s d n : Nat} (hz : bal b 0 = 0)
    (tx : transfer (balances b) (balances b') ⟨s⟩ ⟨d⟩ n) : bal b' 0 = 0 := by
  have eq := ((Delta.pair ..).mp tx.2.2).2 zero
  rw [ite_eq_right (Ne.symm tx.1),ite_eq_right (Ne.symm tx.2.1)] at eq
  exact eq.trans hz

def Limits (a : Allowances) :=
  ∀ i j, a i j ≤ unlimited ∧ (i = zero ∨ j = zero → a i j = 0)

theorem limits (w : Well u b) : Limits (allowances b) := by
  rintro ⟨i⟩ ⟨j⟩
  exact ⟨w.bound _ _,fun h => w.zeroAllow i j (by simpa [zero] using h)⟩

theorem approval_limits {a a' : Allowances} {o s : Account} {n : Nat}
    (lim : Limits a) (ap : approve a a' o s n) (bd : n ≤ unlimited) : Limits a' := by
  intro i j
  rw [ap.2.2 i j]
  split
  · constructor
    all_goals grind [approve]
  · exact lim i j

theorem preserved (nd : u.Nodup) (w : Well u b) (cov : Covers u e.caller q) (fit : Fits q)
    (act : Action e b b' q) : Well u b' := by
  have out (i : Slot) (hi : ¬used u i) : b' i = 0 := by
    have eq := ((action_iff w).mpr act).2
    rw [← eq, Reply.next, frame id _ _ i, w.outside i hi]
    intro p hp h
    exact hi (h.symm ▸ local_spec b cov p hp)
  suffices prop : mass u b' = supply ∧ bal b' 0 = 0 ∧ Limits (allowances b') from
    ⟨prop.1,prop.2.1,fun o s => (prop.2.2 ⟨o⟩ ⟨s⟩).1,
     fun o s h => (prop.2.2 ⟨o⟩ ⟨s⟩).2 (by simpa [zero] using h),out⟩
  cases q <;> simp only [Action,Covers,Fits] at act cov fit
  all_goals try exact act.symm ▸ And.intro w.total ⟨w.zeroBal,limits w⟩
  · exact ⟨(same_mass u act.2.1).trans w.total, (congrFun act.2.1 zero).trans w.zeroBal,
      approval_limits (limits w) act.2.2 fit⟩
  · exact ⟨move_total nd cov.1 cov.2 w act.2.2, move_zero w.zeroBal act.2.2,
      act.2.1.symm ▸ limits w⟩
  · refine ⟨move_total nd cov.1 cov.2.1 w act.2.1,move_zero w.zeroBal act.2.1,?_⟩
    have g := act.2.2
    split at g
    · rw [g]; exact limits w
    · exact approval_limits (limits w) g.2 (Nat.le_trans (Nat.sub_le _ _) (w.bound _ _))

theorem next_well (nd : u.Nodup) (w : Well u b) (cov : Covers u e.caller q) (fit : Fits q) :
    Well u ((spec e b q).next b) := by
  by_cases ok : (spec e b q).success
  · exact preserved nd w cov fit ((action_iff w).mp ⟨ok,rfl⟩)
  cases eq : spec e b q <;> simp [eq, Reply.success] at ok <;> exact w

end Fixed
