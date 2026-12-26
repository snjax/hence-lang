import Hence.Core.Theory.Entries
import Hence.Core.Spec.Sum

/-!
Invariants and types in the words of the source, for the entries that belong to
the tables of a contract. A state has more places than these. `Beyond` says that
nothing happens there, and then `valid_here` replaces `Valid` by its reading.
-/
namespace Hence.Core.Spec

/-- For all numbers of these types, one after the other. -/
def Every : List Ty → (List Nat → Prop) → Prop
  | [], q => q []
  | ty :: tys, q => ∀ k, (match ty.bound with | some n => k < n | none => True) → Every tys fun ks => q (k :: ks)

theorem has_bound {ty : Ty} {k : Nat} : ty.has k = true ↔ (match ty.bound with | some n => k < n | none => True) := by
  unfold Ty.has; cases ty.bound <;> simp

theorem every_iff : ∀ {tys : List Ty} {q : List Nat → Prop}, Every tys q ↔ ∀ ks, keysFit tys ks → q ks
  | [], q => by
    refine ⟨fun h ks fit => ?_,fun h => h [] trivial⟩
    cases ks with
    | nil => exact h
    | cons => exact fit.elim
  | ty :: tys, q => by
    simp only [Every,every_iff]
    constructor
    · intro h ks fit
      cases ks with
      | nil => exact fit.elim
      | cons k ks => exact h k (has_bound.mp fit.1) ks fit.2
    · exact fun h k a ks b => h (k :: ks) ⟨has_bound.mpr a,b⟩

/-- The first `n` numbers. -/
def pad : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, ks => ks.headD 0 :: pad n ks.tail

theorem pad_fit : ∀ {tys : List Ty} {ks : List Nat}, keysFit tys ks → pad tys.length ks = ks
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: tys, k :: ks, h => by simp [pad,pad_fit h.2]

/-- What a line of the specification says about one state. -/
def Rule.Reads (s : State) : Rule → Prop
  | .holds e => e.Says s nobody []
  | .every tys e => Every tys fun ks => e.Says s nobody ks
  | .sum outer tys part total => Every outer fun ks => (total.Def s nobody ks ∧ Every tys fun k => part.Def s nobody (ks ++ k)) ∧
      Adds tys (fun k => part.val s nobody (ks ++ pad tys.length k)) (total.val s nobody ks)
  | .grows .. => True

theorem Rule.reads_iff {s : State} : ∀ {r : Rule}, r.Holds s ↔ r.Reads s
  | .holds e => Expr.true_says
  | .every tys e => by simp only [Rule.Holds,Rule.Reads,every_iff,Expr.true_says]
  | .sum outer tys part total => by
    simp only [Rule.Holds,Rule.Reads,every_iff]
    refine forall_congr' fun ks => imp_congr_right fun _ => ⟨?_,fun ⟨⟨d,p⟩,a⟩ => ?_⟩
    · rintro ⟨f,n,t,p,a⟩
      obtain ⟨d,rfl⟩ := (total.eval_val n).mp t
      exact ⟨⟨d,fun k fit => ((part.eval_val _).mp (p k fit)).1⟩,
        a.congr fun k fit => by rw [pad_fit fit]; exact (((part.eval_val _).mp (p k fit)).2).symm⟩
    · exact ⟨fun k => part.val s nobody (ks ++ k),_,(total.eval_val _).mpr ⟨d,rfl⟩,fun k fit => (part.eval_val _).mpr ⟨p k fit,rfl⟩,
        a.congr fun k fit => by rw [pad_fit fit]⟩
  | .grows .. => Iff.rfl

def Rule.Compares (s t : State) : Rule → Prop
  | .grows num den => (num.Def s nobody [] ∧ den.Def s nobody [] ∧ num.Def t nobody [] ∧ den.Def t nobody []) ∧
      num.val s nobody [] * den.val t nobody [] ≤ num.val t nobody [] * den.val s nobody []
  | .holds _ | .every .. | .sum .. => True

theorem Rule.compares_iff {s t : State} : ∀ {r : Rule}, r.Keeps s t ↔ r.Compares s t
  | .holds _ | .every .. | .sum .. => Iff.rfl
  | .grows num den => by
    simp only [Rule.Keeps,Rule.Compares,Expr.eval_val]
    constructor
    · rintro ⟨_,_,_,_,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩,h⟩; exact ⟨⟨a,b,c,d⟩,h⟩
    · rintro ⟨⟨a,b,c,d⟩,h⟩; exact ⟨_,_,_,_,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩,h⟩

/-- Every entry of these tables is of its type. -/
def Types (s : State) : List Table → Prop
  | [] => True
  | x :: ts => (match x.value.bound with | some n => Each x.keys.length fun ks => s x.name ks < n | none => True) ∧ Types s ts

def Rules (s : State) : List Invariant → Prop
  | [] => True
  | i :: is => i.rule.Reads s ∧ Rules s is

def Steps (s t : State) : List Invariant → Prop
  | [] => True
  | i :: is => i.rule.Compares s t ∧ Steps s t is

/-- What is known about the state between calls. -/
def Holds (p : Core.Spec) (s : State) : Prop := Types s p.tables ∧ Rules s p.invariants

theorem rules_iff {s : State} : ∀ {is : List Invariant}, Rules s is ↔ ∀ i ∈ is, i.rule.Holds s
  | [] => by simp [Rules]
  | i :: is => by simp [Rules,rules_iff,Rule.reads_iff]

theorem steps_iff {s t : State} : ∀ {is : List Invariant}, (∀ i ∈ is, i.rule.Keeps s t) ↔ Steps s t is
  | [] => by simp [Steps]
  | i :: is => by rw [List.forall_mem_cons,steps_iff,Rule.compares_iff]; exact Iff.rfl

theorem types_iff {s : State} : ∀ {ts : List Table}, Types s ts ↔
    ∀ x ∈ ts, ∀ ks, ks.length = x.keys.length → x.value.has (s x.name ks) = true
  | [] => by simp [Types]
  | x :: ts => by
    simp only [Types,types_iff,List.forall_mem_cons]
    refine and_congr_left fun _ => ?_
    simp only [Ty.has]
    cases x.value.bound <;> simp [each_iff]

/-- Values of a table under keys that it does not have are of its type too. This is so at the start and stays so. -/
def Tidy (ts : List Table) (s : State) : Prop :=
  ∀ x ∈ ts, ∀ ks, ks.length ≠ x.keys.length → x.value.has (s x.name ks) = true

theorem Valid.tidy {p : Core.Spec} {s : State} (h : Valid p s) : Tidy p.tables s := fun x m ks _ => h.1 x m ks

theorem tidy_empty {ts : List Table} (h : ts.all (fun x => x.value.has 0) = true) : Tidy ts .empty :=
  fun x m _ _ => List.all_eq_true.mp h x m

theorem valid_tidy {p : Core.Spec} {s : State} (tidy : Tidy p.tables s) : Valid p s ↔ Holds p s := by
  rw [Valid,Holds,rules_iff,types_iff]
  refine and_congr_left fun _ => ⟨fun h x m ks _ => h x m ks,fun h x m ks => ?_⟩
  by_cases len : ks.length = x.keys.length
  · exact h x m ks len
  · exact tidy x m ks len

theorem Beyond.tidy {ts : List Table} {s t : State} (names : (ts.map (·.name)).Nodup) (far : Beyond ts s t)
    (tidy : Tidy ts s) : Tidy ts t := by
  intro x m ks len
  rw [far x.name ks fun y my o => ?_]
  · exact tidy x m ks len
  · have : y = x := by
      clear far tidy len
      induction ts with
      | nil => cases m
      | cons z ts ih =>
        simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at names
        rcases List.mem_cons.mp m with a | a <;> rcases List.mem_cons.mp my with b | b
        · rw [a,b]
        · exact (names.1 y b (o.1.trans (congrArg _ a))).elim
        · exact (names.1 x a (o.1.symm.trans (congrArg _ b))).elim
        · exact ih names.2 a b
    exact len (this ▸ o.2)

/-- The state after a call satisfies the invariants if and only if its visible part does. -/
theorem valid_here {p : Core.Spec} {s t : State} (names : (p.tables.map (·.name)).Nodup) (far : Beyond p.tables s t)
    (tidy : Tidy p.tables s) : Valid p t ↔ Holds p t := valid_tidy (far.tidy names tidy)

theorem Beyond.trans {ts : List Table} {s t u : State} (a : Beyond ts s t) (b : Beyond ts t u) : Beyond ts s u :=
  fun T ks no => (b T ks no).trans (a T ks no)

theorem Beyond.refl (ts : List Table) (s : State) : Beyond ts s s := fun _ _ _ => rfl

end Hence.Core.Spec
