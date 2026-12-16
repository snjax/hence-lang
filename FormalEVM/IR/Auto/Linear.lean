import FormalEVM.IR.Auto.Routing
import FormalEVM.IR.Auto.Steps

namespace FormalEVM.IR.Auto
open EVM Region StaticABI

/-- Short tables share the handler certificate with the bucket dispatcher.
    Selectors ending in zero always have an explicit length test. -/
def gateOK (c : Bytes) (m : Bucket.Method) (n bad : Nat) :=
  if m.tag % 256 = 0 then
    Region.gate c m.pc n bad && decide ((c[m.pc+11]?.getD 0).toNat = 0x50)
  else Bucket.gate c m.pc n bad

def bodyPC (m : Bucket.Method) (n : Nat) :=
  if m.tag % 256 = 0 then m.pc+12 else Bucket.body m.pc n

structure GuardedArms (α : Type) (d : DSL.Contract) (c : Bytes) where
  rows : List α
  entry : α → Bucket.Method
  method : α → DSL.Method
  fail : Nat
  reject : Region.reject c fail = true
  gates : ∀ k, gateOK c (entry k) (size (method k)) fail = true
  unique : ∀ k j, (entry k).tag = (entry j).tag → k = j
  selectors : ∀ k, methodID (method k).toSignature.canonical = (entry k).tag
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)

structure Linear (α : Type) (d : DSL.Contract) (c : Bytes) extends GuardedArms α d c where
  header : Region.header c = true
  checked : Region.dispatch (fun k => (entry k).tag) (fun k => (entry k).pc) c fail 5 rows = true
  bounded : rows.length ≤ 8

/-- Uniqueness requires one lookup per key. The generator need not
    produce a separate Lean subgoal for each pair of keys. -/
theorem uniqueTags {α : Type} (entry : α → Bucket.Method) (rows : List α)
    (find : ∀ k, lookup (fun a => (entry a).tag) (entry k).tag rows = some k) :
    ∀ k j, (entry k).tag = (entry j).tag → k = j := by
  intro k j h
  have a := find k
  rw [h,find j] at a
  exact (Option.some.inj a).symm

private theorem guarded {c : Bytes} {i : Input} {n bad : Nat} {m : Bucket.Method}
    (ok : gateOK c m n bad = true) (reject : Region.reject c bad = true)
    (hit : sig i = m.tag) : ∃ g ≤ 29, Path c i ⟨m.pc,[sig i],[]⟩ g
      ⟨if allowed n i then bodyPC m n else bad,if allowed n i then [] else
        (if m.tag % 256 = 0 then [sig i] else []),[]⟩ := by
  by_cases z : m.tag % 256 = 0
  · simp only [gateOK,bodyPC,z,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    have h := Region.guard (x := sig i) (i := i) ok.1 reject
    by_cases a : allowed n i
    · simp only [a,↓reduceIte] at h ⊢
      refine ⟨29,by decide,h.trans (extra := 2) ?_⟩
      refine .cons (g := 2) ?_ (by simp) (.refl _)
      simp only [step,ok.2]
    · exact ⟨27,by decide,by simpa [a] using h⟩
  · simp only [gateOK,bodyPC,z,↓reduceIte,ite_self] at ok ⊢
    exact ⟨_,by unfold Bucket.gateCost; split <;> decide,
      Bucket.guarded ok reject (Compact.fullSelector (hit ▸ z))⟩

private theorem fee {α : Type} (tag : α → Nat) (x : Nat) (ms : List α) :
    charge tag x ms ≤ 22 * ms.length := by
  induction ms with
  | nil => simp [charge]
  | cons m ms ih => rw [charge,List.length_cons]; split <;> omega

theorem GuardedArms.routePost {α d c l} (post : Postcondition) (r : GuardedArms α d c)
    (first : ∀ i, ∃ g ≤ 206, Path c i {} g
      ⟨((lookup (fun k => (r.entry k).tag) (sig i) r.rows).map (fun k => (r.entry k).pc)).getD
        r.fail,[sig i],[]⟩)
    (handlers : ∀ k, Handles d c l post (r.method k) (bodyPC (r.entry k) (size (r.method k))) (fun _ => []))
    (types : ∀ k, RejectsDirty c (r.method k) (bodyPC (r.entry k) (size (r.method k))) false) :
    Auto.Routed d l c post := by
  intro i e s env good
  let tag := fun k => (r.entry k).tag
  obtain ⟨_,bound,p⟩ := first i
  cases chosen : lookup tag (sig i) r.rows with
  | none =>
    rw [chosen] at p
    have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure p) bound
    refine .inl ⟨?_,q.abort r.reject (by simp) (by decide)⟩
    intro m mem h
    rw [r.methods] at mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have eq : sig i = tag k := h.1.trans (r.selectors k)
    simp only [lookup,List.find?_eq_none] at chosen
    simpa [eq] using chosen k hk
  | some k =>
    rw [chosen] at p
    have eq : sig i = (r.entry k).tag :=
      of_decide_eq_true (List.find?_some (p := fun u => decide (sig i = tag u)) chosen)
    obtain ⟨g,cap,gate⟩ := guarded (r.gates k) r.reject eq
    have q : Reached c i e s 235 _ s := Reached.start (Storage.Path.ofPure (p.trans gate)) (by omega)
    have only : ∀ m ∈ d.methods, Decodes m i → r.method k = m := by
      intro m mem h
      rw [r.methods] at mem
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      rw [r.unique k j (eq.symm.trans (h.1.trans (r.selectors j)))]
    by_cases ok : allowed (size (r.method k)) i
    · simp only [ok,↓reduceIte] at q
      by_cases typed : (r.method k).toSignature.accepts (StaticABI.args (r.method k) i) = true
      case neg =>
        refine .inl ⟨?_,?_⟩
        · intro m mem h
          cases only m mem h
          exact typed h.2.2
        · exact types k i e s typed q
      have dec : Decodes (r.method k) i :=
        ⟨eq.trans (r.selectors k).symm, ok, typed⟩
      have h := handlers k i e s env good dec q
      refine .inr ⟨r.method k,?_,dec,only,h⟩
      rw [r.methods]
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some chosen)
    · simp only [ok,↓reduceIte] at q
      refine .inl ⟨?_,q.abort r.reject (by split <;> simp) (by decide)⟩
      intro m mem h
      cases only m mem h
      exact ok h.2.1

theorem GuardedArms.runtime {α d c l} (r : GuardedArms α d c)
    (first : ∀ i, ∃ g ≤ 206, Path c i {} g
      ⟨((lookup (fun k => (r.entry k).tag) (sig i) r.rows).map (fun k => (r.entry k).pc)).getD
        r.fail,[sig i],[]⟩)
    (handlers : ∀ k, Handler d c l (r.method k) (bodyPC (r.entry k) (size (r.method k))))
    (types : ∀ k, RejectsDirty c (r.method k) (bodyPC (r.entry k) (size (r.method k))) false) :
    Runtime d l c := by
  refine r.routePost (Named d l c) first ?_ types
  intro k
  exact Handles.named r.valid (r.names k) (handlers k)

theorem Linear.routePost {α d c l} (post : Postcondition) (r : Linear α d c)
    (handlers : ∀ k, Handles d c l post (r.method k) (bodyPC (r.entry k) (size (r.method k))) (fun _ => []))
    (types : ∀ k, RejectsDirty c (r.method k) (bodyPC (r.entry k) (size (r.method k))) false) :
    Auto.Routed d l c post := by
  refine r.toGuardedArms.routePost post ?_ handlers types
  intro i
  let tag := fun k => (r.entry k).tag
  refine ⟨_,?_,Region.start (i := i) tag (fun k => (r.entry k).pc) r.rows r.header r.checked⟩
  have := fee tag (sig i) r.rows
  have := r.bounded
  omega

theorem Linear.runtime {α d c l} (r : Linear α d c)
    (handlers : ∀ k, Handler d c l (r.method k) (bodyPC (r.entry k) (size (r.method k))))
    (types : ∀ k, RejectsDirty c (r.method k) (bodyPC (r.entry k) (size (r.method k))) false) :
    Runtime d l c := by
  refine r.routePost (Named d l c) ?_ types
  intro k
  exact Handles.named r.valid (r.names k) (handlers k)

end FormalEVM.IR.Auto
