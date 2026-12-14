import dispatch.Instances

/- Unique classification is phrased without find?, bytecode offsets of
   individual methods, or any assumption that the slot function is injective. -/
namespace Dispatch

def uniqueMethod (ms : List Method) (d : Input) : Prop :=
  ∃ m ∈ ms, d.sig = m.sel ∧ valid d m = true ∧
    ∀ n ∈ ms, d.sig = n.sel → n = m

def classified (p : Plan) (d : Input) : Prop :=
  (p.recv.isSome = true ∧ d.size = 0) ∨ uniqueMethod p.ms d

theorem sameMethod {ms : List Method} (h : (ms.map Method.sel).Nodup)
    {a b : Method} (ha : a ∈ ms) (hb : b ∈ ms) (eq : a.sel = b.sel) : a = b := by
  induction ms with
  | nil => cases ha
  | cons m ms ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · rfl
      · exact False.elim (h.1 (eq.symm ▸ List.mem_map_of_mem (f := Method.sel) hbTail))
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact False.elim (h.1 (eq ▸ List.mem_map_of_mem (f := Method.sel) haTail))
      · exact ih h.2 haTail hbTail

theorem unique_of_match {ms : List Method} (h : (ms.map Method.sel).Nodup)
    {d : Input} {m : Method} (hm : m ∈ ms) (hs : d.sig = m.sel)
    (ok : valid d m = true) : uniqueMethod ms d :=
  ⟨m,hm,hs,ok, fun _ hn he => sameMethod h hn hm (he.symm.trans hs)⟩

theorem reject_iff {im : Image} {p : Plan} (cert : Certified im p) (d : Input) :
    run im d 4 0 [] = .revert ↔ ¬classified p d := by
  constructor
  · intro abort
    rw [correct cert] at abort
    have failed : bySelector p.ms d = .revert ∧ ¬(p.recv.isSome = true ∧ d.size = 0) := by
      cases hr : p.recv with
      | none => simpa [spec,hr] using abort
      | some pc =>
        by_cases hz : d.size = 0
        · simp [spec,hr,hz] at abort
        · simpa [spec,hr,hz] using abort
    intro hc
    obtain ⟨m,hm,hs,ok,only⟩ := hc.resolve_left failed.2
    have hf := failed.1
    unfold bySelector at hf
    cases he : p.ms.find? (fun n => d.sig == n.sel) with
    | none =>
      have hh := List.find?_eq_none.mp he m hm
      simp [hs] at hh
    | some n =>
      have hs' : (d.sig == n.sel) = true :=
        List.find?_some (p := fun x : Method => d.sig == x.sel) he
      have heq := only n (List.mem_of_find?_eq_some he) (eq_of_beq hs')
      subst n
      simp [he,ok] at hf
  · intro h
    apply reject cert
    · intro m hm
      by_cases hs : d.sig = m.sel
      · right
        cases hv : valid d m with
        | false => rfl
        | true => exact False.elim (h (.inr (unique_of_match cert.unique hm hs hv)))
      · exact .inl hs
    · cases hr : p.recv with
      | none => exact .inl rfl
      | some pc => exact .inr fun hz => h (.inl ⟨by simp [hr],hz⟩)

#print axioms reject_iff

theorem erc20.reverted (bs : List UInt8) (value : Nat) :
    run erc20.im (calldata bs value) 4 0 [] = .revert ↔
    ¬classified erc20.plan (calldata bs value) :=
  reject_iff erc20.certified _
#print axioms erc20.reverted

theorem erc20_empty.reverted (bs : List UInt8) (value : Nat) :
    run erc20_empty.im (calldata bs value) 4 0 [] = .revert ↔
    ¬classified erc20_empty.plan (calldata bs value) :=
  reject_iff erc20_empty.certified _
#print axioms erc20_empty.reverted

theorem uniswap.reverted (bs : List UInt8) (value : Nat) :
    run uniswap.im (calldata bs value) 4 0 [] = .revert ↔
    ¬classified uniswap.plan (calldata bs value) :=
  reject_iff uniswap.certified _
#print axioms uniswap.reverted

theorem curve.reverted (bs : List UInt8) (value : Nat) :
    run curve.im (calldata bs value) 4 0 [] = .revert ↔
    ¬classified curve.plan (calldata bs value) :=
  reject_iff curve.certified _
#print axioms curve.reverted
end Dispatch
