import FormalEVM.IR.Checked.Update.Refinement

/-! A checked Nat decoded via int128 has two obligations. The ABI word
    must be canonical and the mathematical integer must be a Nat. -/
namespace FormalEVM.IR.Checked.Update
open DSL hiding Update
open DSL.Fixed
open DSL.Checked (Update)

def kinds (s : Update) := (List.range s.names.length).map fun i =>
  if s.signed.contains i then Atom.int128 else Atom.uint

private theorem flatten (ks : List Atom) :
    (ks.map Field.scalar).flatMap Field.layout = ks := by
  induction ks with
  | nil => rfl
  | cons a as ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl

theorem layout (s : Update) : s.signature.layout = kinds s := by
  unfold kinds
  rw [← flatten (ks := List.map _ _),List.map_map]
  rfl

@[simp] theorem headerSize (s : Update) : s.signature.size = 4 + 32*s.names.length := by
  simp [Header.size,layout,kinds]

private theorem accepts_of_words {ks : List Atom} {args : List Nat} (len : ks.length = args.length)
    (check : ∀ (i : Nat) (k : Atom) (n : Nat), ks[i]? = some k → args[i]? = some n → k.accepts n = true) :
    Fixed.accepts ks args = true := by
  induction ks generalizing args with
  | nil => cases args with
    | nil => rfl
    | cons => simp at len
  | cons k ks ih =>
    cases args with
    | nil => simp at len
    | cons n ns =>
      rw [Fixed.accepts,Bool.and_eq_true]
      exact ⟨check 0 k n rfl rfl,ih (by simpa using len) fun i => check (i+1)⟩

def Nonnegative (s : Update) (args : List Nat) :=
  ∀ k ∈ s.signed, let n := args[k]?.getD 0
                 Fixed.index (Fixed.signed n) (2^127) = some n

theorem accepts_iff {s : Update} {args : List Nat}
    (count : args.length = s.names.length) (words : Words args) :
    s.accepts args ↔ s.signature.accepts args ∧ Nonnegative s args := by
  simp only [DSL.Checked.Update.accepts,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro valid
    refine ⟨?_,fun k mem => (DSL.Checked.Update.index_iff _ |>.mp (valid k mem)).2⟩
    rw [Header.accepts,layout,kinds]
    apply accepts_of_words (by simp [count])
    intro i k n h get
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [count] at lt
    rw [List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.some.injEq] at h
    subst k
    split
    next yes =>
      have small := valid i (List.contains_iff_mem.mp yes)
      rw [get] at small
      exact (DSL.Checked.Update.index_iff _ |>.mp small).1
    next => exact decide_eq_true (words _ (List.mem_of_getElem? get))
  · exact fun ok k mem => (Fixed.index_iff.mp (ok.2 k mem)).2

theorem Applied.abi {p : Plan} {s : Update} {j : World.Execution.State} {f : World.Frame}
    {a : World.Execution.Outcome} {vs : List Nat} {v : Nat} (ok : Applied p s j f a vs v) :
    let args := Entry.args s.names.length (World.Pure.input f)
    s.signature.accepts args ∧ Nonnegative s args :=
  (accepts_iff (by simp [Entry.args]) (Entry.words _ _)).mp ok.arguments

end FormalEVM.IR.Checked.Update
