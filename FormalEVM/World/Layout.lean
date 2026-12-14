/- A whole-word layout. More compact encodings need their own read/write
   laws. No injectivity of an Ethereum hash is assumed. -/
namespace FormalEVM.World

abbrev Word := Fin (2^256)
abbrev Store := Word → Word

structure Layout (K : Type) where
  slot : K → Word
  separate : ∀ {i j}, slot i = slot j → i = j

namespace Layout

variable {K : Type} (l : Layout K)

def Stores (w : Store) (s : K → Nat) : Prop := ∀ k, (w (l.slot k)).val = s k

def write (w : Store) (i : K) (n : Word) : Store :=
  fun a => if a = l.slot i then n else w a

theorem empty : l.Stores (fun _ => 0) (fun _ => 0) := by intro; rfl

theorem frame (w : Store) (i : K) (n : Word) {a : Word} (other : a ≠ l.slot i) :
    l.write w i n a = w a := by simp [write, other]

theorem update [DecidableEq K] {w s} (rep : l.Stores w s) (i : K) (n : Word) :
    l.Stores (l.write w i n) (fun j => if j = i then n.val else s j) := by
  intro j
  by_cases h : j = i
  · subst j; simp [write]
  · simp [l.frame w i n (fun eq => h (l.separate eq)), rep j, h]

theorem reserved {w s} (rep : l.Stores w s) {i j : K} (ne : j ≠ i) (n : Word)
    (fresh : s j = 0) : l.write w i n (l.slot j) = 0 := by
  rw [l.frame w i n (fun eq => ne (l.separate eq))]
  exact Fin.ext ((rep j).trans fresh)

end Layout

end FormalEVM.World
