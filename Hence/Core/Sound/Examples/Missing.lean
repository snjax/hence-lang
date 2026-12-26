import Hence.Core.Sound
import Hence.Core.Exec.Bounded

/-! A contract with the fields `a` and `b`, whose storage has a slot for `a` only. `Package.Determined`
is false for it, unless an invariant says what `b` is. -/
namespace Hence.Core.Sound.Missing
open Hence.Core Spec
open EVM (Hash)

def tables : List Table := [{name := "a", value := .uint},{name := "b", value := .uint}]

def package (rules : List Expr) : Package where
  spec := {name := "Missing", tables := tables, creation := {name := "constructor", body := .stop}
           invariants := rules.map ({rule := .holds ·})}
  runtime := []
  layout := {entries := [.scalar [2^160]]}
  places := [("a",{entry := 0})]
  gas := []
  idle := 0

theorem cells {s : State} (zero : ∀ ks, s "a" ks = 0) (c : Storage.Cell) : (package []).cells s c = 0 := by
  refine Package.cells_zero fun x m => ?_
  have m : x ∈ [("a",({entry := 0} : Place))] := (Package.among_iff.mp m).1
  cases List.mem_singleton.mp m
  exact zero _

/-- States that differ in `b` have the same storage. -/
theorem missing : ¬ (package []).Determined := fun h => by
  let state (n : Nat) : State := fun t _ => if t = "b" then n else 0
  have stands (n : Nat) : @Storage.Represents Hash.keccak (package []).layout [] (fun _ => 0) ((package []).cells (state n))
      (fun _ => 0) :=
    @Storage.Represents.mk Hash.keccak _ _ _ _ _ (fun _ _ => (cells (fun _ => rfl) _).symm) (fun _ _ => cells (fun _ => rfl) _)
      fun _ _ => rfl
  have valid (n : Nat) : Valid (package []).spec (state n) := by
    refine ⟨fun t m _ => ?_,fun _ m => absurd m List.not_mem_nil⟩
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · rw [List.mem_singleton.mp m]; rfl
  have same := @h Hash.keccak _ _ _ [] _ _ (stands 0) (Package.fixed_none rfl _ _) (valid 0) (stands 1) (Package.fixed_none rfl _ _) (valid 1) _ (List.mem_cons_of_mem _ List.mem_cons_self) [] trivial
  exact absurd same (by decide)

def equation (b : Expr) : Expr := .op .eq (.op .add (.read "a" []) b) (.lit 100)

/-- With `a + b == 100` nothing is missing. -/
theorem complete : (package [equation (.read "b" [])]).Determined := Package.determined (by decide)

/-- With `a + b / 2 == 100` the check refuses the package, because `b` can have two values. -/
theorem half : (package [equation (.op .div (.read "b" []) (.lit 2))]).housed = false := by decide

end Hence.Core.Sound.Missing
