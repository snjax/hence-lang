import Hence.EVM.Machine
import Hence.Core.Exec.Law

/-! Constant-time access to the literal prefix of a code image. Constructor
arguments may follow the prefix, so nothing is assumed about later bytes. -/
namespace Hence.Core.Exec
open EVM

/-- What the code may ask of a library at one place, and what it knows about the answer. -/
structure Help where
  pc : Nat
  address : Nat
  /-- The first four bytes of the input. The arguments follow. -/
  selector : Nat
  inputs : Nat
  outputs : Nat
  /-- The gas bound of this method of the library. -/
  gas : Nat
  /-- The arguments that the library can handle. The code has to show this at the call. -/
  law : Law := .yes
  /-- What a successful answer means. `arg 2` is the first result, and the arguments follow the results. -/
  says : Law := .yes
  deriving DecidableEq, Repr, Hashable

/-- The answer of the library: the success flag, the length of the answer, the results and the arguments.
Either the call failed, or nobody was there and the answer is empty, or it returned the results. -/
def Help.fact (h : Help) : Law := .or (.rel .eq (.arg 0) (.lit 0)) (.or (.rel .eq (.arg 1) (.lit 0))
  (.and (.rel .eq (.arg 1) (.lit (32*h.outputs))) h.says))

/-- How a contract closes itself while it calls others: its lock, and the
values of the lock that leave some methods open. `kids` are the contracts that
it may create, with their initcode, and `helps` the places that ask a library. -/
structure Outside where
  guard : Option Nat
  windows : List (Nat × List String)
  kids : List (String × Bytes) := []
  helps : List Help := []
  deriving DecidableEq, Repr

/-- The library that this place asks. -/
def Outside.help (o : Outside) (pc : Nat) : Option Help := o.helps.find? (·.pc = pc)

structure Code where
  bytes : Array UInt8
  dest : Array Bool
  /-- Without this the code may not call anybody. -/
  outside : Option Outside := none
  /-- The heads of loops. A wrong list makes the code impossible to follow. -/
  cuts : List Cut := []
  /-- Nothing follows the bytes, so the code knows its own length. -/
  whole : Bool := false

namespace Code

def table (n : Nat) (ds : List Nat) : Array Bool :=
  ds.foldl (fun a d => a.set! d true) (Array.replicate n false)

def ofBytes (bs : Bytes) : Code := {bytes := bs.toArray, dest := table bs.length (jumpdests bs)}

def fetch (c : Code) (k w : Nat) : Nat := read w (c.bytes.extract k (k+w)).toList

def jumps (c : Code) (d : Nat) : Bool := c.dest[d]?.getD false

/-- What a checked prefix tells about the full running image. -/
structure For (c : Code) (image : Bytes) : Prop where
  at_ : ∀ {i : Nat} {b : UInt8}, c.bytes[i]? = some b → image[i]? = some b
  push : ∀ {k w : Nat}, k+w ≤ c.bytes.size → read w (image.drop k) = c.fetch k w
  dest : ∀ {d : Nat}, c.jumps d = true → d ∈ jumpdests image
  size : c.whole = true → image.length = c.bytes.size

private theorem read_take' (n : Nat) (bs : Bytes) : read n (bs.take n) = read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => cases bs <;> simp [EVM.read,ih]

private theorem table_mem (n : Nat) (ds : List Nat) {d : Nat}
    (h : (table n ds)[d]?.getD false = true) : d ∈ ds := by
  have gen : ∀ (ds : List Nat) (a : Array Bool),
      (ds.foldl (fun a d => a.set! d true) a)[d]?.getD false = true →
      d ∈ ds ∨ a[d]?.getD false = true := by
    intro ds
    induction ds with
    | nil => intro a h; exact .inr h
    | cons x xs ih =>
      intro a h
      rcases ih _ h with m | m
      · exact .inl (List.mem_cons_of_mem _ m)
      by_cases e : x = d
      · subst e; exact .inl List.mem_cons_self
      · refine .inr ?_
        simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,e] using m
  rcases gen ds _ h with m | m
  · exact m
  · simp only [Array.getElem?_replicate] at m
    split at m <;> contradiction

private theorem jumpdests_append (bs tail : Bytes) {d : Nat} (h : d ∈ jumpdests bs) :
    d ∈ jumpdests (bs ++ tail) := by
  unfold jumpdests at h ⊢
  rw [List.foldl_append]
  generalize List.foldl _ (0,0,[]) bs = st at h ⊢
  induction tail generalizing st with
  | nil => exact h
  | cons b tail ih =>
    rw [List.foldl_cons]
    apply ih
    obtain ⟨pc,skip,ds⟩ := st
    dsimp only at h ⊢
    split
    · dsimp only
      split
      · exact List.mem_cons_of_mem _ h
      · exact h
    · exact h

theorem ofBytes_for (bs tail : Bytes) : (ofBytes bs).For (bs ++ tail) where
  at_ := by
    intro i b h
    simp only [ofBytes,List.getElem?_toArray] at h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  push := by
    intro k w h
    simp only [ofBytes,List.size_toArray] at h
    unfold fetch ofBytes
    rw [← read_take',List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    simp [List.extract_eq_take_drop]
  dest := by
    intro d h
    exact jumpdests_append _ _ (table_mem _ _ h)
  size := nofun

theorem ofBytes_self (bs : Bytes) : (ofBytes bs).For bs := by
  simpa using ofBytes_for bs []

/-- The same bytes as a complete image. -/
def ofWhole (bs : Bytes) : Code := {ofBytes bs with whole := true}

theorem ofWhole_self (bs : Bytes) : (ofWhole bs).For bs :=
  have h := ofBytes_self bs
  ⟨h.at_,h.push,h.dest,fun _ => List.size_toArray.symm⟩

def facing (c : Code) (o : Outside) : Code := {c with outside := some o}

def cutAt (c : Code) (pc : Nat) : Option Cut := c.cuts.find? (·.pc = pc)

/-- The place where the paths of a branch go on as one. -/
def splitAt (c : Code) (pc : Nat) : Option Cut := c.cuts.find? (·.split = some pc)

def cutting (c : Code) (cuts : List Cut) : Code := {c with cuts}

theorem For.cutting {c : Code} {bs : Bytes} (h : c.For bs) (cuts : List Cut) : (c.cutting cuts).For bs :=
  ⟨h.at_,h.push,h.dest,h.size⟩

theorem For.facing {c : Code} {bs : Bytes} (h : c.For bs) (o : Outside) : (c.facing o).For bs :=
  ⟨h.at_,h.push,h.dest,h.size⟩

end Code
end Hence.Core.Exec
