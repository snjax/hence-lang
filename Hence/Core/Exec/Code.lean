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
it may create, with their initcode, and `helps` the places that ask a library. If it `owes`, then its source says
how much ether it has to have. -/
structure Outside where
  guard : Option Nat
  windows : List (Nat × List String)
  kids : List (String × Bytes) := []
  helps : List Help := []
  /-- All methods, and `receive` if there is one. Without a lock they stay open during every call. -/
  names : List String := []
  /-- The gas that sends of the specification may name (`Spec.caps`). Only for them may a CALL name a constant. -/
  caps : List Nat := []
  owes : Bool := false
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
  /-- Where the constructor filled bytes in, and how many. Here they are not known. -/
  holes : List (Nat × Nat) := []

namespace Code

/-- No hole reaches into these `w` bytes. -/
def clear (c : Code) (k w : Nat) : Bool := c.holes.all fun h => k+w ≤ h.1 || h.1+h.2 ≤ k

/-- A byte that is known. -/
def byte (c : Code) (i : Nat) : Option UInt8 := if c.clear i 1 then c.bytes[i]? else none

theorem byte_clear {c : Code} {k w j : Nat} (free : c.clear k w = true) (lt : j < w) : c.byte (k+j) = c.bytes[k+j]? := by
  simp only [clear,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at free
  simp only [byte,clear,ite_eq_left_iff,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact fun no => absurd (fun h m => by have := free h m; omega) no

def table (n : Nat) (ds : List Nat) : Array Bool :=
  ds.foldl (fun a d => a.set! d true) (Array.replicate n false)

def ofBytes (bs : Bytes) : Code := {bytes := bs.toArray, dest := table bs.length (jumpdests bs)}

def fetch (c : Code) (k w : Nat) : Nat := read w (c.bytes.extract k (k+w)).toList

def jumps (c : Code) (d : Nat) : Bool := c.dest[d]?.getD false

/-- What a checked prefix tells about the full running image. -/
structure For (c : Code) (image : Bytes) : Prop where
  at_ : ∀ {i : Nat} {b : UInt8}, c.byte i = some b → image[i]? = some b
  push : ∀ {k w : Nat}, k+w ≤ c.bytes.size → c.clear k w = true → read w (image.drop k) = c.fetch k w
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
    simp only [byte,clear,ofBytes,List.all_nil,↓reduceIte,List.getElem?_toArray] at h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  push := by
    intro k w h _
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

/-! ### Code with holes -/

/-- The places where a jump may land, whatever stands in the holes. A hole is all the data of a PUSH. If it is anything else,
the list ends there. -/
def lands (hs : List (Nat × Nat)) : Nat → Nat → Bytes → List Nat
  | _, _, [] => []
  | pc, skip, b :: bs =>
    if hs.any (fun h => h.1 = pc ∧ skip ≠ h.2) then [] else
    if skip = 0 then (if b = 0x5b then [pc] else []) ++ lands hs (pc+1) (width b.toNat) bs else
    lands hs (pc+1) (skip-1) bs

/-- The code of a contract whose constructor fills these holes. -/
def ofHoles (bs : Bytes) (hs : List (Nat × Nat)) : Code :=
  if hs = [] then ofBytes bs else {bytes := bs.toArray, dest := table bs.length (lands hs 0 0 bs), holes := hs}

/-- The same bytes outside of the holes. -/
def Alike (hs : List (Nat × Nat)) (bs image : Bytes) : Prop :=
  image.length = bs.length ∧ ∀ i, (∀ h ∈ hs, i < h.1 ∨ h.1+h.2 ≤ i) → image[i]? = bs[i]?

private def scan (st : Nat × Nat × List Nat) (b : UInt8) : Nat × Nat × List Nat :=
  if st.2.1 = 0 then (st.1+1,width b.toNat,if b = 0x5b then st.1 :: st.2.2 else st.2.2) else (st.1+1,st.2.1-1,st.2.2)

private theorem jumpdests_scan (bs : Bytes) : jumpdests bs = (bs.foldl scan (0,0,[])).2.2 := rfl

private theorem scan_keeps (bs : Bytes) (st : Nat × Nat × List Nat) {d : Nat} (h : d ∈ st.2.2) :
    d ∈ (bs.foldl scan st).2.2 := by
  induction bs generalizing st with
  | nil => exact h
  | cons b bs ih =>
    refine ih _ ?_
    unfold scan
    split
    · dsimp only; split
      · exact List.mem_cons_of_mem _ h
      · exact h
    · exact h

/-- Inside of a hole the rest of the data is left to skip. -/
private theorem lands_mem (hs : List (Nat × Nat)) (bs image : Bytes) (pc skip : Nat) (ds : List Nat)
    (len : image.length = bs.length) (same : ∀ i, (∀ h ∈ hs, pc+i < h.1 ∨ h.1+h.2 ≤ pc+i) → image[i]? = bs[i]?)
    (inside : ∀ h ∈ hs, h.1 < pc → pc < h.1+h.2 → skip = h.1+h.2-pc) {d : Nat} (m : d ∈ lands hs pc skip bs) :
    d ∈ (image.foldl scan (pc,skip,ds)).2.2 := by
  induction bs generalizing image pc skip ds with
  | nil => cases m
  | cons b bs ih =>
    cases image with
    | nil => cases len
    | cons c image =>
    unfold lands at m
    split at m
    · cases m
    next good =>
    have good : ∀ h ∈ hs, h.1 = pc → skip = h.2 := fun h x e => Classical.not_not.mp fun no =>
      good (List.any_eq_true.mpr ⟨h,x,decide_eq_true ⟨e,no⟩⟩)
    have next (i : Nat) (free : ∀ h ∈ hs, pc+1+i < h.1 ∨ h.1+h.2 ≤ pc+1+i) : image[i]? = bs[i]? := by
      have := same (i+1) fun h x => by have := free h x; omega
      rwa [List.getElem?_cons_succ,List.getElem?_cons_succ] at this
    have short : image.length = bs.length := Nat.succ.inj len
    rw [List.foldl_cons]
    split at m
    · next zero =>
      subst zero
      have out : ∀ h ∈ hs, pc+0 < h.1 ∨ h.1+h.2 ≤ pc+0 := fun h x => by
        have a := inside h x
        have b := good h x
        omega
      have e : c = b := by have := same 0 out; simpa using this
      subst e
      unfold scan
      rw [ite_eq_left rfl]
      have clean : ∀ h ∈ hs, h.1 < pc+1 → pc+1 < h.1+h.2 → width c.toNat = h.1+h.2-(pc+1) := fun h x lt le => by
        have := out h x; omega
      rcases List.mem_append.mp m with m | m
      · refine scan_keeps _ _ ?_
        dsimp only
        split at m
        · next five => rw [ite_eq_left five]; cases List.mem_singleton.mp m; exact List.mem_cons_self
        · cases m
      · exact ih _ _ _ _ short next clean m
    · next pos =>
      unfold scan
      rw [ite_eq_right pos]
      refine ih _ _ _ _ short next (fun h x lt le => ?_) m
      dsimp only at lt le ⊢
      by_cases e : h.1 = pc
      · have := good h x e
        omega
      · have := inside h x (by omega) (by omega); omega

theorem ofHoles_size (bs : Bytes) (hs : List (Nat × Nat)) : (ofHoles bs hs).bytes.size = bs.length := by
  unfold ofHoles; split <;> simp [ofBytes]

/-- The same code with the knowledge that nothing follows it. -/
theorem For.entire {c : Code} {image : Bytes} (h : c.For image) (size : image.length = c.bytes.size) :
    {c with whole := true}.For image := ⟨h.at_,h.push,h.dest,fun _ => size⟩

theorem ofHoles_for {bs image : Bytes} {hs : List (Nat × Nat)} (h : Alike hs bs image) : (ofHoles bs hs).For image := by
  unfold ofHoles
  split
  · next none_ =>
    subst none_
    have : image = bs := List.ext_getElem? fun i => h.2 i nofun
    rw [this]; exact ofBytes_self bs
  refine ⟨fun {i b} e => ?_,fun {k w} fit free => ?_,fun {d} e => ?_,nofun⟩
  · simp only [byte,clear,Option.ite_none_right_eq_some,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      List.getElem?_toArray] at e
    rw [h.2 i fun x m => by have := e.1 x m; omega]; exact e.2
  · simp only [List.size_toArray] at fit
    simp only [clear,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at free
    unfold fetch
    rw [← read_take']
    congr 1
    refine List.ext_getElem? fun i => ?_
    simp only [Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]
    rw [List.getElem?_take,List.getElem?_take,List.getElem?_drop,List.getElem?_drop]
    split
    · exact h.2 (k+i) fun x m => by have := free x m; omega
    · rfl
  · rw [jumpdests_scan]
    exact lands_mem hs bs image 0 0 [] h.1 (fun i free => h.2 i fun x m => by have := free x m; omega)
      (fun _ _ no => absurd no (Nat.not_lt_zero _)) (table_mem _ _ e)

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
