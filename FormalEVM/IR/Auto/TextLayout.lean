import FormalEVM.IR.Auto.TextWords
import FormalEVM.IR.Auto.Writer
import FormalEVM.IR.Auto.Batch.Metadata

/-! A two-field bounded string layout with a shared header. The physical
    locations are parameters, independent of the concrete backend. -/
namespace FormalEVM.IR.Auto.Dynamic
open EVM
open DSL.Bounded (number)
attribute [local irreducible] EVM.read number Storage.State.store Storage.State.touch
set_option maxHeartbeats 600000

structure TextLayout where
  header : Nat
  first : Nat
  extra : Nat
  second : Nat

def TextLayout.commit (l : TextLayout) (e : Storage.Env) (s : Storage.State)
    (x y : Bytes) : Storage.State :=
  let header := ((y.length <<< 16) ||| (x.length <<< 8)) ||| (255 &&& s.current l.header)
  let t := (((s.touch l.header).store e l.header header).store e l.second
    (number 32 y)).store e l.first (number 32 x)
  if 32 < x.length then t.store e l.extra (number 32 (x.drop 32)) else t

structure Extracted (bs : Bytes) (a : Slice) (cap : Nat) : Prop where
  pos : a.start ≤ 2^64 + 32
  fits : a.size ≤ cap
  room : a.start + a.size ≤ bs.length

theorem Field.extract {bs : Bytes} {a : Slice} {f : Field} (h : f.get bs = some a) :
    Extracted bs a f.capacity := by
  unfold Field.get locate at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  constructor <;> simp only <;> omega

theorem Extracted.size {bs : Bytes} {a : Slice} {cap : Nat} (h : Extracted bs a cap) :
    (a.bytes bs).length = a.size := by
  have := h.room
  simp only [Slice.bytes,List.length_take,List.length_drop]
  omega

theorem pairStack {bs : Bytes} {xs : List Nat} {u v : Nat}
    (h : stack bs [⟨0,u⟩,⟨32,v⟩] [] = some xs) :
    ∃ a b : Slice, Field.get ⟨0,u⟩ bs = some a ∧ Field.get ⟨32,v⟩ bs = some b ∧
      xs = [b.size,4+b.start,a.size,4+a.start] := by
  cases lhs : Field.get ⟨0,u⟩ bs with
  | none => simp [stack,lhs] at h
  | some a =>
    cases rhs : Field.get ⟨32,v⟩ bs with
    | none => simp [stack,lhs,rhs] at h
    | some b =>
      simp [stack,lhs,rhs] at h
      exact ⟨a,b,rfl,rfl,h.symm⟩

def TextLayout.Matches (l : TextLayout) (effect : Writer.Effect) (u v : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (a b : Slice),
    Extracted (i.data.drop 4) a u → Extracted (i.data.drop 4) b v →
    effect i e s [b.size,4+b.start,a.size,4+a.start] =
      l.commit e s (a.bytes (i.data.drop 4)) (b.bytes (i.data.drop 4))

def part (data : Bytes) (offset size bits : Nat) :=
  cutWord (EVM.read 32 (data.drop offset)) ((bits + modulus - (8*size % modulus)) % modulus)

def headerBits (d u v : Nat) :=
  d ||| (((u <<< 8) % modulus) ||| ((v <<< 16) % modulus))

theorem headerBits_eq {u v : Nat} (a : u ≤ 64) (b : v ≤ 32) (d : Nat) :
    headerBits d u v = ((v <<< 16) ||| (u <<< 8)) ||| d := by
  have lo : u <<< 8 < modulus := by rw [Nat.shiftLeft_eq]; unfold modulus; omega
  have hi : v <<< 16 < modulus := by rw [Nat.shiftLeft_eq]; unfold modulus; omega
  rw [headerBits,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi,Nat.or_comm d,Nat.or_comm (u <<< 8)]

/-- The proposal may fold the shift constants and address arithmetic.
    Only its checked equality with the EVM effect enters a certificate. -/
def TextLayout.plan (l : TextLayout) (i : Input) (e : Storage.Env) (s : Storage.State)
    (a b : Slice) : Storage.State :=
  let h := headerBits (255 &&& s.current l.header) a.size b.size
  let t := ((s.touch l.header).store e l.header h).store e l.second
    (part i.data (4+b.start) b.size 256)
  if 32 < a.size then
    (t.store e l.first (EVM.read 32 (i.data.drop (4+a.start)))).store e l.extra
      (part i.data ((32 + (4+a.start)) % modulus) a.size 512)
  else t.store e l.first (part i.data (4+a.start) a.size 256)

theorem TextLayout.check {effect : Writer.Effect} {l : TextLayout} {u v : Nat}
    (left : u ≤ 64) (right : v ≤ 32)
    (eq : ∀ i e s (a b : Slice), effect i e s [b.size,4+b.start,a.size,4+a.start] = l.plan i e s a b) :
    l.Matches effect u v := by
  intro i e s a b ha hb
  have ua := Nat.le_trans ha.fits left
  have vb := Nat.le_trans hb.fits right
  have pos := ha.pos
  have off : (32 + (4+a.start)) % modulus = 4+a.start+32 := by
    unfold modulus
    rw [Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  rw [eq,plan,commit,ha.size,hb.size,headerBits_eq ua vb]
  simp only [Slice.bytes,List.drop_drop,part,off,clipped _ vb]
  split
  · next wide =>
    rw [readLong _ (show 32 ≤ a.size from by omega)]
    have tail := cutLast (i.data.drop (4+a.start)) (base := 32) (len := a.size)
      (by omega) ua (by decide)
    rw [List.drop_drop] at tail
    rw [show 512 = 8 * (32+32) by decide, tail]
  · next narrow => rw [clipped _ (Nat.le_of_not_lt narrow)]


def TextLayout.touches (l : TextLayout) (k : Nat) : Prop :=
  k = l.header ∨ k = l.first ∨ k = l.extra ∨ k = l.second

def TextLayout.apart (l : TextLayout) : Bool :=
  [l.header,l.first,l.extra,l.second].all (· < modulus) &&
  decide [l.header,l.first,l.extra,l.second].Nodup

structure TextLayout.Changes (l : TextLayout) (s t : Storage.State) (x y : Bytes) : Prop where
  frame : ∀ k, ¬l.touches k → t.current k = s.current k
  header : t.current l.header =
    ((y.length <<< 16) ||| (x.length <<< 8)) ||| (255 &&& s.current l.header)
  first : t.current l.first = number 32 x
  extra : 32 < x.length → t.current l.extra = number 32 (x.drop 32)
  second : t.current l.second = number 32 y
  logs : t.logs = s.logs

attribute [local semireducible] Storage.State.store Storage.State.touch

theorem TextLayout.changes {l : TextLayout} (ok : l.apart = true)
    (s : Storage.State) (e : Storage.Env) (x y : Bytes) :
    l.Changes s (l.commit e s x y) x y := by
  simp [apart] at ok
  have ⟨_,⟨⟨hf,he,hs⟩,⟨fe,fs⟩,es⟩⟩ := ok
  unfold commit
  dsimp only
  split <;> rename_i wide <;> constructor
  all_goals
    first
    | intro k fresh
      simp [touches] at fresh
      simp [Storage.State.store,Storage.State.touch,fresh]
    | simp [Storage.State.store,Storage.State.touch,hf,he,hs,fe,fs,es,Ne.symm fs,Ne.symm es,
        Ne.symm fe,Ne.symm hs,Ne.symm he,Ne.symm hf,wide]

end FormalEVM.IR.Auto.Dynamic
