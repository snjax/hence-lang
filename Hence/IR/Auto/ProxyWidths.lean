import Hence.IR.StaticABI
import Hence.IR.Region.Suffix
import Hence.Proof.Account.Proxy.Code

/-! A candidate PUSH32 immediate for a proxy over two closed, static Auto
    interfaces. The proxy must dispatch upgrade() before applying the table.
    On a miss only the selector is preserved. A fallback inspecting calldata
    would require a separate argument. This checks the input transformation,
    independent of the code implementing it or the target's gas costs. -/

namespace Hence.IR.Auto.ProxyWidths
open EVM

/-- A five-bit window in the selector. The top window has its own shorter
    encoding because it does not need an AND after SHR. -/
inductive Index
  | high
  | shift (k : Nat)

def Index.low := Index.shift 0

def Index.index : Index → Nat → Nat
  | .high, s => s >>> 27
  | .shift k, s => 31 &&& (s >>> k)

def Index.supported : Index → Bool
  | .high => true
  | .shift k => k < 27

structure Table where
  mode : Index
  data : Bytes

namespace Table

def width (t : Table) (tag : Nat) : Nat :=
  byteAt (t.mode.index tag) (read 32 t.data)

def forward (t : Table) (xs : Bytes) := xs.take (t.width (read 4 xs))

def fits (t : Table) (m : DSL.Method) : Bool :=
  let tag := methodID m.toSignature.canonical
  DSL.Ty.validInputs m.inputs && tag != Proof.Account.Proxy.selector &&
    t.width tag == StaticABI.size m

/-- All cells must preserve the selector, even on a miss. Sharing a cell is
    safe exactly when all methods using it need the same number of bytes. -/
def check (t : Table) (a b : DSL.Contract) : Bool :=
  t.mode.supported && t.data.length == 32 &&
  (List.range 32).all (fun k => decide (4 ≤ byteAt k (read 32 t.data))) &&
  (a.methods ++ b.methods).all t.fits

variable {t : Table} {a b : DSL.Contract} {m : DSL.Method} {xs : Bytes} {tag n : Nat}

theorem length (t : Table) (xs : Bytes) :
    (t.forward xs).length = min xs.length (t.width (read 4 xs)) := by
  rw [forward,List.length_take,Nat.min_comm]

/-- CALLDATACOPY and DELEGATECALL can both use this minimum, without padding. -/
theorem copy (t : Table) (xs : Bytes) :
    slice xs 0 (min xs.length (t.width (read 4 xs))) = t.forward xs := by
  simp only [slice,List.drop_zero,List.length_take,Nat.min_eq_left (Nat.min_le_left _ _),
    Nat.sub_self,List.replicate_zero,List.append_nil,forward]
  rw [← List.take_take,List.take_of_length_le (by rw [List.length_take]; omega)]

theorem short (hit : read 4 xs = tag) (ok : t.width tag = n) (len : xs.length ≤ n) :
    t.forward xs = xs := by
  rw [forward,hit,ok,List.take_of_length_le len]

/-- At an already complete known selector, arbitrary suffixes yield identical
    forwarded bytes and hence exactly the same copy and delegate lengths. -/
theorem suffix (hit : read 4 xs = tag) (ok : t.width tag = n)
    (wide : 4 ≤ n) (len : n ≤ xs.length) (ys : Bytes) :
    t.forward (xs ++ ys) = t.forward xs := by
  simp only [forward,Region.readAppend ys (Nat.le_trans wide len),hit,ok,List.take_append_of_le_length len]

theorem covers (ok : t.check a b = true) (mem : m ∈ a.methods ∨ m ∈ b.methods) :
    DSL.Ty.validInputs m.inputs = true ∧
    methodID m.toSignature.canonical ≠ Proof.Account.Proxy.selector ∧
    t.width (methodID m.toSignature.canonical) = StaticABI.size m := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m (List.mem_append.mpr mem)
  simpa [fits,and_assoc] using h

theorem complete (ok : t.check a b = true) (mem : m ∈ a.methods ∨ m ∈ b.methods)
    (hit : read 4 xs = methodID m.toSignature.canonical)
    (len : StaticABI.size m ≤ xs.length) (ys : Bytes) :
    t.forward (xs ++ ys) = t.forward xs :=
  suffix hit (covers ok mem).2.2 (by unfold StaticABI.size; omega) len ys

private theorem readTake {w : Nat} (xs : Bytes) (h : n ≤ w) :
    read n (xs.take w) = read n xs := by
  by_cases small : xs.length ≤ w
  · rw [List.take_of_length_le small]
  have eq := Region.readAppend (xs.drop w) (x := xs.take w) (n := n)
    (by rw [List.length_take]; omega)
  rw [List.take_append_drop] at eq
  exact eq.symm

theorem minimum (ok : t.check a b = true) (xs : Bytes) :
    4 ≤ t.width (read 4 xs) := by
  simp only [check,Bool.and_eq_true] at ok
  have bound : t.mode.index (read 4 xs) < 32 := by
    cases t.mode with
    | high => exact Indexed.bound ⟨xs,0⟩
    | shift _ => exact Nat.lt_succ_of_le Nat.and_le_left
  exact of_decide_eq_true (List.all_eq_true.mp ok.1.2 _ (List.mem_range.mpr bound))

/-- Includes the empty call and zero-padded selector matches. -/
theorem tiny (ok : t.check a b = true) (len : xs.length ≤ 4) : t.forward xs = xs :=
  short rfl rfl (Nat.le_trans len (minimum ok xs))

theorem selector (ok : t.check a b = true) (xs : Bytes) :
    read 4 (t.forward xs) = read 4 xs :=
  readTake xs (minimum ok xs)

theorem args (ok : t.check a b = true) (mem : m ∈ a.methods ∨ m ∈ b.methods) (i : Input)
    (hit : Region.sig i = methodID m.toSignature.canonical) :
    StaticABI.args m {i with data := t.forward i.data} = StaticABI.args m i := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  dsimp only
  unfold Region.sig at hit
  rw [forward,hit,(covers ok mem).2.2,List.drop_take]
  exact readTake _ (by unfold StaticABI.size; omega)

/-- Includes malformed calls, value checks and type guards. -/
theorem decodes (ok : t.check a b = true) (mem : m ∈ a.methods ∨ m ∈ b.methods) (i : Input) :
    StaticABI.Decodes m {i with data := t.forward i.data} ↔ StaticABI.Decodes m i := by
  simp only [StaticABI.Decodes,Region.sig,selector ok,Region.allowed]
  apply and_congr_right
  intro hit
  rw [args ok mem i hit,forward,hit,(covers ok mem).2.2,List.length_take]
  simp [Nat.le_min]

end Table
end Hence.IR.Auto.ProxyWidths
