import Transport

/-! Reuse a proof of arbitrary library bytecode inside a real Cancun child
    message. The reference interpreter allocates its own frame and fuel. -/
namespace FormalEVM.Bridge.Pure
open Ethereum (UInt256 State AccountMap Account AccountAddress Substate ExecutionEnv)
open FormalEVM.EVM

def packed (bs : Bytes) : ByteArray := ⟨bs.toArray⟩

@[simp] theorem packed_list (bs : Bytes) : (packed bs).data.toList = bs := by simp [packed]

theorem packed_eq {bs : Bytes} {b : ByteArray} (h : b.data.toList = bs) :
    b = packed bs := ByteArray.eq_of_toList_eq (by rw [packed_list, h])

def childExit (σ : AccountMap) (A : Substate) (g : Nat) (bill : Bill) :
    Except Ethereum.EVM.ExecutionException
      (Ethereum.ExecutionResult (AccountMap × UInt256 × Substate)) :=
  if g < bill.cost then .error .OutOfGass
  else if bill.reverted then .ok (.revert (.ofNat (g - bill.cost)) (packed bill.data))
  else .ok (.success (σ, .ofNat (g - bill.cost), A) (packed bill.data))

variable {code : Bytes} {quote : Input → Bill}

theorem Implements.xi (lib : Implements code quote) (σ : AccountMap) (g : UInt256)
    (A : Substate) (I : ExecutionEnv) (installed : I.code.data.toList = code)
    (small : I.calldata.data.toList.length < modulus) :
    Ethereum.EVM.Ξ .cancun σ g A I = childExit σ A g.toNat
      (quote ⟨I.calldata.data.toList, I.weiValue.toNat⟩) := by
  let s := { (default : State) with
    accountMap := σ
    executionEnv := I
    substate := A
    machineState.gasAvailable := .ofUInt256 g }
  have h := lib s ⟨installed, rfl, rfl, small⟩ (g.toNat + 1) (Nat.lt_succ_self _)
  let b := quote (input s)
  change Matches s (b.settle g.toNat) (reference s (g.toNat+1)) at h
  change _ = childExit σ A g.toNat b
  rw [Ethereum.EVM.Ξ]
  simp only [Bind.bind, Except.bind]
  unfold reference at h
  have bound : g.toNat - b.cost < modulus := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Word.fits g)
  rw [Bill.settle] at h
  rw [childExit]
  by_cases low : g.toNat < b.cost
  · rw [ite_eq_left low] at h ⊢
    unfold Matches at h
    simp only [s] at h
    rw [h]
  · rw [ite_eq_right low] at h ⊢
    cases eq : b.reverted
    · rw [eq] at h
      obtain ⟨t, bytes, done, data, left, clean⟩ := h
      have remaining : t.machineState.gasAvailable.toUInt256 = UInt256.ofNat (g.toNat - b.cost) :=
        (Word.eq_nat _ _).mpr (by rw [UInt256.toNat_ofNat_of_lt bound]; exact left)
      simp only [s] at done
      rw [done]
      simp only [clean.accounts, clean.substate, remaining, packed_eq data, Bool.false_eq_true,
        ↓reduceIte]
      rfl
    · rw [eq] at h
      obtain ⟨n, bytes, done, data, left⟩ := h
      have remaining : n = UInt256.ofNat (g.toNat - b.cost) :=
        (Word.eq_nat _ _).mpr (by rw [UInt256.toNat_ofNat_of_lt bound]; exact left)
      simp only [s] at done
      rw [done]
      simp only [remaining, packed_eq data, ↓reduceIte]

/-- Cancun resolves a non-precompile address directly to the stored bytes. -/
structure Installed (σ : AccountMap) (target : AccountAddress) (code : Bytes) : Prop where
  ordinary : target ∉ Ethereum.π .cancun
  found : ∃ a, σ.get? target = some a ∧ a.code.data.toList = code

variable {σ : AccountMap} {target : AccountAddress}

theorem Installed.resolve (h : Installed σ target code) :
    Ethereum.toExecute .cancun σ target = .Code (packed code) := by
  obtain ⟨a, found, data⟩ := h.found
  rw [Ethereum.toExecute, ite_eq_right h.ordinary, found, ← packed_eq data]
  rfl

-- Θ uses the empty map to signal exceptional or reverted execution.
-- Its Boolean comparison is lawful for actual reference accounts.
private theorem inhabited (h : Installed σ target code) : (σ == ∅) = false := by
  let _ : LawfulBEq Ethereum.PersistentAccountState := {
    rfl := by
      intro a
      change (a.nonce == a.nonce && (a.balance == a.balance && (a.storage == a.storage &&
        a.code == a.code))) = true
      simp
    eq_of_beq := by
      rintro ⟨a,b,c,d⟩ ⟨e,f,g,i⟩
      change (a == e && (b == f && (c == g && d == i))) = true → _
      simp
  }
  let _ : LawfulBEq Account := {
    rfl := by
      intro a
      change (a.toPersistentAccountState == a.toPersistentAccountState &&
        a.tstorage == a.tstorage) = true
      simp
    eq_of_beq := by
      rintro ⟨a,b⟩ ⟨c,d⟩
      change (a == c && b == d) = true → _
      simp
  }
  rw [Bool.eq_false_iff]
  intro eq
  have empty : σ = ∅ := eq_of_beq eq
  obtain ⟨a, found, _⟩ := h.found
  rw [empty, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_empty] at found
  contradiction

private theorem inserted {a : Account} (found : σ.get? target = some a) :
    σ.insert target a = σ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro x
  simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  split
  next eq => subst x; exact found.symm
  · rfl

private theorem noCredit {a : Account} (found : σ.get? target = some a) :
    σ.insert target { a with balance := a.balance + ⟨0⟩ } = σ := by
  have eq : a.balance + ⟨0⟩ = a.balance :=
    (Word.eq_nat _ _).mpr (by rw [Word.add, Word.z_nat, Nat.add_zero,
      Nat.mod_eq_of_lt (Word.fits _)])
  rw [eq]
  exact inserted found

private theorem noDebit {a : Account} (found : σ.get? target = some a) :
    σ.insert target { a with balance := a.balance - ⟨0⟩ } = σ := by
  have eq : a.balance - ⟨0⟩ = a.balance :=
    (Word.eq_nat _ _).mpr (by rw [Word.sub, Word.z_nat, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt (Word.fits _)])
  rw [eq]
  exact inserted found

def messageExit (σ : AccountMap) (A : Substate) (g : Nat) (bill : Bill) :
    AccountMap × UInt256 × Substate × Bool × ByteArray :=
  if g < bill.cost then (σ, ⟨0⟩, A, false, .empty)
  else (σ, .ofNat (g - bill.cost), A, !bill.reverted, packed bill.data)

/-- A zero-value static message on the reference machine. In all branches the
    entire account map and the supplied substate survive unchanged. -/
theorem Implements.message (lib : Implements code quote) (h : Installed σ target code)
    (A : Substate) (source : AccountAddress) (g : UInt256) (raw : ByteArray)
    (small : raw.data.toList.length < modulus) (depth : Fin 1025)
    (block : Ethereum.BlockEnv) (tx : Ethereum.TransactionEnv) :
    Ethereum.EVM.Θ .cancun σ A source target (Ethereum.toExecute .cancun σ target)
      g ⟨0⟩ ⟨0⟩ raw depth block tx false =
      messageExit σ A g.toNat (quote ⟨raw.data.toList, 0⟩) := by
  obtain ⟨a, found, _⟩ := h.found
  rw [h.resolve, Ethereum.EVM.Θ]
  dsimp only
  simp only [found, noCredit found]
  have xi := lib.xi σ g A
    {codeOwner := target, source := source, weiValue := ⟨0⟩, calldata := raw,
     code := packed code, depth := depth, perm := false, block := block, tx := tx}
    (packed_list _) small
  cases src : σ.get? source <;> first | simp only [noDebit src, xi] | simp only [xi]
  all_goals
    simp only [childExit, messageExit, Word.z_nat]
    by_cases low : g.toNat < (quote ⟨raw.data.toList, 0⟩).cost
    · simp only [low, ↓reduceIte]
      rfl
    · by_cases rev : (quote ⟨raw.data.toList, 0⟩).reverted = true
      · simp only [low, rev, ↓reduceIte]
        rfl
      · have zero := Bool.eq_false_iff.mpr rev
        simp only [low, zero, inhabited h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]

end FormalEVM.Bridge.Pure
