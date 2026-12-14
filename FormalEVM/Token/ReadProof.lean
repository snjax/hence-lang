import FormalEVM.Token.Reads
import FormalEVM.Token.Decode
import FormalEVM.DSL.Examples.TokenComplete

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (bal limit)

/-- A read either exhausts its budget or returns exactly one ABI word.
    Warming is observable by later frames and only commits on success. -/
def readResult (s : Storage.State) (base slot value gas : Nat) : Storage.Outcome :=
  let cost := base + Storage.sloadCost (s.warm slot)
  if gas < cost then (.exception, s)
  else (.done false (write 32 value) (gas-cost), s.touch slot)

private theorem readRun {i : Input} {e : Storage.Env} {s : Storage.State}
    {f : Frame} {paid body key root value : Nat}
    (p : Path code i {} paid f)
    (q : Storage.Path code i e f s
      (body + Storage.sloadCost (s.warm key)) (body + Storage.sloadCost (s.warm key))
      (readEnd (s.current key) root) (s.touch key))
    (rep : s.current key = value) (gas : Nat) :
    Storage.run code i e gas s = readResult s (paid+body) key value gas := by
  have path := (Storage.Path.ofPure p).trans q
  have h := path.terminal (entry := s) (readHalt i e _ _ _) (Nat.lt_succ_self gas)
  simp only [Nat.add_zero, Nat.max_eq_right (Nat.le_add_right _ _), Nat.max_self] at h
  rw [← Nat.add_assoc, rep] at h
  exact h

variable {i : Input}

theorem balanceOfCertified (ok : Decodes .balanceOf i)
    (e : Storage.Env) (st : Storage.State) (s : DSL.State)
    (valid : DSL.Examples.Token.Reachable s) (caller : e.caller < 2^160)
    (rep : st.current (balanceSlot (arg i 4)) = s (bal (arg i 4))) :
    (∀ out next, DSL.Examples.Token.admits (method .balanceOf).name
        {args := arguments .balanceOf i,sender := e.caller,read := s,static := e.static} [] out next ↔
      out = {result := .success (s (bal (arg i 4)))} ∧ next = s) ∧
    ∀ gas, Storage.run code i e gas st =
      readResult st 173 (balanceSlot (arg i 4)) (s (bal (arg i 4))) gas := by
  constructor
  · intro out next
    have owner : arg i 4 < 2^160 := by
      have cleanWord : arg i 4 >>> 160 = 0 := (clean .balanceOf i).mpr ok.2
      rwa [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at cleanWord
    exact DSL.Examples.Token.query_iff (.balanceOf ⟨_,owner⟩) valid.valid.1 valid.valid.2 caller
  · exact readRun (body := 61) (decoded ok) (balanceOfPath i e st (arg i 4)) rep

theorem allowanceCertified (ok : Decodes .allowance i)
    (e : Storage.Env) (st : Storage.State) (s : DSL.State)
    (valid : DSL.Examples.Token.Reachable s) (caller : e.caller < 2^160)
    (rep : st.current (allowanceSlot (arg i 4) (arg i 36)) = s (limit (arg i 4) (arg i 36))) :
    (∀ out next, DSL.Examples.Token.admits (method .allowance).name
        {args := arguments .allowance i,sender := e.caller,read := s,static := e.static} [] out next ↔
      out = {result := .success (s (limit (arg i 4) (arg i 36)))} ∧ next = s) ∧
    ∀ gas, Storage.run code i e gas st =
      readResult st 266 (allowanceSlot (arg i 4) (arg i 36)) (s (limit (arg i 4) (arg i 36))) gas := by
  constructor
  · intro out next
    have both : arg i 4 < 2^160 ∧ arg i 36 < 2^160 := by
      have cleanPair : (arg i 36 ||| arg i 4) >>> 160 = 0 := (clean .allowance i).mpr ok.2
      have h : ∀ n : Nat, n >>> 160 = 0 ↔ n < 2^160 := fun n => by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]
      rw [Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff,h,h] at cleanPair
      exact cleanPair.symm
    exact DSL.Examples.Token.query_iff (.allowance ⟨_,both.1⟩ ⟨_,both.2⟩)
      valid.valid.1 valid.valid.2 caller
  · exact readRun (body := 145) (decoded ok) (allowancePath i e st (arg i 4)) rep

end FormalEVM.Token
