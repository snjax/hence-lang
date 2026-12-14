import FormalEVM.Token.Receipt
import FormalEVM.Token.ReadProof

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (bal limit)

variable {i : Input} {keys : Scope} {s : DSL.State} {st : Storage.State} {e : Storage.Env}

theorem Metadata.receipt (a : Metadata) (ok : Decodes a.methodTag i)
    (valid : DSL.Examples.Token.Reachable s) (caller : e.caller < 2^160)
    (rep : Represents keys st s) :
    Receipt keys (method a.methodTag).output i e st s {result := .success a.value} s := by
  have data : ReturnData (method a.methodTag).output a.value a.wire := by
    cases a with
    | name => exact .string "Formal Token" (by decide +kernel)
    | symbol => exact .string "FMT" (by decide +kernel)
    | decimals => exact .uint8 (by decide +kernel)
    | totalSupply => exact .uint (by decide +kernel)
  refine .commit (post := st) (cost := fee a.methodTag + a.cost) (need := fee a.methodTag + a.cost)
    data .none rep (fun _ _ => rfl) (Nat.le_refl _) ?_
  intro gas
  rw [(a.certified ok.1 e st s valid caller).2 gas,Bill.settle]
  split <;> rfl

private theorem readReceipt (rep : Represents keys st s) {base slot v : Nat}
    (bound : v < 2^256) (run : ∀ gas, Storage.run code i e gas st = readResult st base slot v gas) :
    Receipt keys .uint i e st s {result := .success v} s := by
  let cost := base + Storage.sloadCost (st.warm slot)
  exact .commit (post := st.touch slot) (cost := cost) (need := cost)
    (.uint bound) .none (fun k hk => (rep k hk).touch _) (fun _ _ => rfl) (Nat.le_refl _) run

theorem balanceOfReceipt (ok : Decodes .balanceOf i) (valid : DSL.Examples.Token.Reachable s)
    (caller : e.caller < 2^160) (rep : Represents keys st s) (member : keys (.balance (arg i 4))) :
    Receipt keys .uint i e st s {result := .success (s (bal (arg i 4)))} s := by
  have bound : s (bal (arg i 4)) < 2^256 :=
    Nat.lt_of_le_of_lt ((DSL.Examples.Token.invariant_iff.mp valid.valid.1).bound _) (by decide)
  have eq := rep _ member
  simp only [Cell.Matches,Cell.key,Cell.slot] at eq
  exact readReceipt rep (base := 173) (slot := balanceSlot (arg i 4)) bound
    (balanceOfCertified ok e st s valid caller eq).2

theorem allowanceReceipt (ok : Decodes .allowance i) (valid : DSL.Examples.Token.Reachable s)
    (caller : e.caller < 2^160) (rep : Represents keys st s)
    (member : keys (.allowance (arg i 4) (arg i 36))) :
    Receipt keys .uint i e st s {result := .success (s (limit (arg i 4) (arg i 36)))} s :=
  by
    have eq := rep _ member
    simp only [Cell.Matches,Cell.key,Cell.slot] at eq
    exact readReceipt rep (base := 266) (slot := allowanceSlot (arg i 4) (arg i 36))
      (valid.valid.2 _ _).1 (allowanceCertified ok e st s valid caller eq).2

end FormalEVM.Token
