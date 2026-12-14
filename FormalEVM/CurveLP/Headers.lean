import FormalEVM.DSL.CurveLP
import FormalEVM.IR.IndexedGuard
import FormalEVM.Token.Guard

namespace FormalEVM.CurveLP
open EVM IR

inductive Method where
  | decimals | minter | totalSupply | balanceOf | allowance
  | set_minter | mint | burnFrom | transfer | approve | transferFrom
  | name | symbol | set_name
  deriving Repr, DecidableEq

def all : List Method :=
  [.decimals,.minter,.totalSupply,.balanceOf,.allowance,.set_minter,.mint,.burnFrom,
   .transfer,.approve,.transferFrom,.name,.symbol,.set_name]

def method (m : Method) : DSL.Signature :=
  DSL.CurveLP.program.abi.functions[m.ctorIdx]'(by cases m <;> decide +kernel)

theorem complete : all.map method = DSL.CurveLP.program.abi.functions := by decide +kernel
theorem exhaustive (m : Method) : m ∈ all := by cases m <;> decide +kernel

def start : Method → Nat
  | .name => 112
  | .minter => 71
  | .decimals => 88
  | .symbol => 128
  | .set_name => 144
  | .set_minter => 166
  | .mint => 188
  | .burnFrom => 210
  | .totalSupply => 232
  | .balanceOf => 250
  | .allowance => 284
  | .approve => 338
  | .transferFrom => 438
  | .transfer => 480

def size (m : Method) := 4 + 32 * (method m).inputs.length
def selector : Method → Nat
  | .name => 0x06fdde03
  | .minter => 0x07546172
  | .decimals => 0x313ce567
  | .symbol => 0x95d89b41
  | .set_name => 0xe1430e06
  | .set_minter => 0x1652e9fc
  | .mint => 0x40c10f19
  | .burnFrom => 0x79cc6790
  | .totalSupply => 0x18160ddd
  | .balanceOf => 0x70a08231
  | .allowance => 0xdd62ed3e
  | .approve => 0x095ea7b3
  | .transferFrom => 0x23b872dd
  | .transfer => 0xa9059cbb

def bucket : Nat → Option Method
  | 1 => some .approve
  | 2 => some .set_minter
  | 3 => some .totalSupply
  | 4 => some .transferFrom
  | 6 => some .decimals
  | 8 => some .mint
  | 14 => some .balanceOf
  | 15 => some .burnFrom
  | 18 => some .symbol
  | 21 => some .transfer
  | 27 => some .allowance
  | 28 => some .set_name
  | _ => none

def choose (tag : Nat) : Option Method :=
  if Indexed.slot tag = 0 then some (if tag = selector .name then .name else .minter)
  else bucket (Indexed.slot tag)

def dispatch (i : Input) := choose (Region.sig i)

def Accepts (m : Method) (i : Input) : Prop :=
  i.value = 0 ∧ size m ≤ i.data.length ∧ Region.sig i = methodID (method m).canonical

instance (m : Method) (i : Input) : Decidable (Accepts m i) := by
  unfold Accepts
  infer_instance

set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

theorem binding (m : Method) : selector m = methodID (method m).canonical ∧
    selector m % 256 ≠ 0 ∧ choose (selector m) = some m := by
  cases m <;> decide +kernel

theorem selected {m : Method} {i : Input} (h : Accepts m i) : dispatch i = some m := by
  rw [dispatch,h.2.2,← (binding m).1]
  exact (binding m).2.2

theorem unique {m n : Method} {i : Input} (p : Accepts m i) (q : Accepts n i) : m = n :=
  Option.some.inj ((selected p).symm.trans (selected q))

theorem checked (m : Method) (i : Input) :
    Indexed.invalid i (selector m) (size m) = 0 ↔ Accepts m i := by
  obtain ⟨id,last,_⟩ := binding m
  have enough : Region.sig i = selector m → 4 ≤ i.data.length := by
    intro eq
    by_cases h : i.data.length < 4
    · exact (last (eq ▸ Token.short i.data h)).elim
    · omega
  unfold Accepts Indexed.invalid
  rw [← id]
  dsimp only
  split <;> simp only [Nat.or_eq_zero_iff, Proof.xor_zero, Proof.flag_zero, Nat.not_lt] <;> grind

end FormalEVM.CurveLP
