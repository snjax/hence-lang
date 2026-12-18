import FormalEVM.IR.FixedTail

/-! A structural policy on the bytecode of ordinary fixed-width endpoints.
    The complementary semantic obligation is Batch.Isolated, including the
    observations of failing/reverted executions. Flash uses its own policy. -/
namespace FormalEVM.IR.FixedEntry
open EVM DSL.Fixed

namespace Interaction

/-- An unlocked read may only inspect a clean snapshot. A callback-capable
    write must use the entry gate. A local action needs no exclusion. -/
structure Phase where
  held : Bool := false
  changed : Bool := false
  snapshot : Bool := false

def check (code : Bytes) (size : Nat) (guarded : Bool) :
    Nat → Nat → TailCheck.Stack → Phase → Bool
  | 0, _, _, _ => false
  | fuel+1, pc, xs, s =>
    let op := (code[pc]?.getD 0).toNat
    let go := fun t => TailCheck.branch code size pc op xs
      (fun next ys => check code size guarded fuel next ys t)
    match op with
    | 0x00 | 0xf3 => !s.held
    | 0x55 => !s.snapshot && go {s with changed := true}
    | 0x5d =>
      -- Also allow the compiler's zero-to-zero static-context check.
      match xs with
      | some 0 :: some 1 :: _ =>
        guarded && !s.held && !s.snapshot && go {s with held := true}
      | some 0 :: some 0 :: _ => !s.snapshot && go {s with held := false}
      | _ => false
    | 0xf1 => s.held && go s
    | 0xfa => if s.held then go s else !s.changed && go {s with snapshot := true}
    | _ => if 0xa0 ≤ op ∧ op ≤ 0xa4 then !s.snapshot && go {s with changed := true}
           else go s

def all (code : Bytes) (rows : List Row) (guarded : Bool) (fuel : Nat) :=
  rows.all fun r => check code r.2 guarded fuel (Bucket.body r.1.pc r.2) [] {}

end Interaction

/-- Always bind the scan to the complete checked dispatch table, including
    the presence or absence of the transient gate. -/
def Interactions (code : Bytes) (headers : List Header) : Prop :=
  ∃ plan rows guarded fuel, Checked code plan headers rows guarded ∧
    Interaction.all code rows guarded fuel = true

theorem Checked.interactions {code : Bytes} {headers : List Header} {plan : Bucket.Plan}
    {rows : List Row} {guarded : Bool} {fuel : Nat} (checked : Checked code plan headers rows guarded)
    (body : Interaction.all code rows guarded fuel = true) : Interactions code headers :=
  ⟨plan,rows,guarded,fuel,checked,body⟩

end FormalEVM.IR.FixedEntry
