import FormalEVM.Token.Portfolio

/-! Translate the raw SSTORE bound into a bound on named token cells.
    A tracked cell only needs separation from this call's write targets. -/
namespace FormalEVM.Token.Fixed
open World World.Execution World.Execution.Transfer
set_option maxRecDepth 16000
attribute [local irreducible] EVM.keccak EVM.methodID

/-- The implicit spender is the owner of the calling frame. Both balance
    keys may denote the same address. -/
def Targets (p : Process) (r : Request) (k : Cell) : Prop :=
  match r with
  | .transfer dst _ => k = .balance p.env.owner.val ∨ k = .balance dst.val
  | .transferFrom src dst _ => k = .balance src.val ∨ k = .balance dst.val ∨
      k = .allowance src.val p.env.owner.val

variable {spec : DSL.Contract} {keys : Scope} {token : Address} {s : DSL.State}
  {p : Process} {r : Request} {out : DSL.Outcome} {next : DSL.State}
  {bill : TransferBill} {k : Cell}

private theorem same (src : Cell) (apart : Apart keys src)
    (tracked : keys k) (eq : k.slot = src.slot) : k = src := by
  apply Eq.symm
  apply Cell.key_inj
  apply Classical.byContradiction
  intro ne
  exact apart k tracked ne eq

theorem TransferScope.slot (scope : TransferScope keys p r) (tracked : keys k) :
    TransferWrites p r k.slot ↔ Targets p r k := by
  cases r with
  | transfer dst n =>
    change Move.Layout keys p.env.owner.val dst.val at scope
    constructor
    · rintro (a|b)
      · exact .inl (same _ scope.debit tracked a)
      · exact .inr (same _ scope.credit tracked b)
    · rintro (rfl|rfl)
      · exact .inl rfl
      · exact .inr rfl
  | transferFrom src dst n =>
    obtain ⟨layout,_,allowance⟩ := scope
    constructor
    · rintro (a|b|c)
      · exact .inl (same _ layout.debit tracked a)
      · exact .inr (.inl (same _ layout.credit tracked b))
      · exact .inr (.inr (same _ allowance tracked c))
    · rintro (rfl|rfl|rfl)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

/-- The physical cell and its DSL value agree on both sides of the CALL.
    Outside the target set the value is identical at both checkpoints. -/
theorem Attached.cell (a : Attached spec keys token p.journal s)
    (h : TransferReport spec keys p token r s out next bill) (scope : TransferScope keys p r)
    (rest : List Nat) (tracked : keys k) (outside : ¬Targets p r k) :
    (bill.afterCall p token r rest).journal.ledger.state.current token k.slot =
        p.journal.ledger.state.current token k.slot ∧
      bill.state p token s next k.key = s k.key := by
  have eq := h.frame rest k.slot (fun w => outside ((scope.slot tracked).mp w))
  have prior := a.matchesState k tracked
  have later := (a.after h rest).matchesState k tracked
  exact ⟨eq,later.symm.trans (eq.trans prior)⟩

theorem Attached.allowance (a : Attached spec keys token p.journal s)
    (h : TransferReport spec keys p token r s out next bill) (scope : TransferScope keys p r)
    {owner spender : Nat} (tracked : keys (.allowance owner spender))
    (outside : ∀ src dst n, r = .transferFrom src dst n →
      owner ≠ src.val ∨ spender ≠ p.env.owner.val) :
    bill.state p token s next (.relation "limit" owner spender) =
      s (.relation "limit" owner spender) := by
  refine (a.cell h scope [] tracked ?_).2
  cases r with
  | transfer => simp [Targets]
  | transferFrom src dst n =>
    specialize outside src dst n rfl
    simp only [Targets,reduceCtorEq,false_or,Cell.allowance.injEq]
    exact fun ⟨x,y⟩ => outside.elim (· x) (· y)

theorem Attached.balance (a : Attached spec keys token p.journal s)
    (h : TransferReport spec keys p token r s out next bill) (scope : TransferScope keys p r)
    {owner : Nat} (tracked : keys (.balance owner))
    (outside : match r with
      | .transfer dst _ => owner ≠ p.env.owner.val ∧ owner ≠ dst.val
      | .transferFrom src dst _ => owner ≠ src.val ∧ owner ≠ dst.val) :
    bill.state p token s next (.field "balance" owner) = s (.field "balance" owner) := by
  refine (a.cell h scope [] tracked ?_).2
  cases r <;> simp only [Targets,reduceCtorEq,or_false,Cell.balance.injEq] <;>
    exact fun eq => eq.elim outside.1 outside.2

end FormalEVM.Token.Fixed
