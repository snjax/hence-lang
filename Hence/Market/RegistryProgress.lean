import Hence.Market.ShareProgress
import Hence.Registry.Market

/-! Recover the address selected by an immutable registry or a recognized
    storage getter. Both paths follow the checked registryMatches input. -/
namespace Hence.Market.Replay.Next
open World World.Execution IR.Auto
set_option maxRecDepth 31000
attribute [local irreducible] run Wire.decode
variable {p : Process} {c : Registry.Config} {target asset : Address}

/-- A confirmed lookup can fail for lack of gas. Any returned address is
    fixed by the checked code and, for a getter, the selected storage cell. -/
theorem registryMatches.read (ok : registryMatches c p.journal target asset = true) :
    ∃ a, run (StaticRead.entry p target) (StaticRead.child p target (Exchange.Factory.query asset)) = some a ∧
      ∀ x, Wire.decode .address a.exit = .value x → x = (c.lookup asset.val).val := by
  simp only [registryMatches,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨valid,native⟩,installed | getter⟩ := ok
  · refine ⟨_,Registry.lookupCall (p:=p) valid installed native asset,?_⟩
    intro x dec
    unfold Registry.lookupReply at dec
    split at dec
    · simp [Wire.decode] at dec
    · exact Wire.Decoded.value.inj (dec.symm.trans (Registry.decodeAddress _))
  · cases pass : ReadWord.analyze (p.journal.ledger.code target) ⟨Exchange.Factory.query asset,0⟩ with
    | none => simp [pass] at getter
    | some b =>
      simp only [pass,Option.any_some,Bool.and_eq_true,beq_iff_eq] at getter
      have slot := getter.2
      refine ⟨_,ReadWord.sound (j:=StaticRead.entry p target)
        (f:=StaticRead.child p target (Exchange.Factory.query asset)) pass rfl native,?_⟩
      intro x dec
      unfold ReadWord.result at dec
      dsimp only at dec
      split at dec
      · simp [Wire.decode] at dec
      · change Wire.decode .address (.returned (EVM.write 32 (p.journal.ledger.state.current target b.key))) = _ at dec
        rw [slot,Registry.decodeAddress] at dec
        exact (Wire.Decoded.value.inj dec).symm

open Market.Exact

/-- Continue with the confirmed address, preserving the caller and ledger
    across the read. A failed child or an exhausted budget closes the frame. -/
theorem registryMatches.resume {j : State} {ret : Nat} {xs : List Nat}
    {cont : Process → Nat → Option Outcome} (ok : registryMatches c p.journal target asset = true)
    (done : ∀ q, q.env.owner = p.env.owner → q.journal.ledger = p.journal.ledger →
      snapshot q = snapshot p → Closed j (cont q (c.lookup asset.val).val)) :
    Closed j (Exact.registry j p target asset ret xs cont) := by
  let q := Find.ready p asset ret xs
  have kept : q.journal.ledger = p.journal.ledger := by
    have warm := congrArg Calls.Journal.ledger (patch_project p.journal p.env.owner)
    exact warm
  have found : registryMatches c q.journal target asset = true := by
    simpa only [registryMatches,kept] using ok
  obtain ⟨a,ran,unique⟩ := registryMatches.read (p:=q) found
  unfold Exact.registry
  dsimp only
  apply Closed.low
  split
  · exact .exception
  split
  · exact .rejected
  rw [ran,Option.bind_some]
  split
  next x reply =>
    rw [unique x reply]
    apply Closed.low
    let t := afterFind p target asset ret xs a (c.lookup asset.val).val
    have ledger : t.journal.ledger = p.journal.ledger := (StaticRead.ledger ran (ret::xs)).trans kept
    apply done t rfl ledger
    unfold snapshot
    rw [ledger]
    rfl
  all_goals exact .rejected

end Hence.Market.Replay.Next
