import FormalEVM.Market.Replay

/-! Reduce successful service dispatch to the roles of a certified image.
    The selector and decoded words come from the translated source, even
    when the methods have been renamed or reordered. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full DSL.Service

structure Chosen (p : Program) (i : EVM.Input) (e : Endpoint) : Prop where
  hit : Region.sig i = ServiceRoute.tag e
  long : 4 ≤ i.data.length
  args : ∃ xs, ServiceRoute.route p i = (.named e.name,xs) ∧
    decode e.types ((i.data.drop 4).map UInt8.toNat) = some xs

theorem Witness.member {w : Witness} {r : Role} (mem : r ∈ w.roles) :
    match r with
    | .getter m => m ∈ GetterReplay.methods
    | .update m => m ∈ UpdateReplay.methods
    | .quote q => q ∈ w.quotes
    | .direct t => t ∈ w.trades
    | .routed t => t ∈ w.hops
    | .liquidity _ => True := by
  cases r <;> simp [roles] at mem ⊢ <;> assumption

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : Program} {i : EVM.Input} {m : Exchange.Method}

theorem Checked.select (h : Checked actions boot body base total w)
    (src : Translation actions imports p) (ok : ¬ ServiceReplay.denied p i) :
    i.data = [] ∨ ∃ r ∈ w.roles, Chosen p i (w.describe r) := by
  rcases (h.dispatch src).2 i with invalid | ⟨empty,_⟩ | ⟨r,mem,xs,key,long,hit,dec,_⟩
  · simp [ServiceReplay.denied,invalid] at ok
  · exact .inl empty
  · exact .inr ⟨r,mem,hit,long,xs,key,dec⟩

/-- Inherited endpoints are nonpayable. Membership in the parsed base is
    enough to rule out value, independently of any additional methods. -/
theorem Chosen.decodeInherited {d : DSL.Method} (c : Chosen p i (ServiceRoute.endpoint d))
    (ok : ¬ ServiceReplay.denied p i) (mem : d ∈ p.base.contract.methods) :
    StaticABI.Decodes d i := by
  obtain ⟨xs,key,dec⟩ := c.args
  obtain ⟨size,typed,_⟩ := (ServiceRoute.args_iff (d := d) c.long).mp dec
  have closed : p.payable d.name = false := by
    unfold Program.payable
    cases eq : p.base.contract.method d.name with
    | some => rfl
    | none => exact False.elim (List.find?_eq_none.mp eq d mem (by simp))
  have zero : i.value = 0 := by
    simp only [ServiceReplay.denied,key] at ok
    exact Decidable.byContradiction fun sent => ok ⟨closed,sent⟩
  exact ⟨c.hit,⟨zero,size⟩,typed⟩

private theorem baseMember {ms : List Exchange.Method}
    (src : Translation actions imports p) (parsed : GetterReplay.source ms actions = true)
    (mem : m ∈ ms) : Exchange.method m ∈ p.base.contract.methods := by
  unfold GetterReplay.source at parsed
  rw [ServiceReplay.translated src] at parsed
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp parsed).2 _ mem)

theorem Checked.decodeGetter (h : Checked actions boot body base total w)
    (src : Translation actions imports p) (ok : ¬ ServiceReplay.denied p i)
    (mem : m ∈ GetterReplay.methods) (c : Chosen p i (w.describe (.getter m))) :
    Exchange.Decodes m i :=
  c.decodeInherited ok (baseMember src h.views.parsed mem)

theorem Checked.decodeUpdate (h : Checked actions boot body base total w)
    (src : Translation actions imports p) (ok : ¬ ServiceReplay.denied p i)
    (mem : m ∈ UpdateReplay.methods) (c : Chosen p i (w.describe (.update m))) :
    Exchange.Decodes m i :=
  c.decodeInherited ok (baseMember src h.updates.parsed mem)

end FormalEVM.Market.Replay
