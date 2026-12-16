import FormalEVM.Market.Replay

/-! Reduce successful service dispatch to the roles of a certified image.
    The selector and decoded words come from the translated source, even
    when the methods have been renamed or reordered. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full DSL.Service
open ServiceReplay (Protection)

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

/-- The reporter projects the same total callback policy as the proof. -/
def Role.protection : Role → Protection
  | .getter _ | .update _ | .routed _ | .direct _ | .liquidity _ => .gated
  | .quote _ => .snapshot

/-- These roles have a certificate for every exit, even when gas runs
    out after a nested call. The evaluator also drives the coverage report. -/
def Role.allExits : Role → Bool
  | .getter _ | .update _ | .quote _ => true
  | .direct _ | .routed _ | .liquidity _ => false

def Witness.selected (w : Witness) : World.Frame → Option Role :=
  Protection.dispatch w.roles w.describe some none

def Witness.protection (w : Witness) (f : World.Frame) : Protection :=
  ((w.selected f).map Role.protection).getD .gated

def Witness.allExits (w : Witness) (f : World.Frame) : Bool :=
  ((w.selected f).map Role.allExits).getD false

theorem Checked.selected (h : Checked actions boot body base total w)
    (src : Translation actions imports p) {f : World.Frame}
    (ok : ¬ ServiceReplay.denied p (World.Pure.input f)) :
    (f.data = [] ∧ w.selected f = none) ∨
      ∃ r ∈ w.roles, Chosen p (World.Pure.input f) (w.describe r) ∧ w.selected f = some r := by
  rcases (h.dispatch src).2 (World.Pure.input f) with invalid | ⟨empty,_⟩ | ⟨r,mem,xs,key,long,hit,dec,uniq,_⟩
  · simp [ServiceReplay.denied,invalid] at ok
  · change f.data = [] at empty
    exact .inl ⟨empty,by simp [Witness.selected,Protection.dispatch,empty]⟩
  · exact .inr ⟨r,mem,⟨hit,long,xs,key,dec⟩,Protection.matched some none (f:=f) long mem hit uniq⟩

/-- A single dispatch inversion recovers both the selected method and its
    reentry policy, regardless of whether its execution later succeeds. -/
theorem Checked.select (h : Checked actions boot body base total w)
    (src : Translation actions imports p) {f : World.Frame}
    (ok : ¬ ServiceReplay.denied p (World.Pure.input f)) :
    (f.data = [] ∧ w.protection f = .gated) ∨
      ∃ r ∈ w.roles, Chosen p (World.Pure.input f) (w.describe r) ∧ w.protection f = r.protection := by
  rcases h.selected src ok with ⟨empty,row⟩ | ⟨r,mem,c,row⟩
  · exact .inl ⟨empty,by rw [Witness.protection,row]; rfl⟩
  · exact .inr ⟨r,mem,c,by rw [Witness.protection,row]; rfl⟩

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
