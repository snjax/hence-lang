import Hence.Theory

/-! No way of moving value is forgotten: what a group gains, what everybody else gains and what the contract has more make 0. -/
open Hence.Core Spec

/-- info: 'Hence.Core.Spec.Life.conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Life.conserved
/-- info: 'Hence.Core.Spec.Request.conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Request.conserved

hence_import Nest from "core/theorems/ordinary/Nest.hence"
/-- For ether the law has no condition about the methods that are called. Only a call to the address 0 is left out, where nobody has code. -/
example (h : Life Nest.spec) (G : Group) (none_ : ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.to ≠ some ether) :
    h.gain G ether + h.gain (h.everybody.filter (· ∉ G)) ether + (h.entries.map (Entered.own h.me ether)).sum = 0 :=
  h.conserved G fun e m x k => .inl ⟨rfl,none_ e m x k⟩

/-! What `gain` can read is a transfer of one amount. Before the law was proved, all of these were on the list. -/
def declared (name : String) (inputs : List Slot) (view : Bool) : Signature :=
  {name, inputs, view, outputs := [{ty := .bool,wire := .bool}]}
def to_ : Slot := {ty := .address,wire := .address}
def amount : Slot := {ty := .uint,wire := .uint 256}
#guard (declared "transfer" [to_,amount] false).counted
#guard (declared "transferFrom" [to_,to_,amount] false).counted
#guard (declared "balanceOf" [to_] true).counted
#guard !(declared "transfer" [to_,{amount with count := some 2}] false).counted
#guard !(declared "transfer" [{to_ with count := some 1},amount] false).counted
#guard !(declared "transfer" [to_,amount] true).counted
#guard !(declared "transferFrom" [to_,to_,amount] true).counted
#guard !(declared "transfer" [to_,{amount with wire := .pair}] false).counted
#guard !(declared "transfer" [to_,{amount with wire := .bytes32}] false).counted
#guard !(declared "mint" [to_,amount] false).counted
