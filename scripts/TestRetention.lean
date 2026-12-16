import FormalEVM.IR.Auto.Retention

namespace FormalEVM.Tests.Retention
open DSL IR.Auto.Retention

def query : Method :=
  {name := "read", inputs := [.address], output := .uint, mutability := .view}
def first : Contract :=
  {name := "First", methods := [query],
   events := [⟨"Changed", [.uint, .uint], [true, false]⟩],
   errors := [⟨"Denied", [.address]⟩]}
def check (c : Contract) := c.valid && !abi ⟨first,[]⟩ ⟨c,[]⟩

example : abi ⟨first,[]⟩ ⟨first,[]⟩ = true := by decide
example : check {first with methods := []} = true := by decide
example : check {first with methods := [{query with inputs := [.uint]}]} = true := by decide
example : check {first with methods := [{query with mutability := .nonpayable}]} = true := by decide
example : check {first with methods := [{query with output := .unit}]} = true := by decide
example : abi ⟨first,["read"]⟩ ⟨first,[]⟩ = false := by decide
example : check {first with events := [⟨"Changed",[.uint,.uint],[false,true]⟩]} = true := by decide
example : check {first with errors := [⟨"Denied",[.uint]⟩]} = true := by decide
example : abi ⟨first,[]⟩ ⟨{first with methods := [query,query]},[]⟩ = false := by decide
example : behavior first {first with transient := true} = false := by decide
example : behavior first {first with methods := [{query with result := .lit 2}]} = false := by decide
example : behavior {first with addresses := ["owner"]} first = false := by decide
example : behavior {first with invariants := [.holds (.lit 1)]} first = false := by decide

end FormalEVM.Tests.Retention
