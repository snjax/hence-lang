import FormalEVM.DSL.Protected
import FormalEVM.DSL.CurveLP

open FormalEVM.DSL

-- Test the whole interface, including the two string getters handled by Bounded.
#guard CurveLP.program.abi.functions.length == 14
#guard CurveLP.program.abi.functions.all fun m =>
  CurveLP.contract.protects "issuer" m.name true &&
    (CurveLP.contract.protects "issuer" m.name false == (m.name != "set_minter"))
#guard CurveLP.contract.protects "issuer" CurveLP.rename.method.name false
#guard !(CurveLP.contract.protects "tokenName" CurveLP.rename.method.name true)
#guard CurveLP.contract.protects "issuer" "unknown" false

private def unguarded : Contract :=
  { CurveLP.contract with methods := CurveLP.contract.methods.map fun m =>
      if m.name == "set_minter" then { m with body := m.body.drop 1 } else m }

#guard unguarded.valid
#guard !(unguarded.protects "issuer" "set_minter" true)

-- The role and method names are arbitrary. Neither a conditional check nor a
-- check of a different field is evidence of the required sender restriction.
private def book (guardField : String) (guards : List Expr := []) : Contract :=
  { name := "Book", addresses := ["curator", "editor"],
    methods := [{ name := "rotate", inputs := [.address], output := .unit,
                  mutability := .nonpayable,
                  body := [⟨guards, .require (.eq .sender (.scalar guardField)) none⟩,
                           ⟨[], .write (.scalar "curator") (.assign (.arg 0))⟩] }] }

#guard (book "curator").valid
#guard (book "curator").protects "curator" "rotate" true
#guard !((book "curator").protects "curator" "rotate" false)
#guard (book "curator").protects "editor" "rotate" false
#guard !((book "editor").protects "curator" "rotate" true)
#guard !((book "curator" [.boolean false]).protects "curator" "rotate" true)
