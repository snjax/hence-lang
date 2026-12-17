import FormalEVM.DSL.Protected
import FormalEVM.DSL.CurveLP
import FormalEVM.IR.Auto.Batch.ProtectedEntry
import FormalEVM.IR.Auto.Batch.LedgerClosure
import FormalEVM.CurveLP.Catalog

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

namespace TestProtected
open FormalEVM World IR.Auto.Batch JournalReplay

private def direct := Leaf.Ledger.headers FormalEVM.CurveLP.External.withKeys
private def nested := FormalEVM.CurveLP.External.entries
private def safe := protectedHeaders DSL.CurveLP.contract "issuer" direct

#guard direct.length == 13
#guard !safe direct false
#guard !protectedHeaders unguarded "issuer" direct direct true
#guard !safe (nested ++ [⟨"set_minter", [.scalar .address], [], false⟩]) false

-- Both checks apply to any actual key domain, independently of the reply and gas.
variable {d : Leaf.Ledger.Domain} {j : World.Execution.State} {f : World.Frame}
    {o : World.Execution.Outcome} {s t : DSL.State}

example (hit : allows direct f) (sender : f.sender.val ≠ s (.scalar "issuer"))
    (step : (FormalEVM.CurveLP.External.withKeys d).applied () j f o s t) :
    t (.scalar "issuer") = s (.scalar "issuer") :=
  protectedEntry (c := FormalEVM.CurveLP.External.withKeys d) (auth := true)
    (show safe direct true = true by native_decide) hit (fun _ => sender) step

example (hit : allows nested f)
    (step : (FormalEVM.CurveLP.External.withKeys d).applied () j f o s t) :
    t (.scalar "issuer") = s (.scalar "issuer") :=
  protectedEntry (c := FormalEVM.CurveLP.External.withKeys d) (auth := false)
    (show safe nested false = true by native_decide) hit (by simp) step

-- Two distinct names share the selector 0xca3b9186. Even when the writer
-- follows a harmless matching entry, an unguarded nested call must fail.
private def aliasHeader : Fixed.Header := ⟨"test24846", [.scalar .address], [], false⟩
private def writer : Fixed.Header := {aliasHeader with name := "test63680"}
private def renamed : Fixed.Header := {aliasHeader with name := "test24847"}
private def check := protectedHeaders
  {DSL.CurveLP.contract with methods := [{DSL.CurveLP.reassign with name := writer.name}]}
  "issuer" [aliasHeader, writer]

#guard EVM.methodID writer.canonical == 0xca3b9186
#guard EVM.methodID aliasHeader.canonical == EVM.methodID writer.canonical
#guard EVM.methodID renamed.canonical != EVM.methodID writer.canonical
#guard !check [aliasHeader] false
#guard check [aliasHeader] true
#guard check [renamed] false
#guard !check [renamed, aliasHeader] false
#guard check [] false

end TestProtected
