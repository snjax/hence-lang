import FormalEVM.IR.Auto.ServiceEquiv

namespace TestServiceEquiv
open FormalEVM DSL DSL.Service

private def a : Action := .rule ⟨[],.require (.ne .sender (.addr 0)) none⟩
private def b : Action := .rule ⟨[],.check (.div (.lit 1) (.scalar "units"))⟩
private def denied : Action := .rule ⟨[],.require (.boolean false) (some ⟨"Denied",[],[]⟩)⟩
private def payment : Action := .send .sender (.lit 1)
private def call : Action :=
  .rule ⟨[], .call ⟨.sender,⟨"read",[],.uint,.view⟩,[],.abi,.closed⟩⟩

private def entry (xs : List Action) : Entry :=
  ⟨"take",[],[.uint],true,
    .branch [] (.eq .sender (.addr 10)) (.finish xs [.lit 1]) (.finish [] [.lit 0])⟩

private def service (xs : List Action) : Program :=
  {base := {contract := {
     name := "Conditional", methods := [], errors := [⟨"Denied",[]⟩], scalars := ["units"]}}
   methods := [entry xs], receive := some (.finish xs [])}

private def accept (xs ys : List Action) := Service.Equivalence.check (service xs) (service ys)

#guard accept [a,b] [b,a,b]
#guard accept [a,b,call,a,b] [b,a,call,b,a]
#guard accept [a,b,payment] [b,a,payment]
#guard accept [a,b,denied] [b,a,denied]
#guard !accept [a,b] [a]
#guard !accept [a,call,b] [a,b,call]
#guard !accept [a,payment,b] [a,b,payment]
#guard !accept [a,denied,b] [a,b,denied]

private def base := service [a,b]
private def differs (p : Program) := p.valid && !Service.Equivalence.check base p

#guard differs {base with receive := none}
#guard differs {base with receive := some (.finish [a] [])}
#guard differs {base with methods := [{entry [a,b] with payable := false}]}
#guard differs {base with methods := [{entry [a,b] with inputs := [.uint]}]}
#guard differs {base with methods := [{entry [a,b] with name := "other"}]}
#guard differs {base with methods := []}
#guard differs {base with methods := [{entry [a,b] with body := .finish [a,b] [.lit 2]}]}
#guard differs {base with methods := [{entry [a,b] with body := .finish [a,b] [.sender], outputs := [.address]}]}
private def invalid := service [.rule ⟨[],.require (.lit 1) none⟩]
#guard !Service.Equivalence.check invalid invalid
#print axioms FormalEVM.DSL.Service.Equivalence.accepted
end TestServiceEquiv
