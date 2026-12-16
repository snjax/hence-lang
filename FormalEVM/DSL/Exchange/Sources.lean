import FormalEVM.DSL.Exchange.Actions

namespace FormalEVM.DSL.Exchange.Full

/-- The public interfaces and payable flags belong to the profile. Both
    implementation units are supplied by the user, including inherited LP. -/
def dependencies (lp exchange : List Nat) : Service.Imports :=
  {imports with source := exchange, base := {Exchange.imports with base := some lp}}

/-- Equal elaborations permit reusing the existing replay stages. Checking
    the service too matters: lexical transitions are expanded at each use,
    and a standalone method table need not mention every transition. -/
structure Sources (lp exchange actions : List Nat) : Prop where
  token : Source.Translation lp LP.program
  market : Source.Translation exchange Exchange.program (dependencies lp exchange).base
  linked : (Service.parse actions (dependencies lp exchange)).toOption =
    (Service.parse actions imports).toOption

theorem Sources.reference (actions : List Nat) : Sources LP.raw Exchange.raw actions :=
  ⟨LP.translated, Exchange.translated, rfl⟩

theorem Sources.translation {lp exchange actions : List Nat} (h : Sources lp exchange actions)
    {p : Service.Program} :
    Service.Translation actions (dependencies lp exchange) p ↔ Service.Translation actions imports p :=
  ⟨fun s => ⟨h.linked.symm.trans s.decoded⟩, fun s => ⟨h.linked.trans s.decoded⟩⟩

/-- Planner diagnostics only. The public theorem requires Sources and
    successful translation independently of this check. -/
def elaborateSources (lp exchange actions : List Nat) : Except String Service.Program := do
  let deps := dependencies lp exchange
  let token ← Source.parse lp
  unless token = LP.program do throw "unsupported LiquidityToken.fem model"
  let market ← Source.parse exchange deps.base
  unless market = Exchange.program do throw "unsupported Exchange.fem model"
  let service ← Service.parse actions deps
  unless (Service.parse actions imports).toOption = some service do
    throw "unsupported change to transitions used in ExchangeActions.fem"
  return service

end FormalEVM.DSL.Exchange.Full
