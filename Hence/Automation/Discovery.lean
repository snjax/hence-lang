import Hence.DSL.Source.CheckedUpdate
import Hence.DSL.Fixed.Source
import Hence.DSL.Inventory.Source
import Hence.DSL.Ledger.Core
import Hence.IR.Auto.Export
import Hence.DSL.LibraryForward
import Hence.Proof.ViewRouter.Report
import Lean.Data.Json

/- Select the most specific recognized source language. Discovery is advisory.
   The selected package checker parses and verifies the original bytes again. -/
open Hence.DSL Lean

namespace Hence.Automation.Discovery

/-- Only plain scalar Auto carries a parsed contract for a diagnostic probe.
    Book fallbacks and factories keep their own entry semantics. -/
structure Selection where
  info : Json
  scalarContract : Option Contract := none

private instance : Coe Json Selection := ⟨fun info => {info}⟩

private def profile (engine name : String) (methods : List String)
    (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("engine", toJson engine), ("name", toJson name), ("methods", toJson methods)] ++ extra)

private def scalar (raw : List Nat) (candidate : Bool) (p : Source.Program)
    (entry : Option Method := none) : Json :=
  let extra := if candidate then
    [("candidate", Json.mkObj [("raw", toJson raw),
      ("parsed", Hence.IR.Auto.exportJson p entry)])] else []
  profile "auto" p.contract.name (p.contract.methods.map (·.name)) extra

def discover (raw : List Nat) (candidate indexed : Bool) : Selection :=
  match Checked.parse raw with
  | .ok s => profile "checked" s.contract [s.method]
  | .error arithmetic =>
    match Checked.Solver.parse raw with
    | .ok s => profile "solver" s.contract [s.method]
        [("limit", toJson s.limit), ("epsilon", toJson s.epsilon)]
    | .error solver =>
      match Source.Prepared.parse raw with
      | .ok s => profile "prepared" s.contract [s.method]
          [("limit", toJson s.limit), ("epsilon", toJson s.epsilon)]
      | .error prepared =>
        match Source.Pipeline.parse raw with
        | .ok s => profile "pipeline" s.contract [s.method] [("stages", toJson s.stages.length)]
        | .error pipeline =>
          match Source.CheckedUpdate.parse raw with
          | .ok s => profile "update" s.contract [s.method] [("stages", toJson s.stages.length),
              ("fields", toJson s.fields), ("writes", toJson (s.writes.map Prod.fst)),
              ("timed", toJson s.timed)]
          | .error update =>
            match Inventory.parse raw with
            | .ok s => profile "inventory" s.name (s.methods.map (·.name))
            | .error inventory =>
              match Source.parse raw with
              | .error e =>
                match Source.Factory.parse raw with
                | .ok f =>
                  if indexed && !f.program.contract.relations.isEmpty then
                    Json.mkObj [("factoryIndex", scalar raw true f.program f.entry)]
                  else match HenceSourceBook.lower f with
                  | .ok model => profile "book" f.program.contract.name (model.rows.map (·.name))
                      [("staticExceptions",toJson model.staticExceptions)]
                  | .error why =>
                    -- Never route an unsupported constructor into scalar Auto.
                    if f.program.contract.relations.isEmpty then scalar raw candidate f.program f.entry
                    else Json.mkObj [("unsupportedBook", toJson why)]
                | .error _ =>
                  match StaticForward.parse raw with
                  | .ok s =>
                    let mode := match s.mode with
                      | .abi => "abi"
                      | .assumed _ => "assumed"
                      | .certified => "certified"
                    let details := match ViewRouter.readViews raw with
                      | .ok g => [("evidence", ViewRouter.report g)]
                      | .error _ => []
                    profile "static" s.name [s.method]
                      ([("mode",toJson mode),("peer",toJson s.target),("arity",toJson s.arity)] ++ details)
                  | .error forward =>
                    match LibraryForward.parse raw with
                    | .ok s => profile "static" s.name s.methods
                        [("mode",toJson "certified"),("peer",toJson s.target),("arity",toJson 2),
                         ("evidence",ViewRouter.report (ViewRouter.description raw))]
                    | .error library =>
                      match ViewRouter.parse raw with
                      | .ok g => profile "static" g.name (g.rows.map (·.method))
                          [("mode",toJson (if g.linked then "paired" else "views")),
                           ("peer",toJson g.target),("evidence",ViewRouter.report g)]
                      | .error group => Json.mkObj [("error", toJson e), ("checked", toJson arithmetic),
                          ("solver", toJson solver), ("prepared", toJson prepared), ("pipeline", toJson pipeline),
                          ("update", toJson update), ("inventory", toJson inventory),
                          ("static", toJson (forward ++ " / " ++ library ++ " / " ++ group))]
              | .ok p =>
                match Ledger.recognize p with
                | .ok d => profile "ledger" d.name (d.rows.map (·.name))
                | .error why =>
                  if p.contract.relations.isEmpty then
                    {info := scalar raw candidate p, scalarContract := some p.contract}
                  else Json.mkObj [("unsupportedBook", toJson why), ("indexed", scalar raw true p)]

end Hence.Automation.Discovery
