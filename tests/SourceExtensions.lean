import FormalEVM.DSL.Bounded.Source
import FormalEVM.DSL.Service.Source

open FormalEVM.DSL

private def bytes (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat

private def checkSame {α : Type} [DecidableEq α] (a b : Except String α) : IO Unit := do
  match a,b with
  | .ok x,.ok y => unless x == y do throw (IO.userError "wrong expression expansion")
  | .error e,_ | _,.error e => throw (IO.userError e)

private def checkBound {α : Type} (result : Except String α) : IO Unit := do
  match result with
  | .error "expanded contract exceeds 131072 work units" => pure ()
  | .error e => throw (IO.userError e)
  | .ok _ => throw (IO.userError "accepted unbounded expansion")

private def service : IO Unit := do
  let base : Service.Imports := {
    source := bytes "contract Base {
      state count: Nat
      formula scale(x: Nat) = x * 3
      transition save(n: Nat) { count = n }
      external view read() = count
    }"
    base := {ambient := true}, interfaces := []}
  let parse := fun body => Service.parse (bytes ("extend Base { " ++ body ++ " }")) base
  checkSame (parse "external store(g: Nat) = save(scale(g + 1))")
    (parse "external store(g: Nat) = save((g + 1) * 3)")
  checkSame (parse "external pay(g: Nat) { if scale(g) > 0 { send(msg.sender, scale(g)) } }")
    (parse "external pay(g: Nat) { if g * 3 > 0 { send(msg.sender, g * 3) } }")
  -- An empty body would not be caught by a bound on the final AST alone.
  let chain := "transition t0() { } " ++ String.join ((List.range 31).map fun k =>
    s!"transition t{k+1}() " ++ "{ " ++ s!"t{k}() t{k}() " ++ "} ")
  checkBound (parse (chain ++ "external f() = t31()"))

private def linked : IO Unit := do
  let api : Interface := ⟨[⟨"send",[.address,.uint],.bool,.nonpayable⟩],[],[]⟩
  let imports : Source.Imports := {interfaces := [("Payment",api)],links := [("token",17)]}
  let parse := fun argument => Source.parse (bytes ("contract Router {
      endpoint Money using Payment
      links distinct { token: Money }
      formula scale(x: Nat) = x * 3
      external settle(n: Nat) { require call token.send(msg.sender, " ++ argument ++ ") }
    }")) imports
  checkSame (parse "scale(n + 1)") (parse "(n + 1) * 3")
  for bad in ["scale(msg.sender)", "scale(n, 2)", "scale(n) + true"] do
    if (parse bad).toOption.isSome then throw (IO.userError "accepted invalid ABI argument")

private def bounded : IO Unit := do
  let parse := fun body => Bounded.parse (bytes ("contract C {
    state title: String[32]
    state count: Nat
    formula scale(x: Nat) = x * 3 " ++ body ++ " }")) []
  checkSame (parse "constructor(n: Nat) { count = scale(n) }
      external view label() = title external view read() = scale(count)")
    (parse "constructor(n: Nat) { count = n * 3 }
      external view label() = title external view read() = count * 3")
  -- These sections are individually within budget. The dynamic initializer
  -- and ordinary methods must charge the very same expansion counter.
  let defs := "formula d0(x: Nat) = x " ++ String.join ((List.range 9).map fun k =>
    s!"formula d{k+1}(x: Nat) = d{k}(x) + d{k}(x) ")
  let init := String.join ((List.range 64).map fun k => s!"let a{k} = d9(n) ")
  let methods := String.join ((List.range 64).map fun k => s!"external pure v{k}(x: Nat) = d9(x) ")
  checkBound (parse (defs ++ "constructor(n: Nat) { " ++ init ++ "} " ++ methods))

def main : IO Unit := do
  service
  linked
  bounded
  IO.println "Service and bounded-source formula expansion and shared work limits passed"
