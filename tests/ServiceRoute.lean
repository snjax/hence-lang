import FormalEVM.Exchange.Peer

open FormalEVM EVM
open FormalEVM.DSL.Service
open FormalEVM.DSL.Exchange.Full (program)
open FormalEVM.IR.ServiceRoute
open FormalEVM.Examples.ExchangeRouter (plan)

#print axioms IR.ServiceRoute.decode_iff
#print axioms IR.ServiceRoute.args_iff
#print axioms IR.ServiceRoute.singleton_iff
#print axioms IR.ServiceRoute.decodes_iff
#print axioms IR.ServiceRoute.invalid_iff
#print axioms IR.ServiceRoute.miss
#print axioms IR.ServiceRoute.refused
#print axioms Exchange.Service.linked
#print axioms Exchange.Service.decodes
#print axioms Exchange.Service.start
#print axioms Exchange.Service.Full.linked
#print axioms Exchange.Service.Full.preserves
#print axioms Exchange.Service.Full.decodes
#print axioms Exchange.Service.Full.selected
#print axioms Exchange.Service.Full.enter
#print axioms Exchange.Service.Full.receive
#print axioms Exchange.Service.Full.invalid
#print axioms IR.ServiceRoute.arguments
#print axioms IR.ServiceRoute.agrees
#print axioms IR.ServiceRoute.edge_iff
#print axioms Exchange.Service.Full.peer
#print axioms Exchange.Service.Full.native

private def ensure (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def check (ep : Endpoint) : IO Unit := do
  let args := (List.range ep.types.length).map Nat.succ
  let data := write 4 (tag ep) ++ args.flatMap (write 32)
  let some arm := IR.Bucket.select plan ⟨data,0⟩ | throw (IO.userError ep.canonical)
  ensure (arm.tag == tag ep) ("selector " ++ ep.canonical)
  for suffix in [[],[0xff,0x01]] do
    ensure (route program ⟨data ++ suffix,0⟩ == (.named ep.name,args))
      ("route " ++ ep.canonical)
  ensure (route program ⟨data.dropLast,0⟩ == (.invalid,[])) ("short " ++ ep.canonical)
  for ty in ep.types, j in [0:ep.types.length] do
    if ty == .address then
      let dirty := write 4 (tag ep) ++ (args.set j (2^160)).flatMap (write 32)
      ensure (IR.Bucket.select plan ⟨dirty,0⟩ == some arm) ("arm " ++ ep.canonical)
      ensure (route program ⟨dirty,0⟩ == (.invalid,[])) ("address " ++ ep.canonical)

def main : IO Unit := do
  ensure (program.endpoints.length == 34) "exchange method count"
  for ep in program.endpoints do check ep
  ensure (route program ⟨[],7⟩ == (.empty,[])) "receive"
  for data in [[0xaa],[0xaa,0xbb],[0xaa,0xbb,0xcc],[0,0,0,0],[255,255,255,255]] do
    ensure (route program ⟨data,1⟩ == (.invalid,[])) "unexpected fallback"
  ensure (program.route (fun _ => 0) [0,0,0,0] == (.invalid,[])) "ambiguous selector"
  for (ty,bound) in [(DSL.Ty.uint8,256),(DSL.Ty.bool,2),(DSL.Ty.address,2^160)] do
    let word := fun n => (write 32 n).map UInt8.toNat
    ensure (decode [ty] (word bound) == none) "dirty word"
    ensure (decode [ty] (word (bound - 1)) == some [bound-1]) "clean word"
  IO.println "34 methods, trailing data, dirty words, truncation, unknown, collision and receive OK"
