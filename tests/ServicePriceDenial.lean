import FormalEVM.IR.Auto.ServiceTradeRefusal

open FormalEVM World World.Execution IR IR.Auto
open ServicePriceDenial ServicePriceLimits ServiceTradeEntry

#print axioms ServiceTradeRefusal.certify
#print axioms answered
#print axioms priced_denied
#print axioms denied

-- A real child returns balanceOf = 100, for 16 gas. The read must
-- remain visible, and the transient lock must disappear on failure.
private def initial (value : Nat) : State :=
  {ledger := {state := {current := fun _ _ => 21},
              balance := fun _ => 100 + value,
              code := fun a => if a.val == 21 then [0x60,100,0x5f,0x52,0x60,32,0x5f,0xf3] else []}}

private def check (call : ServiceTradeEntry.Call) (strictTag : Nat)
    (data : Bytes) (value x : Nat) (deny := true) : Bool := Id.run do
  let limits : Targets := ⟨30,31,32,fun _ _ => ⟨fun tag empty => empty || tag == strictTag,17⟩⟩
  let j := initial value
  let atGas := fun g => start j ⟨20,20,12,value,data,g,false⟩
  let v := snapshot (atGas 0)
  let t := trade call v
  let .success quoted := ServiceQuoteResult.quote v t.direction t.exact 100 | return false
  if quoted != x then return false
  let blocked := match (choice limits call v x).2 with
    | .denied => true
    | _ => false
  -- The fee hypothesis in the exported certificate must have an instance
  -- for every expected refusal, and none for the successful control.
  let charge := ServiceTradeRefusal.refusalFee limits call v 3 70
  for bad in [Exit.refused, .exception, .reverted (EVM.write 32 100), .returned (EVM.write 31 100)] do
    if charge bad != some 32 then return false
  let failed := ServicePriceInputs.charge 3 70 t.direction t.exact (.failure .empty)
  if charge (.returned (EVM.write 32 0)) != some (38 + (failed + 5)) then return false
  let quotedCost := charge (.returned (EVM.write 32 100))
  if !deny then return !blocked && quotedCost.isNone
  if !blocked then return false
  let site : ServiceReserve.Site := ⟨4,16⟩
  let head := (stack call v).head!
  let xs := (stack call v).tail
  let p := ServiceReserve.atQuery (atGas 0) 49 site head xs
  let read := 122 + Market.Query.fee p + StaticRead.fee (Market.Query.ready p) 21 + 16
  let price := ServicePriceInputs.charge 3 70 t.direction t.exact (.success x)
  let full := read + 38 + cost limits call v 3 70 x
  if quotedCost != some (full - read) then return false
  let k := ServiceSettlement.outcome [] ⟨[],{},[],[]⟩ [] 3 limits 0 0 0 0 0 0 j 21 12
    t.direction t.exact t.limit
  let checkGas := fun g exit left => Id.run do
    let some o := ServiceQuoteResult.outcome j (atGas g) 21 49 3 70 site 90
        t.direction t.exact head xs k | return false
    let [obs] := o.observed | return false
    return o.exit == exit && o.gasLeft == left && o.pending.ledger.state.transient 20 0 == 0 &&
      ServiceReserveHistory.matched 20 21 100 obs
  let model := ServiceTradeHistory.model limits call v (fun _ => 21)
  let ans := DSL.Service.Answer.abi (.returned 100)
  let some (out,_) := model [ans] | return false
  return out == ⟨.failure .empty,[ServiceReserveHistory.effect 20 21 100]⟩ &&
    (model [ans,ans]).isNone &&
    checkGas (read+37) .exception 0 && checkGas (read+38+price-1) .exception 0 &&
    checkGas (full-1) .exception 0 && checkGas full (.reverted []) 0 &&
    checkGas (full+5) (.reverted []) 5

-- At equal price only the strict selector fails. The other selector
-- fails if and only if we move the bound one unit against the trader.
private def casesFor (ether : Bool) (e : DSL.Exchange.Exact) (transfer : Bool) : Bool := Id.run do
  let tight : ServiceTrades.Route := ⟨"tight",ether,e,transfer,[],0,4,true⟩
  let loose := {tight with name := "loose", strict := false}
  let tag := ServiceRoute.tag tight.endpoint
  let x := if e == .input then 9 else 12
  let trial := fun (r : ServiceTrades.Route) (l : Nat) (deny : Bool) =>
    let args := (if ether then [if e == .input then l else 10,99] else [10,l,99]) ++
      (if transfer then [12] else [])
    let data := EVM.write 4 (ServiceRoute.tag r.endpoint) ++ args.flatMap (EVM.write 32)
    check (some r) tag data (if ether then if e == .input then 10 else l else 0) x deny
  return trial tight x true && trial loose x false &&
    trial loose (if e == .input then x+1 else x-1) true

#guard [false,true].all fun ether => [DSL.Exchange.Exact.input,.output].all fun e =>
  [false,true].all (casesFor ether e)
#guard check none 1 [] 2 1
