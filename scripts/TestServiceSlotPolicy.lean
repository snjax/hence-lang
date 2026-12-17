import FormalEVM.Market.SlotPolicy

namespace FormalEVM.TestServiceSlotPolicy
open World World.Execution Proof IR IR.Auto IR.Auto.ServiceReplay IR.Auto.ServiceReplay.ServiceRoots
open Market.Replay DSL.Exchange.Full

-- Use inherited roles and two different names for the same trade. A policy
-- selects a role only. Successful argument decoding comes from Checked.
private def admits (swapName : String) (bytes : Bytes) : Bool :=
  let swap : ServiceTrades.Route := ⟨swapName,true,.input,false,[],0,0,false⟩
  let rows : List (Role × DSL.Service.Endpoint) :=
    [(Role.getter .totalSupply,ServiceRoute.endpoint (Exchange.method .totalSupply)),
     (Role.update .transfer,ServiceRoute.endpoint (Exchange.method .transfer)),
     (Role.liquidity .issue,ServiceLiquidityEntry.Method.issue.endpoint "addLiquidity" "burn"),
     (Role.direct swap,swap.endpoint)]
  SlotPolicy.abi rows Prod.snd (fun r => r.1.preservesSlots) true
    ⟨100,100,200,0,bytes,100000,false⟩

#guard admits "ethToTokenSwapInput" []
#guard admits "ethToTokenSwapInput" [0x18,0x16,0x0d,0xdd]
#guard admits "ethToTokenSwapInput" [0xf3,0x9b,0x5b,0x9b]
#guard !admits "ethToTokenSwapInput" [0xa9,0x05,0x9c,0xbb]
#guard !admits "ethToTokenSwapInput" [0x42,0x2f,0x10,0x43]
#guard !admits "ethToTokenSwapInput" [0x18,0x16,0x0d]
#guard !admits "ethToTokenSwapInput" [0xff,0xff,0xff,0xff]
#guard !admits "buyUnderlying" [0xf3,0x9b,0x5b,0x9b]
#guard admits "buyUnderlying" [0x8d,0x39,0xf1,0x89]

-- Any interleaving admitted for this service family. Obtain stability
-- with no given root observations or intermediate storage invariants.
example {actions boot base total w p} {d : Bundle.Item} {ds items : List Bundle.Item}
    {j k : State} {qs : List RecordedCall} {inputs : List Request} {check : Domain}
    {index : Address → LP.Scope}
    (h : Checked actions boot d.image base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate (index d.target))
    (net : ServiceNetwork d ds j check)
    (emptySlots : d.post.current = ({} : EVM.Storage.State).current)
    (fit : Admits items (fun u f => Inputs (index f.owner) u f) check j inputs)
    (played : driveJournal j inputs = some (qs,k))
    (children : ChildInputs d.target (Inputs (index d.target)) w.preservesSlots qs)
    (pass : safeVisits d.target w.preservesSlots qs = true) :
    Stable d.target qs :=
  h.stableOfAdmits src sep net emptySlots fit played children pass

end FormalEVM.TestServiceSlotPolicy
