import FormalEVM.IR.Auto.Batch.JournalLedger
import FormalEVM.CurveLP.Catalog
import FormalEVM.ThreePool.Roles

namespace FormalEVM.TestJournalABI
open World IR.Auto IR.Auto.Batch JournalReplay

private def headers := Leaf.Ledger.headers CurveLP.External.withKeys
private def issuer := DSL.ThreePool.Assets.issue
private def other := DSL.ThreePool.Assets.balanceOf
private def image : Bytes := [0x60,0x00,0x50,0x00]
private def route (hs : List DSL.Fixed.Header) :=
  fits image hs ThreePool.roles [image,[],[],[]]

#guard route headers
#guard !route (headers.filter (·.name != issuer.name))
-- Keeping the selector's name and the number of words is insufficient.
#guard !route (headers.map fun h => if h == issuer then
    {h with inputs := [.scalar .uint, .scalar .uint]} else h)
#guard !route (headers.map fun h => if h == issuer then {h with outputs := []} else h)
#guard !route (headers.map fun h => if h == issuer then {h with view := true} else h)
#guard !fits image headers [[issuer],[{other with name := "other"}]] [image,image]
#guard !fits image headers [[issuer]] [image,[]]
-- A role served by an uncertified forwarder cannot imply quiet descendants.
#guard !FrameProof.Remote.networkPeers [[issuer]] [[0xf1,0x00]]

private def sample : Deployment :=
  ⟨{ledger := {state := {}}},[],[],⟨some 0,101,202,[],0,0,0,.returned [],[],[],[],[]⟩⟩

private def toLP (bs : Bytes) :=
  requestsWithABI [⟨303,image,some (headers.map fun h => EVM.methodID h.canonical)⟩,
    ⟨404,[],none⟩] 303 headers sample [call 101 202 [] 0 0 true,
    call 101 404 [255] 0 1 true,call 101 303 bs 1 2 false]

private def data (a : Nat) :=
  EVM.write 4 (EVM.methodID issuer.canonical) ++ EVM.write 32 a ++ EVM.write 32 77

#guard toLP (data 123)
#guard toLP (data 123 ++ [1,2])
#guard !toLP ((data 123).take 67)
#guard !toLP (data (2^160))
#guard !toLP [0xe1,0x43,0x0e,0x06]

-- The local history also admits failed calls. Only the dynamic method
-- with an accepted ABI head can reach the external owner query.
private def wire (bs : Bytes) :=
  requestsExcept [⟨303,image,some []⟩,⟨404,[],none⟩] 303
    (CurveLP.Accepts .set_name) sample [call 101 202 [] 0 0 true,
    call 101 404 [255] 0 1 true,call 101 303 bs 1 2 false]

private def rename := [0xe1,0x43,0x0e,0x06] ++ EVM.write 64 0
#guard wire []
#guard wire (data 123)
#guard wire (data (2^160))
#guard wire ((data 123).take 67)
#guard wire (rename.take 67)
#guard !wire rename
#guard !wire (rename ++ [1])
#guard wire ([0xe1,0x43,0x0e,0x07] ++ EVM.write 64 0)

end FormalEVM.TestJournalABI
