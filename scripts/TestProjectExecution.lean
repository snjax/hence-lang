import FormalEVM.IR.Auto.Batch.ProjectExecution

/-! Run with lake env lean --trust=0 scripts/TestProjectExecution.lean.
    A child returns TIMESTAMP. Parent asks for that word, then reverts with
    the reply. The observation survives even though the parent reverts. -/
namespace TestProjectExecution
open FormalEVM World IR.Auto.Batch.ProjectReplay

def image (code : Bytes) : Bytes × Bytes :=
  ([UInt8.ofNat (0x5f + code.length)] ++ code ++
    [0x5f,0x52,0x60,UInt8.ofNat code.length,0x60,UInt8.ofNat (32 - code.length),0xf3],code)

def images := [image [0x60,32,0x5f,0x5f,0x5f,0x60,22,0x5a,0xfa,0x50,0x60,32,0x5f,0xfd],
               image [0x42,0x5f,0x52,0x60,32,0x5f,0xf3]]

def provider : Action := .create ⟨1,20,22,[],100000,1,[]⟩
def setup : Action := .call 20 22 [] 50000 2 []
def client : Action := .create ⟨0,20,21,[],100000,3,[]⟩
def ask : Action := .call 20 21 [1,0] 120000 4 []

def check := (execute images [provider,setup,client,ask]).any fun ts =>
  match ts with
  | [_,a,_,b] =>
    firstFailure images ts == none && a.result == .returned (EVM.write 32 2) &&
    b.result == .reverted (EVM.write 32 4) &&
    b.children == [⟨.staticCall,21,22,[],.returned (EVM.write 32 4)⟩] &&
    (firstFailure images (ts.dropLast ++ [{b with children := []}])).isSome
  | _ => false
#guard check
#guard (execute images [setup]).isNone
#guard (execute images [provider,provider]).isNone
#guard (execute images [provider,.call 20 22 [1,0] 21019 2 []]).isNone
#guard (execute images [provider,.call 22 22 [] 50000 2 []]).isNone
#guard (execute images [.create ⟨1,20,22,[],1000,1,[]⟩]).isNone
#guard (execute images [.create ⟨2,20,22,[],100000,1,[]⟩]).isNone
#guard (execute [(images[0]!.1,images[1]!.2)] [client]).isNone

-- A prewarmed child saves 2500 at STATICCALL, offsetting the 2400
-- intrinsic fee. A second occurrence only increases the intrinsic fee.
def accessCheck := Id.run do
  let some [p,_,_,b] := execute images [provider,setup,client,ask] | return false
  let listed := Action.create ⟨1,20,22,[],100000,1,[(22,[])]⟩
  let query := fun xs => Action.call 20 21 [1,0] 120000 4 xs
  let some ts := execute images [listed,setup,client,query [(22,[])],query [(22,[]),(22,[])],ask]
    | return false
  let [a,_,_,c,d,e] := ts | return false
  return firstFailure images ts == none && a.used == p.used + 2400 &&
    c.result == b.result && c.used + 100 == b.used && d.used == c.used + 2400 &&
    e.used == b.used && e.children == b.children
#guard accessCheck
#guard (execute images [provider,.call 20 22 [] 23399 2 [(22,[])]]).isNone
#guard (execute images [provider,.call 20 22 [] 50000 2 [(22,[2^256])]]).isNone
#guard (execute images [.create ⟨1,20,22,[],100000,1,[(2^160,[])]⟩]).isNone

end TestProjectExecution
