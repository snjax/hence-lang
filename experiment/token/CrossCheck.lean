import token.ABI
import Checks

/- Independent finite executions in the pinned Jaune implementation. This
   module is deliberately downstream of the universal simulation proof. -/
namespace Fixed.CrossCheck
open ABI.Token

def self := 0xabcd
def owner := 0x100
def spender := 0x200
def dst := 0x300
def accounts := [0,owner,spender,dst]
def code := include_str "../dispatch/erc20.runtime.hex"

def invoke (x : ABI.Entry) (args : List Nat) (who : Nat := owner) (static : Bool := false) : Frame :=
  ⟨who,0,Replay.callData x args,static⟩

def casesToRun : List Frame := [
  invoke name [] owner true, invoke symbol [], invoke decimals [] owner true, invoke totalSupply [],
  invoke balanceOf [owner], invoke allowance [owner,spender] owner true,
  invoke approve [spender,23], invoke approve [0,7], invoke approve [dst,0] 0,
  invoke transfer [dst,7], invoke transfer [owner,7], invoke transfer [dst,0],
  invoke transfer [owner,11], invoke transfer [dst,1] 0, invoke transfer [0,2],
  invoke transferFrom [owner,dst,7] spender, invoke transferFrom [owner,owner,7] spender,
  invoke transferFrom [owner,dst,0] spender, invoke transferFrom [owner,0,2] spender,
  invoke transferFrom [owner,dst,11] spender, invoke transferFrom [owner,dst,31] spender,
  invoke transferFrom [owner,dst,3] dst, invoke transferFrom [0,dst,0] spender,
  invoke transferFrom [owner,dst,0] 0, invoke transferFrom [owner,dst,1] 0,
  invoke approve [spender,2] owner true, invoke transfer [dst,1] owner true,
  invoke transfer [owner,0] owner true, invoke transfer [owner,11] owner true,
  invoke transferFrom [owner,0,2] spender true, invoke transferFrom [owner,0,2] dst true,
  invoke transferFrom [owner,dst,3] dst true, invoke transferFrom [owner,dst,0] spender true,
  ⟨owner,0,[],false⟩, ⟨owner,0,[0xde,0xad,0xbe,0xef],false⟩,
  invoke transfer [dst], invoke transfer [2^160,1],
  { invoke balanceOf [owner] with value := 1 },
  { invoke transfer [dst,1] with data := Replay.callData transfer [dst,1] ++ [42] }]

def pre : Replay.Slots :=
  [(B keccak owner,10),(B keccak dst,ERC20.supply-10),
   (A keccak owner spender,30),(A keccak owner dst,ERC20.unlimited)]

def store : Store := fun i => (pre.lookup i).getD 0

def pack (xs : Bytes) := xs.map UInt8.ofNat

def logEqual (x : Jaune.Log) (y : Log) : Bool :=
  x.address.toNat == y.address && x.topics.map Jaune.U256.toNat == y.topics && x.data == pack y.data

-- Frame.run returns the pre-settlement substate on failure. Compare the
-- termination kind and revert payload there. Compare committed writes on success.
def agrees (f : Frame) : Bool := Id.run do
  let fixture : Replay.Case := ⟨⟨self,code,0,pre,[]⟩,[],f.caller,f.value,0,
    Jaune.Bytes.toHex f.data,false,"",[],f.static⟩
  let some entry := Replay.entry fixture | return false
  match Jaune.Frame.run entry, run (f.env keccak self) store with
  | .ok (.finished data st), .ok output logs post =>
    let acc := st.world.state.get (Jaune.Nat.toAddress self)
    return data == pack output && st.substate.logs.length == logs.length &&
      (List.zipWith logEqual st.substate.logs logs).all id &&
      (slots accounts).all (fun q =>
        let p := key keccak q
        (Jaune.Storage.get acc.storage (Jaune.Nat.toU256 p)).toNat == post p)
  | .ok (.reverted data _), .revert out => return data == pack out
  | .ok (.halted (.writeInStaticContext _) _), .forbidden => return true
  | _, _ => return false

def disagreements := casesToRun.zipIdx.filterMap fun (f,i) => if agrees f then none else some i
theorem all_frames : casesToRun.length = 39 ∧ disagreements = [] := by native_decide
#print axioms all_frames
end Fixed.CrossCheck
