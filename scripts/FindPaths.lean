import Hence.IR.Auto.Reach
import Hence.DSL.Source.Factory
import Lean.Data.Json

/- Untrusted, bounded proposals for Auto. A missed sample is inconclusive. -/
namespace Search
open Hence EVM IR.Auto.Reach DSL

def user := 65536

def seed (xs : List Ty) : List Nat :=
  xs.zipIdx.map fun (t,i) => match t with
    | .address => user+i
    | .uintHi => 0
    | .bool => 1
    | _ => 10

def vectors (ts : List Ty) (addrs : List Nat) (positive : Bool) : List (List Nat) := Id.run do
  let mut out := []
  for n in (if positive then [10,1,2,100] else [0,1,10]) do
    let xs := ts.map fun t => match t with
      | .address => user+1
      | .uintHi => 0
      | .bool => min n 1
      | _ => n
    out := xs :: out
    for (t,i) in ts.zipIdx do
      let values := match t with
        | .address => addrs
        | .uintHi => []
        | .bool => [1,0]
        | _ => if positive then [1,2,4,100] else [0]
      for v in values do
        out := xs.set i v :: out
  return out.reverse.eraseDups

abbrev PathState := List Call × Storage.State

def propose (m : Method) (j : Nat) (rt : Bytes) (start : List PathState)
    (addrs : List Nat) (positive : Bool) : Option PathState := Id.run do
  let samples := vectors m.inputs addrs positive
  for (history,s) in start do
    for who in addrs do
      for xs in samples do
        if let some t := step rt s m who xs then
          return some (history ++ [(j,who,xs)],t)
  return none

def search (d : Contract) (entry : Method) (init rt : Bytes) (extra : List Nat) : IO Unit := do
  let addrs := (user :: (user+1) :: extra).eraseDups
  let candidates := seed entry.inputs :: vectors entry.inputs addrs true ++ vectors entry.inputs addrs false
  let some (args,s) := candidates.findSome? (fun xs =>
      (deploy entry init rt user xs).map fun s => (xs,s)) | do
    IO.println "null"
    return
  let mut start : List PathState := [([],s)]
  let mut found := []
  for positive in [true,false] do
    for _ in [:4] do
      let count := start.length
      for (m,j) in d.methods.zipIdx do
        if (found.lookup j).isSome then continue
        if let some (path,t) := propose m j rt start addrs positive then
          found := (j,path) :: found
          if m.mutability == .nonpayable && path.length < 8 then
            start := start ++ [(path,t)]
      if start.length == count then break
  IO.println (Lean.toJson (user,args,(List.range d.methods.length).map fun j => found.lookup j)).compress
end Search

def main (paths : List String) : IO Unit := do
  for p in paths do
    let load := fun (k : String) => IO.FS.readBinFile (System.FilePath.mk p / k)
    let raw := (← load "source.hence").data.toList.map UInt8.toNat
    let init := (← load "creation").data.toList
    let rt := (← load "runtime").data.toList
    let extra := ((← IO.FS.readFile (System.FilePath.mk p / "addresses")).splitOn " ").filterMap String.toNat?
    match Hence.DSL.Source.parse raw with
    | .ok d => Search.search d.contract d.contract.initializer init rt extra
    | .error _ =>
      let .ok f := Hence.DSL.Source.Factory.parse raw | throw (IO.userError "invalid source")
      Search.search f.program.contract f.entry init rt extra
