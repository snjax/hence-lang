import Hence.DSL.ThreePool.Contract
import Hence.DSL.Fixed.Json

open Hence Hence.DSL Hence.DSL.Fixed Hence.DSL.ThreePool

namespace ThreePoolActions
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def sample := include_str "../examples/historical/ThreePoolActions.hence"
def parse (src : String) := extensionFor (src.toUTF8.data.toList.map UInt8.toNat)
def rejects (pattern replacement : String) :=
  (parse (sample.replace pattern replacement)).toOption.isNone

#guard (parse (sample.replace "deadline()" "killDeadline()")).toOption.isSome
#guard rejects "external view deadline()" "transition noop() {} external view deadline()"
#guard rejects "postpone_fee" "defer_owner"
#guard rejects "postpone_fee" "kill_me"
#guard rejects "event FeePostponed" "event FeePostponed(indexed UInt, UInt) event FeePostponed"
#guard rejects "indexed UInt, UInt" "UInt, indexed UInt"
#guard rejects "require msg.sender == owner" ""
#guard rejects "feeDeadline >" "ownerDeadline >"
#guard rejects "feeDeadline" "fee"
#guard rejects "feeDeadline + delay" "ownerDeadline + delay"
#guard rejects "extra <=" "extra <"
#guard rejects "killDeadline" "killDeadline + 1"
#guard (parse (sample ++ "garbage")).toOption.isNone

def pool : Pool :=
  { owner := 77, token := 3, coins := zeros, fee := 0, adminFee := 0,
    initialA := 1, futureA := 1, killDeadline := 0, feeDeadline := 3, ownerDeadline := 5 }

def simulated (id sender delay : Nat) (s : Pool := pool) (src : String := sample) := do
  let ext ← (parse src).toOption
  let m ← ext.methods[id]?
  match m.body s ⟨sender,7,100⟩ [delay] with
  | .done r => some (r.state.feeDeadline, r.state.ownerDeadline, r.logs.map Fixed.Log.values)
  | _ => none

#guard simulated 0 77 18 == some (21,5,[[21,18]])
#guard simulated 0 78 18 == none
#guard simulated 0 77 0 == none
#guard simulated 0 77 1 {pool with feeDeadline := 0} == none
#guard simulated 0 77 (2^256-3) == none
#guard simulated 0 77 (2^256-4) == some (2^256-1,5,[[2^256-1,2^256-4]])
#guard simulated 1 77 86400 == some (3,86405,[])
#guard simulated 1 77 86401 == none

-- An ABI-preserving source edit must affect the actual execution relation.
def shorter := sample.replace "86400" "86399"
#guard simulated 1 77 86400 pool shorter == none
#guard simulated 1 77 86399 pool shorter == some (3,86404,[])
-- Neither of these changes affects the ABI. The first also agrees with
-- every recorded postpone_fee call, including the successful 43,200.
def capped := sample.replace "require delay > 0" "require delay > 0 require delay <= 43200"
def silent := sample.replace "emit FeePostponed(feeDeadline + delay, delay)" ""
def exported (src : String) := (interfaceFor (src.toUTF8.data.toList.map UInt8.toNat)).toOption.map
  (fun a => a.json.compress)
#guard exported capped == exported sample && exported silent == exported sample
#guard simulated 0 77 43200 pool capped == simulated 0 77 43200
#guard simulated 0 77 43201 pool capped == none
#guard simulated 0 77 43201 == some (43204,5,[[43204,43201]])
#guard simulated 0 77 43201 pool silent == some (43204,5,[])

-- Authorizations and assignments come from the selected source. Compare the
-- whole post-state so a reset that also clears the other deadline is detected.
def cancel := "contract ThreePool { checked lpRate(x: UInt) = x * 3 / 8
  external release() { require msg.sender == owner feeDeadline = 0 }
}"

def invoke (ms : List (Endpoint Pool)) (name : String) (sender : Nat) : Option Pool := do
  let m ← ms.find? (·.header.name == name)
  match m.body pool ⟨sender,7,100⟩ [] with
  | .done r => guard (r.logs.isEmpty && r.values.isEmpty); return r.state
  | _ => none

def attempt (src : String) (sender : Nat) (name : String := "release") : Option Pool := do
  invoke (← (parse src).toOption).methods name sender

#guard attempt cancel 77 == some {pool with feeDeadline := 0}
#guard attempt cancel 78 == none
#guard attempt (cancel.replace "release" "reset") 77 "reset" == attempt cancel 77
#guard attempt (cancel.replace "feeDeadline" "ownerDeadline") 77 == some {pool with ownerDeadline := 0}
#guard invoke baseMethods "revert_new_parameters" 77 == attempt cancel 77
#guard invoke baseMethods "revert_transfer_ownership" 77 == some {pool with ownerDeadline := 0}
#guard invoke baseMethods "revert_transfer_ownership" 78 == none
#guard invoke baseMethods "revert_new_parameters" 78 == none
#guard ["fee", "killDeadline", "owner"].all fun field =>
  (parse (cancel.replace "feeDeadline" field)).toOption.isNone
#guard (parse (cancel.replace "require msg.sender == owner" "")).toOption.isNone
#guard (parse (cancel.replace "release" "revert_new_parameters")).toOption.isNone
#guard (parse (cancel.replace "= 0" "= 1")).toOption.isNone
#guard (parse (cancel.replace "= 0" "= 0 ownerDeadline = 0")).toOption.isNone
end ThreePoolActions
