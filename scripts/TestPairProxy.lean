import FormalEVM.IR.Auto.Batch.PairProxyTotal

/-! Exercise the executable guard separately from the required pair
    certificates. Tiny getter bytecode reads one fixed test cell. -/
namespace FormalEVM.TestPairProxy
open IR.Auto IR.Auto.Batch IR.Auto.Batch.PairProxy
open Proof.Account.Proxy World World.Execution DSL.Fixed

def config : Config := ⟨100,101,102,true⟩
def host : Address := 103
def cell := LP.limit 200 301

def implementation (name : String) : Model Unit :=
  { code := (0x7f :: EVM.write 32 cell) ++ [0x54,0x5f,0x52,0x60,32,0x5f,0xf3]
    slots := fun _ => []
    pairs := fun _ x y => if x == 200 && y == 301 then 7 else 0
    safe := fun _ => True
    router := {mode := .high, methods := []}
    events := []
    ds := [query name [.scalar .address, .scalar .address] .uint
      (fun _ _ x y => show Flow Nat from pure (if x == 200 && y == 301 then 7 else 0))]
    gs := []
    r := [0]
    w := []
    guarded := false }

def old := implementation "allowance"
def fresh := implementation "limit"
def collision : Model Unit :=
  {fresh with ds := [query "upgrade" [] .uint fun _ _ => show Flow Nat from pure 0]}
def remote : Model Unit :=
  {fresh with gs := [⟨[0],.sequence (fun _ => True)⟩]}

def initial : State :=
  {ledger := {state := {current := fun addr key => if addr == host && key == cell then 7 else 0}
              code := fun x => if x = host then config.runtime else
                if x = config.first then old.code else if x = config.second then fresh.code else []}}

def call (data : Bytes) : ServiceReplay.Request :=
  {frame := ⟨host,host,config.admin,0,data,90000,false⟩, opening := some {}}

def lookup (name : String) (x : Nat) :=
  call (EVM.write 4 (EVM.methodID (name ++ "(address,address)")) ++ EVM.write 32 x ++ EVM.write 32 301)

def inputs := [lookup "allowance" 200, call (EVM.write 4 selector), call (EVM.write 4 selector),
  lookup "limit" 200, lookup "limit" (2^160)]

def passed : Bool := Id.run do
  let some (qs,k) := simulate old fresh config host initial inputs | return false
  return old.keys config qs == [(200,301)] && fresh.keys config qs == [(200,301)] &&
    k.ledger.state.current host tag == 1 &&
    qs.map (fun q => q.after.current tag) == [0,1,1,1,1] &&
    qs.map (fun q => q.receipt.exit) ==
      [.returned (EVM.write 32 7),.returned [],.returned [],.returned (EVM.write 32 7),
       .returned (EVM.write 32 7)]

example : passed = true := by native_decide

-- The footprint comes from both input ABIs, even when the caller discards
-- the request or the gas budget cannot cover delegation.
def more :=
  let i := lookup "allowance" 17
  let j := lookup "limit" 21
  [ {i with keep := false}, {j with frame := {j.frame with gas := 0}},
    lookup "allowance" (2^160), call [] ]
example : footprint old fresh more = [(17,301),(21,301)] := by native_decide
example : apart (footprint old fresh (more ++ more)) = true := by native_decide
example : footprint old fresh [] = [] := by native_decide

-- A declared action's ABI alone is insufficient to infer its output bound.
def custom (words : List Nat) :=
  DSL.Fixed.action "write" [] fun n _ => (pure {state := n, values := words} : Flow (Result Nat))
example : Replies old.ds := by verify_proxy_replies
example : Replies [custom [],custom [7]] := by verify_proxy_replies
example : ¬ Replies [custom [1,2]] := by
  fail_if_success have bad : Replies [custom [1,2]] := by verify_proxy_replies
  intro accepted
  exact (by decide : ¬ 32 * 2 ≤ 32) (accepted _ (List.mem_cons_self ..) 0 ⟨1,1,1⟩ [])

-- A selector alone fits a one-word proxy. Adding even one argument
-- requires a larger reply buffer, despite the single-word success ABI.
def guarded (decl : ErrorDecl) (args : List Nat) :=
  ackAction "write" [] fun n _ => show Flow (Result Nat) from do
    requireOr (n ≠ 0) decl args
    unchanged n

example : Replies [guarded ⟨"Empty",[]⟩ []] := by verify_proxy_replies
example : True := by
  fail_if_success have bad : Replies [guarded ⟨"Empty",[.scalar .uint]⟩ [0]] := by verify_proxy_replies
  trivial

-- Collision probes use the same comparator as the real version slot.
example : protects [(200,301)] cell = false := by native_decide
example : protects [(200,301)] tag = true := by native_decide
example : (simulate old collision config host initial []).isSome = false := by native_decide
example : (simulate remote fresh config host initial []).isSome = false := by native_decide
example : (simulate old fresh config host initial []).isSome = true := by native_decide

end FormalEVM.TestPairProxy
