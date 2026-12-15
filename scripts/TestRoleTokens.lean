import FormalEVM.IR.Auto.Batch.RoleTokens

namespace FormalEVM.IR.Auto.Batch.Timed.TestRoleTokens
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

-- One endpoint writes and then reads the same token. Another reads two
-- token roles with a third, unrelated static role between them.
def methods : List (Endpoint Nat) :=
  [action "payThenRead" [] (fun _ c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
     transfer 30 c.sender 1
     let n ← readWord 30 "balanceOf" [c.sender]
     pure ⟨n,[],[]⟩),
   action "pullThenCheck" [] (fun _ c => show DSL.Fixed.Flow (DSL.Fixed.Result Nat) from do
     transferFrom 30 c.sender c.self 1
     let _ ← readWord 30 "allowance" [c.sender,c.self]
     let _ ← readWord 42 "count" []
     let n ← readWord 40 "totalSupply" []
     pure ⟨n,[],[]⟩)]

def targets (_ : Nat) := [30,42,40]
def roles : List (List Header) :=
  [[⟨"transfer",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩,
    ⟨"transferFrom",[.scalar .address,.scalar .address,.scalar .uint],[.scalar .bool],false⟩,
    ⟨"balanceOf",[.scalar .address],[.scalar .uint],true⟩,
    ⟨"allowance",[.scalar .address,.scalar .address],[.scalar .uint],true⟩],
   [⟨"count",[],[.scalar .uint],true⟩],
   [⟨"totalSupply",[],[.scalar .uint],true⟩]]
def images : List Bytes := [Token.code,[0],Token.code]

theorem routed : Routes roles targets methods := by
  verify_routes methods with targets and roles [readWord,transfer,transferFrom,send,unchanged]

example {init rt plan ctor encode inv router events gs ready}
    (cert : Certified init rt plan ctor encode inv router events methods gs ready) :
    TokenThread router methods gs encode targets images :=
  cert.tokenThread routed (by decide +kernel)

-- No unknown mutable frame can be ignored. An unrelated getter is
-- accepted only under the ordinary static child rule.
example : Calls.checkRoles roles [[0],[0],Token.code] = false := by decide +kernel
example : Calls.checkRoles roles [Token.code,Token.code,Token.code] = false := by decide +kernel
example : Calls.checkRoles roles [Token.code,[0]] = false := by decide +kernel
example : Calls.checkRoles
    [[{TokenPeer.interface .transfer with outputs := []}]] [Token.code] = false :=
  by decide +kernel

def pay : Request := ⟨30,TokenPeer.interface .transfer,[7,1]⟩
def readBack : Request := ⟨30,TokenPeer.interface .balanceOf,[7]⟩
def readAllowance : Request := ⟨30,TokenPeer.interface .allowance,[7,8]⟩
def other : Request := ⟨40,TokenPeer.interface .balanceOf,[7]⟩
def trace := [pay,readBack,readAllowance,other]
def noExtra : Calls.Keys := fun _ _ => False
def keys := Calls.scope 256 trace (Calls.observers trace noExtra)

-- The observer set includes keys looked up later in the same frame.
example : keys 30 (.balance 256) := by
  left
  simp [Calls.footprint,Calls.touched,trace,pay,readBack,readAllowance,other]
  exact .inl ⟨rfl,rfl⟩
example : keys 30 (.allowance 7 8) :=
  .inr (.inl ⟨readAllowance,by simp [trace],rfl,by simp [Calls.readCells,readAllowance]⟩)
example : ¬keys 40 (.allowance 7 8) := by
  simp [keys,Calls.scope,Calls.footprint,Calls.observers,noExtra,trace,pay,readBack,
    readAllowance,other,Calls.touched,Calls.readCells,
    show 30 ≠ (40 : World.Address).val by decide]
example : Calls.Separated (trace.map Request.target) 256 trace (Calls.observers trace noExtra) →
    Calls.Enough (Calls.listed (trace.map Request.target)) keys 256 trace := Calls.enough

variable {peers : Calls.Peers} {ks : Calls.Keys} {caller : World.Address}
  {first second : Calls.Visit} {tail : List Calls.Visit} {book last : Calls.Books}
  {installed : Remote.Images} {result : Outcome} {entry : State} {front : List Observation}
  (replay : Calls.Replay peers ks caller (first :: second :: tail) book last)
  (calls : Calls.Visits installed caller result entry front (first :: second :: tail))
  (write : first.request.method.view = false) (queryMode : second.request.method.view = true)
  (ok : first.outcome.exit.success = true)

include replay calls write queryMode ok in
example (same : first.request.target = second.request.target) :
    ∃ t m, Calls.Payment (ks first.frame.owner) first.request first.entry first.frame first.outcome
      (book first.frame.owner) t m ∧
      Calls.ReadOutcome second.request t second.entry second.frame second.outcome ∧
      Calls.Replay peers ks caller tail (Calls.put book first.frame.owner t) last :=
  replay.readAfterPayment calls same write ok queryMode

-- A different target cannot borrow the first payment's post-state.
#guard_msgs (drop info) in
#check_failure (replay.readAfterPayment calls rfl write ok queryMode)

include replay write in
example (failed : first.outcome.exit.success = false) :
    first.outcome.pending = first.entry ∧
    Calls.Replay peers ks caller (second :: tail) book last :=
  replay.refused write failed

end FormalEVM.IR.Auto.Batch.Timed.TestRoleTokens
