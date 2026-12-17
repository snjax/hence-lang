import FormalEVM.IR.Auto.Batch.Reentry

namespace TestFixedReentry
open FormalEVM IR.Auto IR.Auto.Coverage IR.Auto.Batch DSL.Fixed World World.Execution

def modes : List (Mode Unit) :=
  [.getter [],.query (fun _ => True) (fun _ _ => []),.write,.emit (fun _ => True),
   .narrow,.guarded (fun _ => True),.acknowledged (fun _ => True),
   .remote (fun _ => True),.sequence (fun _ => True)]

-- Header flags cannot turn a sequence with writes into a snapshot read.
def snapshots (ro : Bool) :=
  modes.map fun m => m.snapshot ⟨"callback",[],[],ro⟩

#guard snapshots true == [false,false,false,false,false,false,false,true,false]
#guard snapshots false == List.replicate 9 false

-- Actual EVM callback through STATICCALL. The peer always rolls back after
-- the call, either explicitly or by running out of gas.
def journal (budget : UInt8) (held : Bool) : State :=
  let j : State := {
    ledger := {state := {}, code := fun a => if a = 200 then
      [0x5f,0x5c,0x60,6,0x57,0,0x5b,0x5f,0x5f,0xfd] else
      [0x5f,0x5f,0x5f,0x5f,0x60,200,0x60,budget,0xfa,0x5f,0x5f,0xfd]}
    warm := fun _ => true, depth := 1}
  if held then writeTransient j 200 0 1 else j

def callback (budget : UInt8) (gas : Nat) (held : Bool) :=
  (run (journal budget held) ⟨400,400,200,0,[],gas,true⟩).map fun out =>
    (out.exit,out.observed.map fun v => (v.frame.gas,v.exit,v.gasLeft))

#guard callback 119 300 true == some (.reverted [],[(119,.exception,0)])
#guard callback 120 300 true == some (.reverted [],[(120,.reverted [],0)])
#guard callback 121 300 true == some (.reverted [],[(121,.reverted [],1)])
#guard callback 120 235 true == some (.exception,[(120,.reverted [],0)])
#guard callback 120 300 false == some (.reverted [],[(120,.returned [],5)])
#guard callback 120 230 false == some (.exception,[(115,.returned [],0)])

def observed (gas : Nat) (exit : Exit) (left : Nat) : Observation :=
  ⟨.staticCall,⟨200,200,400,0,[],gas,true⟩,exit,left⟩

example : Gate.Blocked 200 (observed 119 .exception 0) := by unfold Gate.Blocked; decide
example : Gate.Blocked 200 (observed 121 (.reverted []) 1) := by unfold Gate.Blocked; decide
example : ¬ Gate.Blocked 200 (observed 120 (.returned []) 5) := by unfold Gate.Blocked; decide
example : ¬ Gate.Blocked 200 (observed 120 .exception 0) := by unfold Gate.Blocked; decide
example : ¬ Gate.Blocked 200 (observed 121 (.reverted []) 0) := by unfold Gate.Blocked; decide

variable {σ : Type} {guarded : Bool} {p : IR.Bucket.Plan} {encode : σ → List Nat}
    {ds : List (Endpoint σ)} {gs : List (Group σ)} {a : σ}
    {j : State} {f : Frame} {o : Outcome}

-- Works with either entry mode. Substituting another receipt is rejected.
example (h : Classification p ds gs encode j a f guarded)
    (ran : run j f = some o) (_other : Outcome)
    (write : ∀ d ∈ ds, Hit f d → d.header.view = false) :
    ∀ v ∈ o.observed, Gate.Blocked f.owner v := by
  fail_if_success have : Reentry ds gs j f _other := h.reentry ran
  exact (h.reentry ran).blocked write

variable {boot code : EVM.Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {events : List Event} {pairs : σ → Nat → Nat → Nat}
    {safe : σ → Prop} {r w : List Nat} {targets : σ → List Nat} {tokens : List EVM.Bytes}

example (h : PairHistory.Total boot code plan ctor encode pairs safe p events ds gs r w guarded) :
    PairHistory.Callbacks boot code plan ctor encode pairs safe p events ds gs r w guarded :=
  h.reentry

example (h : PairHistory.WithRoles boot code plan ctor encode pairs safe p events ds gs r w targets tokens) :
    PairHistory.RoleCallbacks boot code plan ctor encode pairs safe p events ds gs r w targets tokens :=
  h.reentry

-- These projections are part of the service certificate, even for calls
-- discarded by the parent. No success, keep or code assumptions may be added.
variable {d : Proof.Bundle.Item} {last : EVM.Storage.State} {calls : List ServiceReplay.RecordedCall}

example {ready : σ → EVM.Storage.State → Prop}
    (h : (Timed.FixedNetwork.spec boot plan ctor encode safe p ds gs ready).result () d calls last) :
    ∀ q ∈ calls, IR.Auto.Coverage.Reentry ds gs q.entry q.frame q.receipt := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,isolated⟩ := h
  exact isolated

example {live : LP.Scope}
    (h : (PairNetwork.spec boot plan ctor encode pairs safe p events ds gs r w guarded).result
        live d calls last) :
    ∀ q ∈ calls, IR.Auto.Coverage.Reentry ds (PairHistory.groups gs r w) q.entry q.frame q.receipt := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,isolated⟩ := h
  exact isolated

-- The auditor needs only the constructor bytes, runtime bytes, and ABI.
-- These projections must not require an assumed or certified peer.
example {ready : σ → EVM.Storage.State → Prop}
    (h : Timed.FixedNetwork.Deployments boot code plan ctor encode safe p ds gs ready) :
    Isolation boot code (ds.map Endpoint.header) := h.1

example (h : PairNetwork.Deployments boot code plan ctor encode pairs safe p events ds gs r w guarded) :
    Isolation boot code (ds.map Endpoint.header) (PairNetwork.Separated ds r w) := h.1

example {headers : List Header} (h : Isolated headers j f o)
    (write : ∀ d ∈ headers, EVM.read 4 f.data = EVM.methodID d.canonical → d.view = false) :
    ∀ v ∈ o.observed, Gate.Blocked f.owner v := by
  rcases h with blocked | ⟨d,mem,isView,hit,_⟩
  · exact blocked
  rw [write d mem hit] at isView
  contradiction

end TestFixedReentry
