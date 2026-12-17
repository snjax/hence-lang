import FormalEVM.IR.Auto.Callback
import FormalEVM.IR.Auto.Batch.History

/-! A public callback policy. Its statement depends only on ABI headers,
    the two byte strings, and the executed chain of frames. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed Coverage

/-- A write never permits callbacks, even into a view. An unlocked read
    can only expose its entry ledger and only in read-only frames. -/
def Isolated (abi : List Header) (entry : State) (f : World.Frame) (o : Outcome) : Prop :=
  (∀ v ∈ o.observed, Gate.Blocked f.owner v) ∨
    (∃ h ∈ abi, h.view = true ∧ read 4 f.data = methodID h.canonical ∧
      f.value = 0 ∧ h.size ≤ f.data.length ∧ SnapshotCalls entry f.owner o.observed)

/-- Check the entry ledger of each call, after any transaction boundary.
    Preserve observations also on an exception or rollback. -/
def IsolatedSeries (abi : List Header) : List Invocation → State → List Outcome → State → Prop
  | [], j, [], final => final = j
  | i :: rest, j, out :: tail, final =>
      Isolated abi (i.enter j) i.frame out ∧ IsolatedSeries abi rest out.pending tail final
  | _, _, _, _ => False

def Isolation (boot body : Bytes) (abi : List Header)
    (scope : List Invocation → Prop := fun _ => True) : Prop :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      {peers : World.Calls.Ledger Accounts} {op : Opening}
      {calls : List Invocation} {receipts : List Outcome} {final : State},
    Creation.run (boot ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, i.frame.codeAt = r.addr ∧ i.frame.owner = r.addr) →
    scope calls →
    series calls (Creation.activate r.addr code s peers op) = some (receipts,final) →
    code = body ∧ IsolatedSeries abi calls (Creation.activate r.addr code s peers op) receipts final

variable {σ : Type} {ds : List (Endpoint σ)} {gs : List (Group σ)} {j : State}
    {f : World.Frame} {o : Outcome}

theorem isolated (h : Reentry ds gs j f o) : Isolated (ds.map Endpoint.header) j f o := by
  rcases h with quiet | ⟨_,d,mem,hit,ok,g,_,_,_,policy⟩
  · left; simp [quiet]
  split at policy
  · rename_i reads
    have view : d.header.view = true := by
      revert reads; cases g.mode <;> simp [Mode.snapshot]
    exact .inr ⟨d.header,List.mem_map_of_mem mem,view,hit,ok.1,ok.2,policy⟩
  · exact .inl policy

theorem isolatedSeries {link : State → σ → Prop} {step : State → σ → World.Frame → Outcome → σ → Prop}
    {calls : List Invocation} {receipts : List Outcome} {final : State} {a b : σ}
    (extract : ∀ {j a f o b}, step j a f o b → Reentry ds gs j f o)
    (path : Explains link step calls j a receipts final b) :
    IsolatedSeries (ds.map Endpoint.header) calls j receipts final := by
  induction path with
  | nil => exact rfl
  | cons _ _ _ proof _ ih => exact ⟨isolated (extract proof),ih⟩

theorem Timed.Lifetime.isolation {boot body : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {safe : σ → Prop} {router : Bucket.Plan}
    {ready : σ → Storage.State → Prop}
    (h : Timed.Lifetime boot body plan ctor slots safe router ds gs ready) :
    Isolation boot body (ds.map Endpoint.header) := by
  intro r data code s fee peers op calls receipts final made _ direct _ ran
  obtain ⟨_,_,image,_,_,_,_,_,path,_⟩ := h made direct ran
  exact ⟨image,isolatedSeries StrictStep.reentry path⟩

end FormalEVM.IR.Auto.Batch
