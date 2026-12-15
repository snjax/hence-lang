import FormalEVM.IR.Auto.Batch.RoleBalances

/-!
Bind DSL dialogues to physical balances. Each parent has one ordered list
of child executions. The same list supplies both the DSL replies and the
storage projection, including tentatively applied calls in a failing parent.
-/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}

/-- The initial books are optional: historical balance equations require
a representation and separation for the keys in use. Replay of the source
and the actual child executions is unconditional on those two premises. -/
def DialogueHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (ds : List (Endpoint σ)) : Prop :=
  (∀ d ∈ ds, Dialogue.Ordered d) ∧
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    (∀ a, invoke ctor r (decode plan.types.length data) = .done a →
      Remote.pins (fun b => if b = r.addr then rt else peers.code b) (targets a) codes = true) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      code = rt ∧ ∃ a b chunks, invoke ctor r (decode plan.types.length data) = .done a ∧
        let start := Creation.activate r.addr code s peers op
        Calls.Sessions r.addr calls start receipts final chunks ∧
        (∃ ready : σ → Storage.State → Prop, ∃ router groups encode,
          Calls.Dialogues (Online r.addr rt (fun z t => ready z t ∧ targets z = targets a))
            (StrictStep router ds groups encode) (Calls.Accepted ds)
            calls start a receipts final b chunks) ∧
        Calls.BalancedAt r.addr peers receipts final chunks

theorem Certified.dialogueHistory
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true)
    (ordered : ∀ d ∈ ds, Dialogue.Ordered d) :
    DialogueHistory init rt plan ctor targets codes ds := by
  refine ⟨ordered,?_⟩
  intro r data code s fee peers op calls deployed native direct installed
  obtain ⟨receipts,final,series,_,_,_,rfl,a,b,source,_,_,steps,_⟩ :=
    cert.totalWithRoles fixed routes serves peers op calls deployed native direct installed
  obtain ⟨chunks,sessions,observed⟩ := callsWithDialogues (w := Calls.Accepted ds)
    (cert.scanRoles routes (Calls.checkedServices ok)) steps direct (installed a source)
  refine ⟨receipts,final,series,rfl,a,b,chunks,source,sessions,
    ⟨ready,router,groups,encode,observed⟩,Calls.Sessions.balancesAt sessions ?_⟩
  unfold Calls.AccountedAt
  intro rs addrs extra book observed keys start sep
  exact Calls.Sessions.replay sessions (start.reframe fun _ ne =>
    (Creation.others (code := code) (s := s) (peers := peers) (opening := op) ne).2.1)
    (Calls.enough sep)

end FormalEVM.IR.Auto.Batch.Timed
