import FormalEVM.IR.Auto.Batch.FixedNetwork
import FormalEVM.IR.Auto.Batch.ProfileStart

/-! Recover all executable images from a verified prefix of CREATEs.
    Peer tags used by the accounting profiles do not restrict these inputs.
    The client is audited even when reached through a stateful peer. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution DSL.Fixed Proof ServiceReplay Timed

variable {images : Images} {j : State} {txs : List Transaction} {d : Start}

def creationPrefix : List Transaction → Bool
  | [] => false
  | t :: ts => match t.deploy with
    | none => false
    | some 0 => true
    | some (_+1) => creationPrefix ts

def validated (images : Images) (txs : List Transaction) :=
  creationPrefix txs && images.all (fun i => Coverage.accepts i.2)

theorem checkedCode (checked : validated images txs = true)
    (found : locateFrom images j txs = some d)
    (covered : ∀ a, Coverage.accepts (j.ledger.code a) = true) :
    ∀ a, Coverage.accepts (d.peers.code a) = true := by
  induction txs generalizing j with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨creates,ok⟩ := Bool.and_eq_true_iff.mp checked
    rw [locateFrom] at found
    cases h : checkTx images j t <;> rw [h] at found <;> try contradiction
    rw [creationPrefix] at creates
    cases kind : t.deploy with
    | none => rw [kind] at creates; contradiction
    | some i =>
      cases i with
      | zero =>
        simp only [kind,beq_self_eq_true,↓reduceIte,Option.some.injEq] at found
        subst d; exact covered
      | succ i =>
        simp only [kind] at creates
        simp [kind] at found
        apply ih (Bool.and_eq_true_iff.mpr ⟨creates,ok⟩) found
        obtain ⟨boot,code,post,gas,slot,_,rfl⟩ := Shield.createEffect kind h
        intro a
        by_cases same : a = t.target
        · subst a
          simp only [Creation.activate,Opening.enter,↓reduceIte]
          exact List.all_eq_true.mp ok _ (List.mem_of_getElem? slot)
        · simp only [Creation.activate,Opening.enter,ite_eq_right same]; exact covered _

def client (d : Start) (init rt : Bytes) (s : EVM.Storage.State) (fee : Nat) : Bundle.Item :=
  ⟨d.request.addr,init ++ d.tx.input,rt,d.request.gas,fee,s,d.request.access⟩

def peer (j : State) (r : Root) : Bundle.Item :=
  ⟨r.addr,[],r.code,0,0,project j r.addr,[]⟩

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (IR.Auto.Coverage.Group σ)} {ready : σ → EVM.Storage.State → Prop} {codes : List Bytes}
    {accounted : Accounting} {peers : Images} {roots : List Root}

def NetworkFromActivation (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (ready : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root) : Prop :=
  ∃ d s fee, locate ((init,rt)::peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    ∀ op : Opening,
      let entry := Creation.activate d.request.addr rt s d.peers op
      let item := client d init rt s fee
      let network := item :: roots.map (peer entry)
      Bundle.Installed network entry ∧
      FixedNetwork.Journals init plan ctor encode inv router ds groups ready [item] network entry

theorem networkFromActivation
    (rule : FixedNetwork.Deployments init rt plan ctor encode inv router ds groups ready)
    (active : FromActivation init rt plan ctor encode inv router ds groups ready targets codes accounted peers txs)
    (checked : validated ((init,rt)::peers) txs = true)
    (peersOk : access init rt peers txs roots = true) :
    NetworkFromActivation init rt plan ctor encode inv router ds groups ready peers txs roots := by
  obtain ⟨d,s,fee,a,found,native,created,_⟩ := active
  have known := checkedCode checked found (fun _ => rfl)
  rw [access,found] at peersOk
  refine ⟨d,s,fee,found,created,?_⟩
  intro op
  let entry := Creation.activate d.request.addr rt s d.peers op
  let item := client d init rt s fee
  let network := item :: roots.map (peer entry)
  have selected : publicRoles roots entry.ledger.code = true := peersOk
  have all (x) : Coverage.accepts (entry.ledger.code x) = true := by
    by_cases same : x = d.request.addr
    · subst x
      simp only [entry,Creation.activate,Opening.enter,↓reduceIte]
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).1
    · simp only [entry,Creation.activate,Opening.enter,ite_eq_right same]; exact known _
  have valid (v : Bundle.Item) (m : v ∈ network) :
      entry.ledger.code v.target = v.image ∧ entry.ledger.state.current v.target = v.post.current ∧
      Calls.precompile v.target = false := by
    rcases List.mem_cons.mp m with rfl|other
    · have h := Creation.activated (addr := d.request.addr) (code := rt) (s := s) (peers := d.peers) (opening := op)
      exact ⟨h.1,h.2,native⟩
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp other
    have hit := List.all_eq_true.mp selected _ mem
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hit
    exact ⟨hit.1.2,rfl,hit.1.1⟩
  have installed : Bundle.Installed network entry := fun v m => (valid v m).1
  have links (v : Bundle.Item) (m : v ∈ network) : ServiceNetwork v network entry Coverage.Ordinary := by
    obtain ⟨code,slots,ordinary⟩ := valid v m
    refine ⟨m,installed,slots,ordinary,code ▸ all v.target,?_⟩
    intro k f eq _ allowed l g node
    exact ⟨by rw [node.images,eq]; exact all _, allowed node⟩
  refine ⟨installed,rule.2 installed links ?_ ?_⟩
  · intro v h
    cases List.mem_singleton.mp h
    exact .head _
  · intro v h
    cases List.mem_singleton.mp h
    exact ⟨d.request,d.tx.input,rfl,rfl,created,rfl⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay
