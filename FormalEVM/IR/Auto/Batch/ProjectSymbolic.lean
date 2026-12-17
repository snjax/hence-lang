import FormalEVM.IR.Auto.Batch.ProjectCertificate

/-! Construct inputs to the existing linked-network checker from arbitrary
    local constructors. The constructor results are constrained by Creation.run.
    No sampled trace or subsequent calls enter this deployment theorem. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
open World World.Execution
attribute [local irreducible] Creation.run World.Execution.run step

structure Deploy where
  index : Nat
  sender : Address
  addr : Address
  data : Bytes
  gas : Nat
  paid : Nat
  now : Fin EVM.modulus
  post : EVM.Storage.State
  access : EVM.Deployment.AccessList := []

def Deploy.request (d : Deploy) : Creation.Request :=
  ⟨d.now,d.sender,d.addr,0,d.gas,d.access⟩

def Deploy.image (d : Deploy) (images : Images) := (images[d.index]?.getD ([],[])).2

def Deploy.tx (images : Images) (d : Deploy) : Transaction :=
  ⟨some d.index,d.sender,d.addr,d.data,d.gas,d.paid,d.now,.returned (d.image images),d.post.logs,[],d.access,[]⟩

def Deploy.Success (d : Deploy) (images : Images) : Prop :=
  Calls.precompile d.addr = false ∧ Access.valid d.access = true ∧
    ∃ boot code, images[d.index]? = some (boot,code) ∧ code ≠ [] ∧
      Creation.run (boot ++ d.data) d.request = .created code d.post d.paid

def history (images : Images) (peers : List Deploy) (client : Deploy) :=
  peers.map (Deploy.tx images) ++ [client.tx images]

def roles (peers : List Deploy) := peers.map (fun p => (p.index,p.addr))

/-- The address and sender assumptions are about the deployment envelope.
    Matching constructor-selected DSL targets to the declared roles remains
    a separate obligation, just as in receipt-based ProjectReplay.binds. -/
structure Valid (images : Images) (peers : List Deploy) (client : Deploy) : Prop where
  clientIndex : client.index = 0
  providers : ∀ d ∈ peers, d.index ≠ 0
  distinct : (client.addr :: peers.map Deploy.addr).Nodup
  senders : ∀ d ∈ client :: peers, d.sender ∉ client.addr :: peers.map Deploy.addr
  created : ∀ d ∈ client :: peers, d.Success images

variable {images : Images} {peers : List Deploy} {client d : Deploy} {i : Nat} {x : Address}
    {j : State}

private def Vacant (j : State) (d : Deploy) :=
  j.ledger.code d.sender = [] ∧ j.ledger.code d.addr = [] ∧ j.ledger.nonce d.addr = 0

private theorem checked (made : d.Success images) (free : Vacant j d) (apart : d.addr ≠ d.sender) :
    checkTx images j (d.tx images) =
      .ok (Creation.activate d.addr (d.image images) d.post j.ledger {}) := by
  obtain ⟨native,valid,boot,code,hit,_,run⟩ := made
  unfold Deploy.request at run
  simp [checkTx,checkUsing,valid,Deploy.tx,Deploy.image,hit,native,free.1,free.2.1,free.2.2,apart,run,
    Except.map,pure,Except.pure]

private theorem Valid.tail (ok : Valid images (d :: peers) client) : Valid images peers client := by
  have less : client :: peers ⊆ client :: d :: peers := by simp [List.subset_def]; grind
  have sep := ok.distinct
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at sep
  refine ⟨ok.clientIndex,fun q h => ok.providers q (.tail _ h),
    List.nodup_cons.mpr ⟨sep.1.2,sep.2.2⟩,?_,fun q h => ok.created q (less h)⟩
  intro q h
  have out := ok.senders q (less h)
  simp only [List.map_cons,List.mem_cons,not_or] at out ⊢
  exact ⟨out.1,out.2.2⟩

private theorem Valid.apart (ok : Valid images peers client) (m : d ∈ client :: peers) :
    d.addr ≠ d.sender := fun h => ok.senders d m (List.mem_map.mpr ⟨d,m,h⟩)

private theorem Valid.foreign (ok : Valid images (d :: peers) client) :
    d.addr ∉ client.addr :: peers.map Deploy.addr := by
  have sep := ok.distinct
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at sep ⊢
  exact ⟨Ne.symm sep.1.1,sep.2.1⟩

theorem before_empty (images : Images) (peers : List Deploy) (client : Deploy) (x : Address) :
    Bootstrap.before x (history images peers client) = [] := by
  induction peers with
  | nil => cases h : client.index <;> simp [Bootstrap.before,history,Deploy.tx,h]
  | cons d ds ih =>
    cases h : d.index <;> simp [Bootstrap.before,history,Deploy.tx,h] at ih ⊢
    exact ih

private theorem linear (ok : Valid images peers client)
    (away : x ∉ client.addr :: peers.map Deploy.addr) :
    Bootstrap.linear x (history images peers client) = true := by
  induction peers with
  | nil => simpa [Bootstrap.linear,history,Deploy.tx,ok.clientIndex] using Ne.symm (by simpa using away : x ≠ _)
  | cons d ds ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at away
    obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero (ok.providers d (.head _))
    have tail := ih ok.tail (by simp only [List.mem_cons,not_or]; exact ⟨away.1,away.2.2⟩)
    simp [history,Bootstrap.linear,Deploy.tx,h,Ne.symm away.2.1] at tail ⊢
    exact tail

theorem starts (ok : Valid images peers client) (member : (i,x) ∈ roles peers) :
    Bootstrap.starts i x (history images peers client) = true := by
  induction peers with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (ok.providers d (.head _))
    change (i,x) ∈ (d.index,d.addr) :: roles ds at member
    rcases List.mem_cons.mp member with eq|m
    · cases eq
      have clear := linear ok.tail ok.foreign
      simp [history,Bootstrap.starts,Deploy.tx,h] at clear ⊢
      exact clear
    have ne : d.addr ≠ x := by
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp m
      exact fun same => ok.foreign (.tail _ (List.mem_map.mpr ⟨y,mem,
        (congrArg Prod.snd eq).trans same.symm⟩))
    have tail := ih ok.tail m
    simp [history,Bootstrap.starts,Deploy.tx,h,ne] at tail ⊢
    exact tail

private theorem replay (ok : Valid images peers client)
    (free : ∀ d ∈ client :: peers, Vacant j d) :
    ∃ l, locateFrom images j (history images peers client) = some ⟨l,client.tx images⟩ ∧
      (∀ d ∈ peers, l.code d.addr = d.image images) ∧
      (∀ x ∉ peers.map Deploy.addr, l.code x = j.ledger.code x) := by
  induction peers generalizing j with
  | nil =>
    refine ⟨j.ledger,?_,by simp,fun _ _ => rfl⟩
    have pass := checked (ok.created client (.head _)) (free client (.head _)) (ok.apart (.head _))
    rw [show history images [] client = [client.tx images] from rfl,locateFrom,pass]
    simp [Deploy.tx,ok.clientIndex]
  | cons d ds ih =>
    have pass := checked (ok.created d (.tail _ (.head _))) (free d (.tail _ (.head _)))
      (ok.apart (.tail _ (.head _)))
    let next := Creation.activate d.addr (d.image images) d.post j.ledger {}
    have kept (x : Address) (ne : x ≠ d.addr) : next.ledger.code x = j.ledger.code x ∧
        next.ledger.nonce x = j.ledger.nonce x := by
      simp [next,Creation.activate,Opening.enter,ne]
    have later (q) (m : q ∈ client :: ds) : Vacant next q := by
      have mem : q ∈ client :: d :: ds := by simp at m ⊢; grind
      have sender : q.sender ≠ d.addr :=
        fun eq => ok.senders q mem (.tail _ (eq.symm ▸ List.mem_cons_self))
      have addr : q.addr ≠ d.addr := fun eq => ok.foreign (List.mem_map.mpr ⟨q,m,eq⟩)
      obtain ⟨senderFree,empty,nonce⟩ := free q mem
      exact ⟨(kept _ sender).1.trans senderFree,(kept _ addr).1.trans empty,(kept _ addr).2.trans nonce⟩
    obtain ⟨l,hit,known,other⟩ := ih ok.tail later
    refine ⟨l,?_,?_,?_⟩
    · rw [show history images (d::ds) client = d.tx images :: history images ds client from rfl,
        locateFrom,pass]
      simp only [show (d.tx images).deploy = some d.index from rfl,
        beq_iff_eq,Option.some.injEq,ite_eq_right (ok.providers d (.head _))]
      exact hit
    · intro q m
      rcases List.mem_cons.mp m with rfl|member
      · rw [other _ (fun mem => ok.foreign (.tail _ mem))]
        exact Creation.activated.1
      · exact known _ member
    · intro x outside
      simp only [List.map_cons,List.mem_cons,not_or] at outside
      exact (other x outside.2).trans (kept x outside.1).1

private theorem openingVacant (d : Deploy) :
    Vacant (openingLedger (history images peers client)) d := by
  cases peers <;> exact ⟨rfl,rfl,rfl⟩

theorem located {d : Start} (ok : Valid images peers client)
    (found : locate images (history images peers client) = some d) :
    d.tx = client.tx images := by
  obtain ⟨l,hit,_⟩ := replay (j := openingLedger (history images peers client)) ok (fun _ _ => openingVacant _)
  exact congrArg Start.tx (Option.some.inj (found.symm.trans hit))

theorem available (ok : Valid images peers client)
    (accepted : images.all (fun i => Coverage.accepts i.2) = true) :
    ProjectNetwork.available images (roles peers) (history images peers client) = true := by
  obtain ⟨l,hit,known,_⟩ := replay (j := openingLedger (history images peers client)) ok (fun _ _ => openingVacant _)
  rw [ProjectNetwork.available,locate,hit]
  change ProjectNetwork.check images (roles peers) ⟨l,client.tx images⟩ = true
  simp only [ProjectNetwork.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  refine ⟨⟨⟨accepted,(ok.created client (.head _)).1⟩,?_⟩,List.all_eq_true.mpr ?_⟩
  · simpa [Start.request,Deploy.tx,roles,Function.comp_def] using ok.distinct
  · intro r m
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨native,_,boot,code,found,nonempty,_⟩ := ok.created d (.tail _ mem)
    simp [ok.providers d mem,native,found,nonempty,known d mem,Deploy.image]


private abbrev Seen := List (Nat × Address)
private abbrev Cursor := Option Bool × Seen

private theorem collect (ok : Valid images peers client)
    (step : Transaction → Cursor → Id (ForInStep Cursor))
    (grow : ∀ d ∈ peers, ∀ prev : Seen,
      step (d.tx images) (none,prev) = pure (.yield (none,(d.index,d.addr) :: prev))) (prev : Seen) :
    forIn (history images peers client) (none,prev) step =
      forIn [client.tx images] (none,(roles peers).reverse ++ prev) step := by
  induction peers generalizing prev with
  | nil => rfl
  | cons d ds ih =>
    rw [show history images (d::ds) client = d.tx images :: history images ds client from rfl,
      List.forIn_cons,grow d (.head _)]
    simpa [roles] using ih ok.tail (fun q m => grow q (.tail _ m)) ((d.index,d.addr)::prev)

/-- Explicit role selection by the DSL constructor plus the symbolic
    deployment conditions discharges the same check used by traced projects. -/
theorem binds {σ : Type} {ctor : DSL.Fixed.Constructor σ} {targets : σ → List Nat} {a : σ}
    (ok : Valid images peers client)
    (source : ctor.init ⟨client.sender.val,client.addr.val,client.now.val⟩
      (decode (ctor.inputs.flatMap DSL.Fixed.Field.layout).length client.data) = .done a)
    (same : targets a = peers.map (fun d => d.addr.val)) :
    ProjectReplay.binds ctor targets (roles peers) (history images peers client) = true := by
  dsimp only [ProjectReplay.binds]
  rw [collect ok]
  · have all : (roles peers).all (roles peers).reverse.contains = true := by
      simp only [List.all_eq_true,List.contains_iff_mem,List.mem_reverse]; exact fun _ m => m
    have eq : targets a = (roles peers).map (fun p => p.2.val) := by
      simpa [roles,Function.comp_def] using same
    simp only [List.forIn_cons,Deploy.tx,ok.clientIndex,beq_self_eq_true,↓reduceIte,source,
      List.append_nil,eq,all]
    rfl
  · intro d m prev
    simp [Deploy.tx,ok.providers d m]

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
