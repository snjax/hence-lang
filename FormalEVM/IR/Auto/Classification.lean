import FormalEVM.IR.Auto.Settlement

namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop} {d : Endpoint σ}
    {a : σ} {j : State} {f : World.Frame} {o : Outcome} {raw : Bytes}

def Hit (f : World.Frame) (d : Endpoint σ) :=
  Region.sig (World.Pure.input f) = FixedEntry.tag d.header

def Allows (f : World.Frame) (d : Endpoint σ) :=
  Region.allowed d.header.size (World.Pure.input f)

/-- What must be true of a dispatched call before looking at its receipt.
An unknown selector, a busy guard and an ABI envelope failure all have
fixed, exact rejection costs. A recognised method keeps its proof group. -/
inductive Classification (p : Bucket.Plan) (ds : List (Endpoint σ)) (gs : List (Group σ))
    (encode : σ → List Nat) (j : State) (a : σ) (f : World.Frame) (guarded : Bool := true) : Prop where
  | busy (locked : Gate.locked j f.owner) (bill : Charge j f j (.reverted []) 120 120)
  | unknown (free : ¬Gate.locked j f.owner) (miss : ∀ d ∈ ds, ¬ Hit f d)
      (bill : Charge j f j (.reverted []) (GatedBucket.fee p f guarded + 5) (GatedBucket.fee p f guarded + 5))
  | malformed (free : ¬Gate.locked j f.owner) {d : Endpoint σ}
      (mem : d ∈ ds) (hit : Hit f d) (bad : ¬ Allows f d)
      (bill : Charge j f j (.reverted []) (FixedEntry.fee p f d.header guarded + 5)
        (FixedEntry.fee p f d.header guarded + 5))
  | selected (free : ¬Gate.locked j f.owner) {d : Endpoint σ}
      (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d)
      {g : Group σ} (group : g ∈ gs) (member : d ∈ pick ds g.indices)
      (receipt : Checked encode d a j f g.mode)

private theorem refusalCharge {cost : Nat}
    (eq : ∀ gas, run j {f with gas} =
      if gas < cost then some ⟨j,.exception,0,[]⟩ else some ⟨j,.reverted [],gas-cost,[]⟩) :
    Charge j f j (.reverted []) cost cost := by
  refine ⟨Nat.le_refl _,fun gas => (eq gas).trans ?_⟩
  split <;> rfl

theorem Complete.checked (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (free : ¬Gate.locked j f.owner)
    (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d) :
    ∃ g ∈ gs, d ∈ pick ds g.indices ∧ Checked encode d a j f g.mode := by
  obtain ⟨g,group,member,linked⟩ := ok.fromReady supply d mem
  obtain ⟨_,router⟩ := ok.routed
  have gate : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest :=
    ⟨_,by rw [← direct,image]; exact GatedBucket.installed router.router⟩
  exact ⟨g,group,member,linked.checked image native gate hit free allow initial⟩

theorem Complete.classify (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) : Classification p ds gs encode j a f := by
  by_cases busy : Gate.locked j f.owner
  · exact .busy busy ⟨Nat.le_refl _,fun gas =>
      (ok.dispatch j {f with gas} image native).1 busy⟩
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction busy
  obtain ⟨_,router⟩ := ok.routed
  by_cases found : ∃ d ∈ ds, Hit f d
  · obtain ⟨d,mem,hit⟩ := found
    by_cases allowed : Allows f d
    · obtain ⟨g,group,member,cert⟩ := ok.checked supply image native direct initial busy mem hit allowed
      exact .selected busy mem hit allowed group member cert
    exact .malformed busy mem hit allowed (refusalCharge fun gas =>
      router.malformed (f := {f with gas}) image native free (List.mem_map_of_mem mem) hit allowed)
  have miss := fun d (h : d ∈ ds) (eq : Hit f d) => found ⟨d,h,eq⟩
  refine .unknown busy miss (refusalCharge fun gas =>
    router.unknown (f := {f with gas}) image native free ?_)
  intro header here
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp here
  exact miss d h

/-- A semantic rejection includes the exact string or empty payload and a
replay in request order. There is no fallback case for arbitrary REVERT. -/
inductive Rejection (ds : List (Endpoint σ)) (j : State) (a : σ)
    (f : World.Frame) : Bytes → Prop where
  | busy (locked : Gate.locked j f.owner) : Rejection ds j a f []
  | unknown (free : ¬Gate.locked j f.owner) (miss : ∀ d ∈ ds, ¬ Hit f d) :
      Rejection ds j a f []
  | malformed (free : ¬Gate.locked j f.owner) {d : Endpoint σ}
      (mem : d ∈ ds) (hit : Hit f d) (bad : ¬ Allows f d) : Rejection ds j a f []
  | source (free : ¬Gate.locked j f.owner) {d : Endpoint σ}
      (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d) (tr : Transcript)
      (reason : Option String) (path : (Remote.program d a j f).replay tr = some (.revert reason)) :
      Rejection ds j a f (failureBytes reason)

private theorem empty {cost need : Nat} (bill : Charge j f j (.reverted []) cost need)
    (actual : run j f = some o) (rev : o.exit = .reverted raw) : raw = [] := by
  rcases bill.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · contradiction
  · exact World.Exit.reverted.inj rev.symm

theorem Classification.rejection (cert : Classification p ds gs encode j a f guarded)
    (actual : run j f = some o) (rev : o.exit = .reverted raw) : Rejection ds j a f raw := by
  cases cert with
  | busy locked bill => rw [empty bill actual rev]; exact .busy locked
  | unknown free miss bill => rw [empty bill actual rev]; exact .unknown free miss
  | malformed free mem hit bad bill => rw [empty bill actual rev]; exact .malformed free mem hit bad
  | selected free mem hit allow _ _ checked =>
    obtain ⟨tr,reason,path,rfl⟩ := (checked.settlement actual).revertPath rev
    exact .source free mem hit allow tr reason path

theorem Rejection.selected (h : Rejection ds j a f raw)
    (ok : Complete c p encode events ds gs)
    (free : ¬ Gate.locked j f.owner) (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d) :
    ∃ tr reason, (Remote.program d a j f).replay tr = some (.revert reason) ∧
      raw = failureBytes reason := by
  cases h with
  | busy lock => contradiction
  | unknown _ miss => exact False.elim (miss d mem hit)
  | malformed _ other sig bad =>
    cases ok.unique mem other (hit.symm.trans sig)
    contradiction
  | source _ other sig _ tr reason path =>
    cases ok.unique mem other (hit.symm.trans sig)
    exact ⟨tr,reason,path,rfl⟩

end FormalEVM.IR.Auto.Coverage
