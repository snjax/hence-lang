import FormalEVM.IR.Auto.Batch.ProjectStart

/-! Build a network at the first client CREATE. Earlier transactions may
    call any deployed code. Their effects on storage are retained, and
    coverage includes images deployed outside the named provider roles. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
open World World.Execution Proof ServiceReplay Timed
attribute [local irreducible] World.Execution.run step

def roleItem (images : Images) (j : State) (r : Nat × Address) :=
  peer j ⟨r.2, (images[r.1]?.getD ([],[])).2, none⟩

def plan (images : Images) (roles : List (Nat × Address)) (j : State) (item : Bundle.Item) :=
  item :: roles.map (roleItem images j)

/-- Image zero belongs exclusively to the client. A peer needs an actual
    nonempty runtime at its address. The separate DSL check 'binds' checks
    deployment tags and the constructor's choice and ordering of these roles. -/
def check (images : Images) (roles : List (Nat × Address)) (d : Start) :=
  images.all (fun i => Coverage.accepts i.2) &&
    !Calls.precompile d.request.addr &&
    decide (d.request.addr :: roles.map Prod.snd).Nodup &&
    roles.all (fun r => r.1 != 0 && !Calls.precompile r.2 &&
      images[r.1]?.any (fun i => !i.2.isEmpty && d.peers.code r.2 == i.2))

structure Ready (images : Images) (roles : List (Nat × Address)) (j : State)
    (item : Bundle.Item) : Prop where
  installed : Bundle.Installed (plan images roles j item) j
  linked : ∀ v ∈ plan images roles j item, ServiceNetwork v (plan images roles j item) j Coverage.Ordinary
  decides : ServiceRoots.Decides (plan images roles j item) j
  unique : (Bundle.sites (plan images roles j item)).Nodup
  covered : ∀ a, Coverage.accepts (j.ledger.code a) = true
  role : ∀ {i x boot code}, (i,x) ∈ roles → images[i]? = some (boot,code) →
    i ≠ 0 ∧ x ≠ item.target ∧ Calls.precompile x = false ∧ j.ledger.code x = code

variable {images peers : Images} {j : State} {item : Bundle.Item} {roles : List (Nat × Address)}
    {i : Nat} {x : Address} {boot code init rt : Bytes} {txs : List Transaction} {d : Start}

theorem role_mem (h : (i,x) ∈ roles) : roleItem images j (i,x) ∈ plan images roles j item :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem h)

theorem role_image (hit : images[i]? = some (boot,code)) :
    (roleItem images j (i,x)).image = code := by simp [roleItem,peer,hit]

theorem role_post (images : Images) (j : State) (i : Nat) (x : Address) :
    (roleItem images j (i,x)).post.current = j.ledger.state.current x := rfl

private theorem traceCode (checked : ((init,rt)::peers).all (fun i => Coverage.accepts i.2) = true)
    (found : locateFrom ((init,rt)::peers) j txs = some d)
    (covered : ∀ a, Coverage.accepts (j.ledger.code a) = true) :
    (∀ a, Coverage.accepts (d.peers.code a) = true) ∧
    ∃ s fee, Creation.run (init ++ d.tx.input) d.request = .created rt s fee := by
  induction txs generalizing j with
  | nil => contradiction
  | cons t ts ih =>
    rw [locateFrom] at found
    cases h : checkTx _ j t <;> rw [h] at found <;> try contradiction
    cases kind : t.deploy with
    | none =>
      simp [kind] at found
      apply ih found
      obtain ⟨o,ran,rfl,_⟩ := Bootstrap.callEffect kind h
      have stable := (watchRun (protect := Executed) (fun _ h => h) rfl ran).2.2
      rw [stable]
      exact covered
    | some i =>
      obtain ⟨boot,code,post,gas,slot,created,rfl⟩ := Shield.createEffect kind h
      cases i with
      | zero =>
        simp only [kind,beq_self_eq_true,↓reduceIte,Option.some.injEq] at found
        subst d
        simp at slot
        obtain ⟨rfl,rfl⟩ := slot
        exact ⟨covered,post,gas,created⟩
      | succ i =>
        simp [kind] at found
        apply ih found
        intro a
        by_cases same : a = t.target
        · subst a
          simp only [Creation.activate,Opening.enter,↓reduceIte]
          exact List.all_eq_true.mp checked _ (List.mem_of_getElem? slot)
        · simp only [Creation.activate,Opening.enter,ite_eq_right same]; exact covered _

theorem linked (found : locate ((init,rt)::peers) txs = some d)
    (ok : check ((init,rt)::peers) roles d = true) :
    ∃ s fee, Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
      let entry := Creation.activate d.request.addr rt s d.peers {}
      let item := client d init rt s fee
      Ready ((init,rt)::peers) roles entry item ∧ FixedNetwork.Origin init rt item := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨checked,native⟩,distinct⟩,selected⟩ := ok
  obtain ⟨known,s,fee,created⟩ := traceCode checked found (fun _ => rfl)
  refine ⟨s,fee,created,?_,⟨d.request,d.tx.input,rfl,rfl,created,rfl⟩⟩
  let entry := Creation.activate d.request.addr rt s d.peers {}
  let item := client d init rt s fee
  let images := (init,rt)::peers
  let network := plan images roles entry item
  have all (x) : Coverage.accepts (entry.ledger.code x) = true := by
    by_cases same : x = d.request.addr
    · subst x
      simp only [entry,Creation.activate,Opening.enter,↓reduceIte]
      exact List.all_eq_true.mp checked _ (.head _)
    · simp only [entry,Creation.activate,Opening.enter,ite_eq_right same]; exact known _
  have role (i x) (m : (i,x) ∈ roles) :
      i ≠ 0 ∧ x ≠ d.request.addr ∧ Calls.precompile x = false ∧
      entry.ledger.code x = (roleItem images entry (i,x)).image := by
    have hit := List.all_eq_true.mp selected _ m
    have away : x ≠ d.request.addr := fun eq =>
      (List.nodup_cons.mp distinct).1 (List.mem_map.mpr ⟨(i,x),m,eq⟩)
    change ((i != 0 && !Calls.precompile x) && images[i]?.any _) = true at hit
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at hit
    refine ⟨hit.1.1,away,hit.1.2,?_⟩
    cases slot : images[i]? with
    | none => simp [slot] at hit
    | some pair =>
      simp [slot] at hit
      simp only [entry,Creation.activate,Opening.enter,ite_eq_right away,roleItem,peer,slot]
      exact hit.2.2
  have valid (v : Bundle.Item) (m : v ∈ network) :
      entry.ledger.code v.target = v.image ∧ entry.ledger.state.current v.target = v.post.current ∧
      Calls.precompile v.target = false := by
    rcases List.mem_cons.mp m with rfl|other
    · have h := Creation.activated (addr := d.request.addr) (code := rt) (s := s)
        (peers := d.peers) (opening := {})
      exact ⟨h.1,h.2,native⟩
    obtain ⟨⟨i,x⟩,mem,rfl⟩ := List.mem_map.mp other
    have hit := (role i x mem).2.2
    exact ⟨hit.2,rfl,hit.1⟩
  have installed : Bundle.Installed network entry := fun v m => (valid v m).1
  have links (v : Bundle.Item) (m : v ∈ network) : ServiceNetwork v network entry Coverage.Ordinary := by
    obtain ⟨code,slots,ordinary⟩ := valid v m
    refine ⟨m,installed,slots,ordinary,code ▸ all v.target,?_⟩
    intro k f eq _ allowed l g node
    exact ⟨by rw [node.images,eq]; exact all _, allowed node⟩
  refine ⟨installed,links,ServiceRoots.decideAdmission installed links,?_,all,?_⟩
  · simpa [Bundle.sites,plan,client,Function.comp_def,roleItem,peer] using distinct
  · intro i x boot code m slot
    obtain ⟨nonzero,away,ordinary,matched⟩ := role i x m
    exact ⟨nonzero,away,ordinary,matched.trans (role_image slot)⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
