import Hence.IR.Auto.Batch.PairHistory

/-! Lift a checked measure to physical storage when the measure, the invariant
and all ordinary slots survive arbitrary replacement of the binary table.
Each invocation sees the table read back from that invocation's own journal.
No logical independence of different table entries is concluded. -/
namespace Hence.IR.Auto.Batch.PairHistory
open EVM World.Execution DSL.Fixed FrameProof Coverage PairReceipts
variable {σ : Type} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {events : List Event} {ds : List (Endpoint σ)} {j : State} {a : σ} {f : World.Frame} {o : Outcome}

/-- Dispatch sees all physical cells. After classification a writer touches
one logical pair, for which the ordinary closure proof needs no key axiom. -/
private theorem shrink (step : Effects events slots pairs ds (fun _ _ => True) j a f o) :
    ∃ live, LP.Separate live ∧ Effects events slots pairs ds live j a f o := by
  rcases step with abort | ⟨d,h,m,v,g,b⟩
  · exact ⟨fun _ _ => False,by intro _ _ _ _ h; contradiction, .inl abort⟩
  refine ⟨fun i k => i = (key d f).1 ∧ k = (key d f).2, ?_, .inr ⟨d,h,m,v,g,?_⟩⟩
  · rintro a b c d ⟨ha,hb⟩ ⟨hc,hd⟩ _; exact ⟨ha.trans hc.symm,hb.trans hd.symm⟩
  exact b.imp_right fun p => ⟨fun _ => ⟨rfl,rfl⟩,p.2⟩

variable {guarded : Bool} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {p : Bucket.Plan} {gs : List (Group σ)} {r w : List Nat}
  {calls : List Invocation}
  {measure : σ → Nat} {ord : DSL.Property.Order}
/-- Close the four obligations for a replaceable record field by kernel
reduction. Refuse a dependency on the table in the invariant or measure. -/
macro "verify_pair_projection " field:ident : tactic =>
  `(tactic| (intro z m
             exact ⟨{z with $field:ident := m},rfl,rfl,id,rfl⟩))

/-- Prove total execution from successful installation and preserve any
checked order and state invariant independent of the replaceable table. -/
theorem projected
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (closed : NoPeers ds gs)
    (claim : Property.Claim safe ds measure ord)
    (refresh : ∀ z m, ∃ t, slots t = slots z ∧ pairs t = m ∧ (safe z → safe t) ∧ measure t = measure z)
    {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
    (peers : World.Calls.Ledger Accounts) (op : Opening)
    (deployed : Creation.run (boot ++ data) request = .created runtime s fee)
    (native : World.Calls.precompile request.addr = false)
    (direct : ∀ i ∈ calls, Direct request.addr i.frame) :
    runtime = code ∧ ∃ a b receipts final,
      Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final) ∧
      Fits slots b (project final request.addr) ∧ safe b ∧ ord.holds (measure a) (measure b) := by
  obtain ⟨_,_,img,a,src,exactSlots,valid,good,zero⟩ := cert.installed.deployed deployed
  subst runtime
  let addr := request.addr
  let j := Creation.activate addr code s peers op
  let ready := Ready (fun _ _ => True) slots pairs safe
  have initial : ready a s :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  obtain ⟨image,current⟩ := Creation.activated (addr := addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  let linked := fun t z => Linked addr j.ledger.code code ready t z ∧ ord.holds (measure a) (measure z)
  have first : linked j a := ⟨⟨⟨image,initial.same current⟩,rfl,rfl⟩,Property.reflexive _ _⟩
  have enter : ∀ {k z}, linked k z → ∀ t : Opening, linked (t.enter k) z :=
    fun ⟨h,pz⟩ _ => ⟨⟨⟨h.1.1,h.1.2.same rfl⟩,h.2.1,rfl⟩,pz⟩
  have one : ∀ {k z f}, linked k z → Direct addr f →
      ∃ o t, World.Execution.run k f = some o ∧ True ∧ linked o.pending t := by
    rintro k z f ⟨h,pz⟩ ⟨atCode,owner⟩
    have pre : ready z (project k f.owner) := owner.symm ▸ h.1.2
    have ⟨classified,effect⟩ := dispatch (j := k) (f := f) cert policy
      (fun _ busy => busy (owner.symm ▸ h.2.2))
      (atCode.symm ▸ h.1.1) (atCode.symm ▸ native) (atCode.trans owner.symm) pre
      (fun _ _ _ _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩)
    have peers : SupportedAt ds (groups gs r w) k z f := by
      intro free depth d here hit ok access g member part foreign
      have regular : g ∈ gs := by
        simp only [groups,List.mem_cons] at member
        rcases member with rfl | rfl | regular
        · contradiction
        · contradiction
        exact regular
      let i : Invocation := ⟨f,none⟩
      exact closed addr code ready j.ledger.code [i]
        i List.mem_cons_self h.1 h.2.1 free depth d here hit ok access g regular part foreign
    obtain ⟨o,actual⟩ := classified.existsReceipt peers
    obtain ⟨live,sep,change⟩ := shrink (effect o actual)
    have restricted : Ready live slots pairs safe z (project k f.owner) :=
      ⟨⟨pre.1.1,fun x y _ => pre.1.2 x y trivial⟩, pre.2⟩
    obtain ⟨b,step,post⟩ := close cert sep restricted change
    have same := Remote.keepImages h.2.1 actual
    let s := project o.pending f.owner
    obtain ⟨t,fields,table,valid,eq⟩ := refresh b (fun x y => s.current (LP.limit x y))
    have next : ready t s := by
      unfold ready Ready PairState.Represents Fits
      rw [fields,table]
      exact ⟨⟨post.1.1,fun _ _ _ => rfl⟩,post.2.1,valid post.2.2.1,
        fun x y => post.2.1 _ (LP.limit_lt x y)⟩
    refine ⟨o,t,actual,trivial,⟨⟨?_,owner ▸ next⟩,same,?_⟩,?_⟩
    · rw [same,← h.2.1]; exact h.1.1
    · cases step with
      | abort _ back => rw [back]; exact h.2.2
      | commit _ _ _ _ _ _ _ _ _ release => rwa [owner] at release
    rw [eq]
    have after := (claim.histories pre.2.2.1 (step.advanceProperty .nil)).2
    cases ord <;> simp only [DSL.Property.Order.holds] at pz after ⊢ <;> omega
  obtain ⟨os,t,b,ran,_,h,order⟩ := explainSeries (step := fun _ _ _ _ _ => True) enter one first direct
  exact ⟨rfl,a,b,os,t,src,ran,h.1.2.1.1,h.1.2.2.2.1,order⟩

end Hence.IR.Auto.Batch.PairHistory
