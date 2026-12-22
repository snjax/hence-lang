import Hence.IR.Auto.MigrationHistory

namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration Migration.Reader
set_option maxRecDepth 6000
set_option maxHeartbeats 350000
attribute [local irreducible] run eval drive

/-- One sufficient budget and one return floor at the proxy frame,
    independent of the number of trailing calldata bytes. -/
def proxyFloor (size gas : Nat) := (gas - lookup - forwarding size) / 64 - 20

def proxyBudget (m : DSL.Method) (fees : Fees) :=
  forwarding (StaticABI.size m) + lookup + reserve ((fees.lookup m.name).getD 0) 20

def proxyQuotes (a : DSL.Contract) (fees fees' : Fees) :=
  a.methods.map fun m => (m.name,proxyBudget m fees,proxyBudget m fees')

/-- On the active layout a successful old DSL plan must be available to
    every caller at the advertised budget. The actual journal satisfies
    both specifications with the same emitted events and result. -/
def Rights (target : Address) (d : Relay) (v : Bool) (original active : DSL.Contract)
    (l : Layout) (rt : Bytes) (fees : Fees) :=
  ∀ (j : State) (f : Frame) (m : DSL.Method) (n : Nat),
    f.owner = target → f.codeAt = f.owner → Live d active l rt v j f.owner →
    m ∈ original.methods → StaticABI.Decodes m (Pure.input f) →
    proxyBudget m fees ≤ f.gas →
    (j.depth < 1024 → Predict original m.name
      (context l (project j f.owner) (World.Execution.context j f) m (Pure.input f)) n) →
    ∃ o, run j f = some o ∧ Typed active l v (project o.pending f.owner) ∧
    if j.depth < 1024 then
      o.exit = .returned (response m n) ∧
      ∃ trace entries, (∀ a ∈ [original,active], a.admits m.name
          (context l (project j f.owner) (World.Execution.context j f) m (Pure.input f)) []
          ⟨.success n,trace⟩ (state l (project o.pending f.owner))) ∧
        Visible active (.success n) trace entries ∧
        o.pending.ledger.state.logs = commitLogs f.owner.val j.ledger.state.logs entries
    else o.exit = .reverted [] ∧ o.pending = j

private theorem transport {a b m ctx n} (keep : Retention.KeepsBehavior a b) (mem : m ∈ a.methods)
    (ok : Predict a m.name ctx n) : Predict b m.name ctx n := by
  obtain ⟨p,tryA,result⟩ := ok
  have plans := keep.plans m mem ctx []
  cases ha : a.method m.name with
  | none => simp [DSL.Contract.attempt,ha] at tryA; subst p; contradiction
  | some prior =>
    cases hb : b.method m.name with
    | none => simp [DSL.Contract.attempt,ha,hb] at tryA plans; exact (by rw [tryA] at plans; contradiction)
    | some later =>
      simp [DSL.Contract.attempt,ha,hb] at tryA plans
      exact ⟨p,by simp [DSL.Contract.attempt,hb,← plans,tryA],result⟩

private theorem copied {a b l l' rt rt' cap d f m}
    (protocol : Relay.Protocol d cap a l rt b l' rt') (mem : m ∈ a.methods)
    (dec : StaticABI.Decodes m (Pure.input f)) :
    (d.model f).data.length = StaticABI.size m := by
  have table := (Bool.and_eq_true_iff.mp protocol.checked).2
  simp only [BoundedABI.inputs,Bool.and_eq_true] at table
  have hit : EVM.read 4 f.data = EVM.methodID m.toSignature.canonical := dec.1
  change (d.table.forward f.data).length = _
  rw [ProxyWidths.Table.length,hit,(ProxyWidths.Table.covers table.1.1.1 (.inl mem)).2.2,
    Nat.min_eq_right (show StaticABI.size m ≤ f.data.length from dec.2.1.2)]

theorem Rights.checked {a b l rt fees target d v}
    (copied : ∀ (f : Frame) m, m ∈ a.methods → StaticABI.Decodes m (Pure.input f) →
      (Relay.model d f).data.length = StaticABI.size m)
    (native : Calls.precompile target = false) (iso : Isolated b l)
    (keep : Retention.KeepsBehavior a b) (serves : Relay.Serves d v b l rt)
    (cert : Routed b l rt (Costed b l rt fees)) : Rights target d v a b l rt fees := by
  intro j f m n atProxy owner live mem dec gas ok
  have ordinary : Calls.precompile f.codeAt = false := by rw [owner,atProxy]; exact native
  have hit := keep.methods _ mem
  have miss : EVM.read 4 f.data ≠ Proxy.selector := fun eq =>
    iso.selectors _ hit (dec.1.symm.trans eq)
  obtain ⟨o,ran,typed,reply⟩ := Reader.proxy (overhead := forwarding (StaticABI.size m)) serves cert live ordinary owner miss hit dec
    (by simpa only [copied f m mem dec] using overhead d j (d.model f)) gas (fun shallow => transport keep mem (ok shallow))
  refine ⟨o,ran,typed,?_⟩
  split
  next shallow =>
    rw [ite_eq_left shallow] at reply
    obtain ⟨out,trace,entries,adm,visible,logs⟩ := reply
    refine ⟨out,trace,entries,?_,visible,logs⟩
    have same := keep.steps m mem false (context l (project j f.owner) (World.Execution.context j f)
      m (Pure.input f)) [] ⟨.success n,trace⟩ _ adm.2.2.1 typed.1.2
    simp only [DSL.Contract.enter_free] at same
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact same.mpr adm
    · exact adm
  next deep => rwa [ite_eq_right deep] at reply

def ProxyRights (costs : List (String × Nat × Nat)) (readers : List Reader) (fees fees' : Fees)
    (schedule : List (List (String × Nat × Nat))) (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ProxyFunded readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior raw init rt raw' init' rt' ∧
  ∀ (d : Relay) (a b : DSL.Contract),
    Version raw a l init rt false → Version raw' b l' init' rt' false →
    Relay.Protocol d cap a l rt b l' rt' →
    costs = proxyQuotes a fees fees' ∧
    (∀ s t, RetainedAcross a l b l' s t → state l' t = state l s) ∧
    Rights target d false a a l rt fees ∧ Rights target d true a b l' rt' fees'

theorem ProxyFunded.withRights {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p raw init rt raw' init' rt' a b readers fees fees' schedule costs}
    (cert : ProxyFunded readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr
        cap l l' p true true raw init rt raw' init' rt')
    (old : Version raw a l init rt false) (new : Version raw' b l' init' rt' false)
    (first : Routed a l rt (Costed a l rt fees)) (second : Routed b l' rt' (Costed b l' rt' fees'))
    (quoted : costs = proxyQuotes a fees fees')
    (source : Migration.Declared a l) (dest : Migration.Declared b l') :
    ProxyRights costs readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr cap
      l l' p true true raw init rt raw' init' rt' := by
  refine ⟨cert,?_⟩
  intro d left right v v' protocol
  have same {x t initial c layout} {u w : DSL.Contract} (one : Version x u layout initial c t)
      (two : Version x w layout initial c t) : u = w :=
    congrArg DSL.Source.Program.contract (Option.some.inj (one.program.symm.trans two.program))
  obtain ⟨_,orig,next,_,_,_,iso,iso',old',new',_,_,migrate,_,kept⟩ := cert.1.1.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,above⟩ := cert.1.1.2.1
  have native : Calls.precompile target = false := by simp [Calls.precompile,Nat.not_le_of_lt above]
  have eq := same v old
  have eq' := same v' new
  have prior := same old' old
  have later := same new' new
  subst left right orig next
  have refl : Retention.KeepsBehavior a a :=
    ⟨fun _ h => h,rfl,fun _ h => h,fun _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨scalars,addresses,fields,_⟩ := migrate.2.1
  have included : ∀ k ∈ a.scalars ++ a.addresses, k ∈ b.scalars ++ b.addresses :=
    fun k hk => List.mem_append.mpr ((List.mem_append.mp hk).imp (scalars k) (addresses k))
  exact ⟨quoted,fun _ _ => Migration.equal source dest included fields,
    Rights.checked (fun _ _ => copied protocol) native iso refl protocol.before first,
    Rights.checked (fun _ _ => copied protocol) native iso' (kept rfl) protocol.after second⟩

/-- One budget for callers regardless of which implementation is active. -/
def jointBudget (m : DSL.Method) (fees fees' : Fees) :=
  max (proxyBudget m fees) (proxyBudget m fees')

namespace Migration.Series

/-- The next entered call after an arbitrary prefix can open a new transaction
    or continue the existing one. The prediction uses the logical snapshot
    and the old source alone, without a representation or version premise. -/
def Next (target : Address) (a b : DSL.Contract) (l l' : Layout)
    (fees fees' : Fees) (j : State) (calls : List Invocation)
    (receipts : List Outcome) (last : State) (z : Snap) : Prop :=
  ∀ (i : Invocation) (m : DSL.Method) (n : Nat),
    let f := i.frame
    let ctx : DSL.Context :=
      {read := z.2, sender := f.sender.val, static := f.readOnly, args := StaticABI.args m (Pure.input f)}
    f.owner = target → f.codeAt = target →
    m ∈ a.methods → StaticABI.Decodes m (Pure.input f) →
    jointBudget m fees fees' ≤ f.gas → Predict a m.name ctx n →
    ∃ o, series (calls ++ [i]) j = some (receipts ++ [o],o.pending) ∧
      run (i.enter last) f = some o ∧ o.exit = .returned (response m n) ∧ proxyFloor (StaticABI.size m) f.gas ≤ o.gasLeft ∧
      ∃ trace entries, (∀ d ∈ [a,if z.1 then b else a],
        d.admits m.name ctx [] ⟨.success n,trace⟩
          (state (if z.1 then l' else l) (project o.pending target))) ∧
        Visible (if z.1 then b else a) (.success n) trace entries ∧
        o.pending.ledger.state.logs = commitLogs target.val (i.enter last).ledger.state.logs entries

/-- Obtain success from the prior access certificate, then use the unique
    actual receipt to transfer the successful relay's lower gas bound. -/
theorem usable {target a b l l' fees fees' j calls receipts last z rt rt' d cap}
    (start : series calls j = some (receipts,last))
    (linked : Linked target d a b l l' rt rt' last z)
    (rights : Rights target d false a a l rt fees) (new : Rights target d true a b l' rt' fees')
    (persist : Durable l) (persist' : Durable l')
    (protocol : Relay.Protocol d cap a l rt b l' rt') (keep : Retention.KeepsBehavior a b)
    (before : Runtime a l rt) (after : Runtime b l' rt') (iso : Isolated a l)
    (retain : ∀ s t, RetainedAcross a l b l' s t → state l' t = state l s) :
    Next target a b l l' fees fees' j calls receipts last z := by
  intro i m n f ctx self owner mem dec enough prediction
  have entry : Linked target d a b l l' rt rt' (i.enter last) z := by
    unfold Invocation.enter
    split
    · exact linked
    · exact linked.reset persist persist' _
  subst target
  let layout := if z.1 then l' else l
  let active := if z.1 then b else a
  let prices := if z.1 then fees' else fees
  have h : Rights f.owner d z.1 a active layout (if z.1 then rt' else rt) prices := by
    unfold active layout prices
    cases z.1
    · exact rights
    · exact new
  have paid : proxyBudget m prices ≤ f.gas := by
    unfold prices
    split
    · exact Nat.le_trans (Nat.le_max_right _ _) enough
    · exact Nat.le_trans (Nat.le_max_left _ _) enough
  have same : context layout (project (i.enter last) f.owner)
      (World.Execution.context (i.enter last) f) m (Pure.input f) = ctx := by
    simp only [layout,context,World.Execution.context,entry.reads]
    rfl
  obtain ⟨o,ran,_,result⟩ := h (i.enter last) f m n rfl owner entry.live mem dec paid
    (fun _ => by rw [same]; exact prediction)
  have shallow : (i.enter last).depth < 1024 := by rw [entry.top]; decide
  rw [ite_eq_left shallow,same] at result
  obtain ⟨success,info⟩ := result
  refine ⟨o,appendOne start ran,ran,success,?_,info⟩
  obtain ⟨q,_,exec,step,_⟩ := one entry owner protocol keep before after retain
  have eq := Option.some.inj (ran.symm.trans exec)
  subst q
  cases step with
  | failed bad _ => rw [success] at bad; contradiction
  | activated _ hit _ _ _ => exact (iso.selectors _ mem (dec.1.symm.trans hit)).elim
  | applied _ _ _ bound _ =>
    refine Nat.le_trans ?_ bound
    unfold remaining proxyFloor
    rw [copied protocol mem dec]
    change _ ≤ (f.gas - BoundedRelay.extra d.table - forwarding (StaticABI.size m)) / 64 - 20
    have := lookupBound d.table
    omega

theorem StepFor.code {d input floor a b j z f o t} (step : StepFor d input floor a b j z f o t) :
    o.pending.ledger.code = j.ledger.code := by
  cases step with
  | failed _ rollback => rw [rollback]
  | applied _ _ _ _ same | activated _ _ _ _ same => exact same

theorem keepsCode {target d a b l l' rt rt' j z calls receipts final last}
    (path : World.Execution.Explains (Linked target d a b l l' rt rt') (BoundedStep d a b)
      calls j z receipts final last) : final.ledger.code = j.ledger.code := by
  induction path with
  | nil => rfl
  | @cons i rest j z o t rec final last _ _ _ step _ ih =>
    rw [ih,step.code]
    unfold Invocation.enter
    split <;> rfl

end Migration.Series

/-- Separate deployment from the history rule so further clients can
    be installed before the first invocation. -/
theorem ProxyRights.system {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p raw init rt raw' init' rt' readers fees fees' schedule costs}
    (cert : ProxyRights costs readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr
        cap l l' p true true raw init rt raw' init' rt') :
    ∃ (d : Relay) (a b : DSL.Contract) (xs ys : Genesis),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      EVM.Create.Sequence sender nonce d.first d.second target ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      Relay.Protocol d cap a l rt b l' rt' ∧
      costs = proxyQuotes a fees fees' ∧
      Rights target d false a a l rt fees ∧ Rights target d true a b l' rt' fees' ∧
      Durable l ∧ Durable l' ∧ Retention.KeepsBehavior a b ∧ Isolated a l ∧
      (∀ s t, RetainedAcross a l b l' s t → state l' t = state l s) ∧
      ∀ {ledger}, Account.vacant ledger d.first → Account.vacant ledger d.second →
        Account.vacant ledger target →
        ∃ s t j, Account.launch init ledger sender d.first (Genesis.cap xs (slot l) init rt) [] = some s ∧
          Account.launch init' s.ledger sender d.second (Genesis.cap ys (slot l') init' rt') [] = some t ∧
          Account.launch deploy t.ledger sender target (Genesis.cap xs (slot l) deploy code) [] = some j ∧
          Relay.Installed d a l rt rt' sender target j := by
  obtain ⟨w,a,b,xs,ys,seq,v,v',boot,protocol,deploys⟩ := cert.1.1.1.launch
  let d : Relay := ⟨⟨admin,firstAddr,secondAddr,true⟩,w,code⟩
  obtain ⟨quotes,retain,old,new⟩ := cert.2 d a b (.fixed v) (.fixed v') protocol
  obtain ⟨_,x,y,_,_,_,iso,_,w,w',map,map',_,_,keep⟩ := cert.1.1.1.1.1
  have same : x = a :=
    congrArg DSL.Source.Program.contract (Option.some.inj (w.program.symm.trans (Version.program (.fixed v))))
  have same' : y = b :=
    congrArg DSL.Source.Program.contract (Option.some.inj (w'.program.symm.trans (Version.program (.fixed v'))))
  subst x y
  exact ⟨d,a,b,xs,ys,rfl,rfl,seq,v,v',boot,protocol,quotes,old,new,map.stable,map'.stable,
    keep rfl,iso,retain,deploys⟩

/-- Given the three vacant deployment addresses, the checked CREATE sequence
    establishes the preconditions for any finite list of proxy invocations.
    A sufficiently funded continuation of the original DSL must succeed.
    No hypothesis about the version, depth, layout or code after the prefix. -/
theorem ProxyRights.histories {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p raw init rt raw' init' rt' readers fees fees' schedule costs}
    (cert : ProxyRights costs readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr
        cap l l' p true true raw init rt raw' init' rt') :
    ∃ (d : Relay) (a b : DSL.Contract) (xs ys : Genesis),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      EVM.Create.Sequence sender nonce d.first d.second target ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      Relay.Protocol d cap a l rt b l' rt' ∧
      costs = proxyQuotes a fees fees' ∧
      Rights target d false a a l rt fees ∧ Rights target d true a b l' rt' fees' ∧
      ∀ {ledger}, Account.vacant ledger d.first → Account.vacant ledger d.second →
        Account.vacant ledger target →
        ∃ s t j, Account.launch init ledger sender d.first (Genesis.cap xs (slot l) init rt) [] = some s ∧
          Account.launch init' s.ledger sender d.second (Genesis.cap ys (slot l') init' rt') [] = some t ∧
          Account.launch deploy t.ledger sender target (Genesis.cap xs (slot l) deploy code) [] = some j ∧
          Relay.Installed d a l rt rt' sender target j ∧
          ∀ calls : List Invocation, (∀ i ∈ calls, i.frame.owner = target ∧ i.frame.codeAt = target) →
            ∃ receipts final last, series calls j = some (receipts,final) ∧
              World.Execution.Explains (Series.Linked target d a b l l' rt rt') (Series.BoundedStep d a b)
                calls j (false,state l (project j target)) receipts final last ∧
              Series.Linked target d a b l l' rt rt' final last ∧
              Series.Next target a b l l' fees fees' j calls receipts final last := by
  obtain ⟨d,a,b,xs,ys,img,cfg,seq,v,v',boot,protocol,quotes,old,new,stable,stable',keep,iso,retain,deploys⟩ := cert.system
  refine ⟨d,a,b,xs,ys,img,cfg,seq,v,v',boot,protocol,quotes,old,new,?_⟩
  intro ledger free free' freeProxy
  obtain ⟨s,t,j,r,r',rProxy,start⟩ := deploys free free' freeProxy
  have top : j.depth = 0 := by
    have launch := rProxy
    unfold Account.launch at launch
    split at launch
    · split at launch <;> cases launch
      rfl
    · contradiction
  refine ⟨s,t,j,r,r',rProxy,start,?_⟩
  intro calls ok
  obtain ⟨receipts,final,last,runSeries,steps,linked⟩ :=
    Series.histories protocol keep v.runtime v'.runtime stable stable' retain start top calls ok
  exact ⟨receipts,final,last,runSeries,steps,linked,
    Series.usable runSeries linked old new stable stable' protocol keep v.runtime v'.runtime iso retain⟩

end Hence.IR.Auto
