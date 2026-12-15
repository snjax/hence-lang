import FormalEVM.IR.Auto.Batch.AccountConservation

/-! Lift conservation through the complete local API and the actual creation
image. No per-call hypotheses about the result, ABI or gas are needed. -/
namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 900000

variable {σ : Type} {cols : Columns σ} {init code : Bytes} {ds : List (Endpoint σ)}
    {ctor : Constructor σ} {addr : World.Address} {j : State} {a : σ} {f : World.Frame}

def Valid (cols : Columns σ) (addr : World.Address) (code : Bytes) (j : State) (a : σ) :=
  Coverage.Online addr code (Ready cols) j a ∧ Issued cols a

theorem Valid.sum (h : Valid cols addr code j a) :
    Sum ((project j addr).current 1) (physical (project j addr)) :=
  h.1.2.physicalSum h.2

private theorem Valid.opening (h : Valid cols addr code j a) (op : Opening) :
    Valid cols addr code (op.enter j) a :=
  ⟨⟨h.1.1,⟨h.1.2.shares,h.1.2.funds,h.1.2.fits,h.1.2.widths⟩⟩,h.2⟩

def Step (cols : Columns σ) (ds : List (Endpoint σ)) (j : State) (a : σ) (f : World.Frame) (o : Outcome) (b : σ) :=
  (a = b ∧ (project o.pending f.owner).current = (project j f.owner).current ∧
    (project o.pending f.owner).logs = (project j f.owner).logs) ∨
  (∃ d ∈ ds, Region.sig (World.Pure.input f) = FixedEntry.tag d.header ∧
    o.exit = .returned (FrameProof.successBytes (FrameProof.WidthGuard.acknowledges d.header)) ∧
    ∃ r, d.admit a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) = .done r ∧
      r.state = b ∧ applied cols d.header f.sender.val f.owner.val
        (recipient d.header (Surface.params d.header (World.Pure.input f)))
        (route d.header (WP.words (World.Pure.input f))) a
        (project j f.owner) (project o.pending f.owner) (.done r))

private def Next (cols : Columns σ) (ds : List (Endpoint σ)) (code : Bytes) (j : State) (a : σ) (f : World.Frame) :=
  ∃ o b, World.Execution.run j f = some o ∧ Step cols ds j a f o b ∧ Valid cols f.owner code o.pending b

private theorem Valid.unchanged (h : Valid cols f.owner code j a) {o : Outcome}
    (eq : World.Execution.run j f = some o) (same : o.pending = j) : Next cols ds code j a f := by
  refine ⟨o,a,eq,Or.inl ⟨rfl,?_,?_⟩,?_⟩ <;> rw [same]
  exact h

private theorem Methods.uniform (h : Methods cols code ds (Funded cols)) : Runtime cols code ds (Funded cols) := by
  unfold Methods at h
  split at h
  next all =>
    obtain ⟨p,rows,checked,view⟩ := h
    refine ⟨p,rows,checked,fun d mem => ?_⟩
    rw [ite_eq_left (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all d mem)).1]
    exact Or.inl (view d mem)
  exact h

-- Avoid reducing the symbolic Keccak in the constructor-name style lint.
set_option linter.constructorNameAsVariable false in
private theorem Reader.effects {c : Bytes} {p : Bucket.Plan} {d : Endpoint σ}
    (link : Reader cols c p d) (img : j.ledger.code f.codeAt = c)
    (pre : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (ready : Ready cols a (project j f.owner)) (unlocked : ¬Gate.locked j f.owner) :
    if Region.allowed d.header.size (World.Pure.input f) then
      ∃ cap rev data, ∃ t : Storage.State, t.current = (project j f.owner).current ∧
        t.logs = (project j f.owner).logs ∧ Gate.Tariff j f cap rev data t
    else World.Execution.run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩ := by
  rcases link with ordinary | ⟨_,pair⟩
  · have h := (ordinary j f a img pre hit ready).2 unlocked
    split at h <;> rename_i pass <;> simp only [pass,↓reduceIte]
    · obtain ⟨cap,rev,data,t,agree,paid⟩ := h
      refine ⟨cap,rev,data,t,?_,?_,paid⟩
      all_goals rcases agree with ⟨_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩ <;> rfl
    exact h
  · have h := (pair j f a img pre hit ready).2 unlocked
    split at h <;> rename_i pass <;> simp only [pass,↓reduceIte]
    · obtain ⟨cap,rev,data,t,⟨result,_⟩,paid⟩ := h
      refine ⟨cap,rev,data,t,?_,?_,paid⟩
      all_goals split at result <;> rw [result.2.2] <;> rfl
    exact h

private theorem Methods.next (cert : Methods cols code ds (Funded cols)) (safe : Stable (Issued cols) ds)
    (h : Valid cols addr code j a) (native : World.Calls.precompile addr = false)
    (direct : Coverage.Direct addr f)
    (permission : ∀ d ∈ ds, Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
      spends d.header → PairAt cols a (project j f.owner) (WP.words (World.Pure.input f) 4) f.sender.val) :
    ∃ o b, World.Execution.run j f = some o ∧ Step cols ds j a f o b ∧ Valid cols addr code o.pending b := by
  obtain ⟨image,rfl⟩ := direct
  change Next cols ds code j a f
  obtain ⟨p,_,router,all⟩ := cert.uniform
  have img : j.ledger.code f.codeAt = code := image.symm ▸ h.1.1
  have pre : World.Calls.precompile f.codeAt = false := image.symm ▸ native
  by_cases lock : Gate.locked j f.owner
  · have gate := GatedBucket.installed router.router
    rw [←img] at gate
    apply h.unchanged (gate.run_locked (f := f) pre lock)
    unfold Gate.refusal
    split <;> rfl
  by_cases hit : ∃ d ∈ ds, Region.sig (World.Pure.input f) = FixedEntry.tag d.header
  case neg =>
    have miss := router.unknown img pre (Classical.byContradiction lock) (by
      intro hd mem
      obtain ⟨d,member,rfl⟩ := List.mem_map.mp mem
      exact fun eq => hit ⟨d,member,eq⟩)
    split at miss <;> exact h.unchanged miss rfl
  obtain ⟨d,mem,same⟩ := hit
  have link := all d mem
  split at link
  · have answer := link.effects img pre same h.1.2 lock
    split at answer
    case isFalse => split at answer <;> exact h.unchanged answer rfl
    obtain ⟨_,_,_,t,currents,logs,_,_,_,_,eq⟩ := answer
    specialize eq f.gas
    split at eq
    · exact h.unchanged eq rfl
    refine ⟨_,a,eq,Or.inl ⟨rfl,?_,?_⟩,⟨h.1.1,?_⟩,h.2⟩
    · exact (congrArg Storage.State.current (project_patch j f.owner t)).trans currents
    · exact (congrArg Storage.State.logs (project_patch j f.owner t)).trans logs
    change Ready cols a (project (patch j f.owner t) f.owner)
    rw [project_patch]
    exact ⟨currents ▸ h.1.2.shares,fun k hk => by rw [currents,h.1.2.funds k hk],
      h.1.2.fits,h.1.2.widths⟩
  · obtain ⟨_,_,_,guarded⟩ := link
    have answer := (guarded j f a img pre same ⟨⟨h.1.2,h.2⟩,permission d mem same⟩).2 lock
    split at answer
    case isFalse => unfold FrameProof.WidthGuard.refused at answer; split at answer <;> exact h.unchanged answer rfl
    split at answer
    case isFalse => unfold FrameProof.WidthGuard.refused at answer; split at answer <;> exact h.unchanged answer rfl
    split at answer
    · exact h.unchanged answer rfl
    obtain ⟨_,_,rev,t,_,post,eq⟩ := answer
    specialize eq f.gas
    unfold FrameProof.result at eq
    split at eq
    · exact h.unchanged eq rfl
    dsimp only [after] at post
    split at post
    · exact h.unchanged eq (by rw [post.1]; exact patch_project j f.owner)
    have keep := safe d mem a (Surface.message j f) (Surface.params d.header (World.Pure.input f))
      h.2 ⟨f.sender.isLt,f.owner.isLt,j.ledger.state.timestamp.isLt⟩
    cases out : d.admit a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) with
    | done r =>
      rw [out] at post keep
      have changeBook := post.2.2
      refine ⟨_,r.state,eq,Or.inr ⟨d,mem,same,ite_eq_right ‹_›,r,out,rfl,?_⟩,⟨h.1.1,?_⟩,keep⟩
      · change applied _ _ _ _ _ _ _ _ (project (patch j f.owner t) f.owner) _
        rw [project_patch]
        exact post
      · change Ready _ _ (project (patch j f.owner t) f.owner)
        rw [project_patch]
        exact changeBook.ready h.1.2
    | _ => rw [out] at post; contradiction

/-- Archived certificates replay every write under Ready alone. Such a
package also works with the stricter premise. There is no reverse coercion. -/
instance : Coe (Package cols init code ctor ds)
    (Package cols init code ctor ds (Funded cols)) where
  coe cert := by
    refine ⟨cert.creation,?_⟩
    have old := cert.runtime
    unfold Methods at old ⊢
    split <;> rename_i h <;> simp only [h,ite_true] at old
    · exact old
    obtain ⟨p,rows,checked,link⟩ := old
    refine ⟨p,rows,checked,fun d mem => ?_⟩
    specialize link d mem
    split at link <;> rename_i v <;> simp only [v,ite_true]
    · exact link
    obtain ⟨valid,ts,faithful,run⟩ := link
    exact ⟨valid,ts,faithful,fun j f a img native same book => run j f a img native same ⟨book.1.1,book.2⟩⟩

/-- The obligation is imposed independently of the proposed certificate. -/
structure Conserved (cols : Columns σ) (init code : Bytes) (ctor : Constructor σ)
    (ds : List (Endpoint σ)) : Prop extends Package cols init code ctor ds (Funded cols) where
  stable : Stable (Issued cols) ds

/-- A 320-bit pair cannot be injected into a single 256-bit slot. The
actual hash separation premise is scoped to the pairs of interest. Callers
can include any other pairs whose values they also want to observe. -/
def Aligned (cols : Columns σ) (live : LP.Scope) (a : σ) (s : Storage.State) :=
  ∀ x y, live x y → s.current (LP.limit x y) = cols.limits a x y ∧ cols.limits a x y < modulus

def Covers (ds : List (Endpoint σ)) (live : LP.Scope) (calls : List Invocation) :=
  ∀ i ∈ calls, ∀ d ∈ ds, Region.sig (World.Pure.input i.frame) = FixedEntry.tag d.header →
    let input := World.Pure.input i.frame
    (∀ z, recipient d.header (Surface.params d.header input) = some z → live i.frame.sender.val z) ∧
    (pairView d → live (WP.words input 4) (WP.words input 36)) ∧
    (spends d.header → live (WP.words input 4) i.frame.sender.val)

/-- Only invocations that spend a hashed permission depend on its stored
value. A history without these calls still has unconditional conservation. -/
def Separated (ds : List (Endpoint σ)) (calls : List Invocation) :=
  ∀ i ∈ calls, ∀ d ∈ ds, Region.sig (World.Pure.input i.frame) = FixedEntry.tag d.header →
    spends d.header → ∃ live, LP.Separate live ∧ Covers ds live calls

private theorem admittedWidth {d : Endpoint σ} {ctx : Context} {args : List Nat}
    {r : DSL.Fixed.Result σ} (ok : d.admit a ctx args = .done r) :
    ∀ z, recipient d.header args = some z → z < 2^160 := by
  unfold Endpoint.admit at ok
  split at ok
  · rename_i accepted
    intro z hz
    unfold recipient at hz
    split at hz
    · rename_i layout
      cases args with
      | nil => contradiction
      | cons x xs =>
        simp at hz
        subst x
        simp [Header.accepts,layout,DSL.Fixed.accepts,Atom.accepts] at accepted
        exact accepted.1
    · contradiction
  · contradiction

private theorem Mutation.aligned {b : σ} {s t : Storage.State} {owner : Nat}
    {dst : Option Nat} {journal : List Storage.Log} {live : LP.Scope}
    {h : Header} {w : Nat → Nat}
    (mutation : Mutation cols owner dst (route h w) a b s t journal) (src : owner < 2^160)
    (width : ∀ z, dst = some z → z < 2^160)
    (scope : ∀ z, dst = some z → live owner z) (via : spends h → live (w 4) owner)
    (sep : LP.Separate live)
    (start : Aligned cols live a s) : Aligned cols live b t := by
  intro x y hx
  have old := start x y hx
  have diff := (LP.distinct src x y).symm
  by_cases usePair : spends h
  · rw [route,ite_eq_left usePair] at mutation
    obtain ⟨_,src,dest,fits,table,_,_,_,slots,_⟩ := mutation
    have same : LP.limit x y = LP.limit (w 4) owner ↔ x = w 4 ∧ y = owner :=
      ⟨sep hx (via usePair),by rintro ⟨rfl,rfl⟩; rfl⟩
    rw [slots,congrFun (congrFun table x) y]
    simp only [FrameProof.assign,same,ite_eq_right (LP.distinct src x y).symm,
      ite_eq_right (LP.distinct dest x y).symm]
    split
    · exact ⟨rfl,fits⟩
    exact old
  rw [route,ite_eq_right usePair] at mutation
  cases dst with
  | none =>
    have small : LP.limit x y ≠ 1 := Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (by decide) (LP.limit_ge x y))
    rw [mutation.current,mutation.unchanged]
    simp only [FrameProof.assign,ite_eq_right diff,ite_eq_right small]
    exact old
  | some z =>
    rcases mutation.2 with ⟨keep,_,_,_,slots,_⟩ | ⟨_,_,slots,fits,table⟩
    · rw [slots,keep]
      simp only [FrameProof.assign,ite_eq_right diff,
        ite_eq_right (LP.distinct (width z rfl) x y).symm]
      exact old
    · have same : LP.limit x y = LP.limit owner z ↔ x = owner ∧ y = z :=
        ⟨sep hx (scope z rfl),by rintro ⟨rfl,rfl⟩; rfl⟩
      rw [slots,congrFun (congrFun table x) y]
      simp only [FrameProof.assign,same]
      split
      · exact ⟨rfl,fits⟩
      exact old

private theorem execute {calls allCalls : List Invocation}
    (methods : Methods cols code ds (Funded cols)) (safe : Stable (Issued cols) ds)
    (native : World.Calls.precompile addr = false)
    (start : Valid cols addr code j a)
    (aligned : ∀ live, LP.Separate live → Covers ds live allCalls → Aligned cols live a (project j addr))
    (direct : ∀ i ∈ calls, Coverage.Direct addr i.frame) (separate : Separated ds allCalls)
    (subset : ∀ i ∈ calls, i ∈ allCalls) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Valid cols addr code) (Step cols ds) calls j a receipts final last ∧
      Valid cols addr code final last ∧
      ∀ live, LP.Separate live → Covers ds live allCalls → Aligned cols live last (project final addr) := by
  -- Carry the same pair scope through the entire suffix, including when
  -- the writer of a pair was the only call touching that pair.
  induction calls generalizing j a with
  | nil => exact ⟨[],j,a,rfl,.nil start,start,aligned⟩
  | cons i rest ih =>
    have entry : Valid cols addr code (i.enter j) a := by
      unfold Invocation.enter; split; exact start; exact start.opening _
    have current : ∀ live, LP.Separate live → Covers ds live allCalls →
        Aligned cols live a (project (i.enter j) i.frame.owner) := by
      intro live sep scope
      rw [(direct i (by simp)).2]
      unfold Invocation.enter
      split <;> exact aligned live sep scope
    have member := subset i (by simp)
    obtain ⟨o,b,run,step,next⟩ := methods.next safe entry native (direct i (by simp)) (by
      intro d mem hit needed
      obtain ⟨live,sep,scope⟩ := separate i member d mem hit needed
      exact current live sep scope _ _ ((scope i member d mem hit).2.2 needed))
    have keeps : ∀ live, LP.Separate live → Covers ds live allCalls →
        Aligned cols live b (project o.pending addr) := by
      intro live sep scope
      rw [← (direct i (by simp)).2]
      rcases step with ⟨rfl,eq,_⟩ | ⟨d,mem,tag,_,r,ok,rfl,change⟩
      · intro x y h
        rw [eq]
        exact current live sep scope x y h
      · have touched := scope i member d mem tag
        exact Mutation.aligned change.2.2 i.frame.sender.isLt (admittedWidth ok)
          touched.1 touched.2.2 sep (current live sep scope)
    obtain ⟨receipts,final,last,runTail,steps,endState,rep⟩ := ih next keeps
      (fun x hx => direct x (List.mem_cons_of_mem _ hx))
      (fun x hx => subset x (List.mem_cons_of_mem _ hx))
    refine ⟨_,_,_,?_,.cons start entry run step steps,endState,rep⟩
    simp [series,run,runTail]

/-- All direct invocations, including malformed inputs, lock, static or gas
failures. The support and the equality of sums hold at every boundary of
the physical history by `Valid.sum`, starting with the constructor result. -/
def HistoriesFor (cols : Columns σ) (init : Bytes) (ctor : Constructor σ) (ds : List (Endpoint σ)) : Prop :=
  ∀ {data code : Bytes} {r : Creation.Request} {s : Storage.State} {fee : Nat},
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    ∀ (peers : World.Calls.Ledger World.Execution.Accounts) (op : Opening)
      (calls : List Invocation), (∀ i ∈ calls, Coverage.Direct r.addr i.frame) → Separated ds calls →
    ∃ a receipts final last,
      Timed.invoke ctor r [] = .done a ∧ EmptyBook cols a ∧
      series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      Explains (Valid cols r.addr code) (Step cols ds) calls
        (Creation.activate r.addr code s peers op) a receipts final last ∧
      Valid cols r.addr code final last ∧
      Sum ((project final r.addr).current 1) (physical (project final r.addr)) ∧
      ∀ live, LP.Separate live → Covers ds live calls →
        Aligned cols live last (project final r.addr)

theorem Conserved.historiesFor (cert : Conserved cols init code ctor ds) :
    HistoriesFor cols init ctor ds := by
  intro data deployed r s fee created native peers op calls direct separate
  obtain ⟨_,_,_,methods,a,ok,empty,blank,online⟩ := cert.toPackage.launch created peers op
  have start : Valid cols r.addr deployed (Creation.activate r.addr deployed s peers op) a :=
    ⟨online,empty.issued⟩
  refine ⟨a,?_⟩
  obtain ⟨receipts,final,last,actual,steps,h,aligned⟩ := execute methods cert.stable native start
    (by
      intro live sep scope x y hx
      have zero : cols.limits a = fun _ _ => 0 := congrArg Prod.snd empty.2
      rw [Creation.activated.2,blank,zero]
      exact ⟨rfl,show 0 < modulus by decide⟩)
    direct separate (fun _ h => h)
  exact ⟨receipts,final,last,ok,empty,actual,steps,h,h.sum,aligned⟩

/-- Existing package statements hide the ABI list in this projection.
The accompanying Conserved certificate also proves historiesFor for the
specific source methods, including the exact successful response. -/
def Histories (cols : Columns σ) (init : Bytes) (ctor : Constructor σ) : Prop :=
  ∃ methods, HistoriesFor cols init ctor methods

theorem Conserved.histories (cert : Conserved cols init code ctor ds) :
    Histories cols init ctor := ⟨ds,cert.historiesFor⟩

end FormalEVM.IR.Auto.Batch.Accounts
