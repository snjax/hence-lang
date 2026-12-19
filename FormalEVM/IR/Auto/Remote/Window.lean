import FormalEVM.World.Window
import FormalEVM.IR.Auto.Remote.Total
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.Remote.Publication
import FormalEVM.IR.Auto.Remote.Table
import FormalEVM.IR.Auto.Remote.Sequence.Table

/-! Replay the dispatch before testing the lock. A successful busy invocation
must be the exact read of a certified scalar slot, even on arbitrary states. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Window
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 400000
set_option maxRecDepth 16000

variable {σ : Type} {c : EVM.Bytes} {p : Bucket.Plan} {j : State} {f : World.Frame}
  {hs : List Header} {rows : List FixedEntry.Row} {h : Header} {m : Bucket.Method}
  {ds : List (Endpoint σ)} {indices labels tags : List Nat} {pc : Nat}
  {layout : List (Surface.FieldRead σ)} {writes : List Nat}
  {pre : σ → Storage.State → Prop} {encode : σ → List Nat}

def test (c : EVM.Bytes) (pc dest : Nat) :=
  Region.sees c pc [.op 95,.op 92,.lit 1 dest,.op 87] && decide (dest ∈ jumpdests c)

theorem test_ok {dest : Nat} (ok : test c pc dest = true) : Gate.Check c pc dest := by
  simp only [test,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1.1,ok.1.2.2.1.2,ok.1.2.2.2,ok.2⟩

def Route (j : State) (f : World.Frame) (pc : Nat) :=
  ∃ cost, ∀ gas, Gate.Linear (proc f {} j gas) cost (proc f ⟨pc,[],[]⟩ j (gas-cost))

private theorem route (ok : FixedEntry.Checked c p hs rows false)
    (img : j.ledger.code f.codeAt = c) (member : m ∈ p.methods)
    (gate : FixedEntry.gate false c p m h.size = true)
    (hit : Region.sig (Pure.input f) = m.tag) (allow : Region.allowed h.size (Pure.input f)) :
    Route j f (Bucket.body m.pc h.size) := by
  subst c
  exact ⟨_,fun gas => Gate.Linear.pure (p := proc f {} j gas)
    (ok.allowedPath (h := h) member hit gate allow)⟩

theorem Route.opened (path : Route j f pc)
    (check : Gate.Check (j.ledger.code f.codeAt) pc dest)
    (free : j.ledger.state.transient f.owner 0 = 0) : Route j f (pc+5) := by
  obtain ⟨k,path⟩ := path
  refine ⟨k+115,fun gas => ?_⟩
  have step := Gate.Check.opened (p := proc f ⟨pc,[],[]⟩ j (gas-k)) check (by simp [proc]) free
  simpa only [Gate.opened,Gate.moved,proc,next,Nat.sub_sub] using (path gas).trans step

def Denied (j : State) (f : World.Frame) :=
  ∃ a, run j f = some a ∧ a.pending = j ∧ a.observed = [] ∧ a.exit.success = false

private theorem refused (ok : FixedEntry.Checked c p hs rows false)
    (img : j.ledger.code f.codeAt = c) (native : Calls.precompile f.codeAt = false)
    (check : test c pc (GatedBucket.rejectPC p false) = true)
    (path : Route j f pc) (busy : Gate.locked j f.owner) : Denied j f := by
  subst c
  obtain ⟨cost,path⟩ := path
  simp only [Denied,Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change ∃ a, eval j (proc f {} j f.gas) = some a ∧ _
  by_cases low : f.gas < cost
  · exact ⟨_,(path _).low low j,rfl,rfl,rfl⟩
  rw [(path _).paid (Nat.le_of_not_gt low)]
  exact ⟨_,Gate.Check.refused (p := proc f ⟨pc,[],[]⟩ j (f.gas-cost))
    (test_ok check) (GatedBucket.rejection ok.router) (by simp [proc]) busy j,
    Gate.refusal_entry ..,Gate.refusal_empty ..,Gate.refusal_failed ..⟩

private theorem malformed (ok : FixedEntry.Checked c p hs rows false)
    (img : j.ledger.code f.codeAt = c) (native : Calls.precompile f.codeAt = false)
    (mem : h ∈ hs) (hit : Region.sig (Pure.input f) = FixedEntry.tag h)
    (bad : ¬Region.allowed h.size (Pure.input f)) : Denied j f := by
  subst c
  obtain ⟨m,member,eq,guard⟩ := ok.binding mem
  have travel := ok.path (h := h) member (hit.trans eq) guard
  rw [ite_eq_right bad] at travel
  have path := Gate.Linear.pure (p := start j f) travel
  let stack := FixedEntry.remaining p (Pure.input f)
  have denial := Gate.Deny.linear (q := next (start j f) (FixedEntry.charge p h.size (Pure.input f)) ⟨GatedBucket.rejectPC p false,stack,[]⟩ j) (s := stack) (m := []) (GatedBucket.rejection ok.router)
    path rfl (by unfold stack FixedEntry.remaining; split <;> simp) j
  simp only [Denied,Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change ∃ a, eval j (start j f) = some a ∧ _
  rw [denial,Gate.rejected]
  split <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

def Read (j : State) (f : World.Frame) (slot : Nat) :=
  ∃ cap, Gate.Tariff j f cap false (write 32 ((project j f.owner).current slot))
    ((project j f.owner).touch slot)

private theorem read {r : Surface.FieldRead σ} {tr : WP.Trace}
    (img : j.ledger.code f.codeAt = c) (native : Calls.precompile f.codeAt = false)
    (path : Route j f pc) (scan : jumpdests c = labels)
    (trace : tr.check c labels pc = true) (scalar : r.count = none)
    (proof : Surface.Implements r tr) : Read j f r.slot := by
  subst c
  let s := project j f.owner
  let i := Pure.input f
  let Q : WP.Post := fun rev data t => rev = false ∧ data = write 32 (s.current r.slot) ∧ t = s.touch r.slot
  have want : Surface.wanted r s (WP.words i 4) Q := by
    simp [Surface.wanted,scalar,Surface.fetch,Q]
  obtain ⟨b,_,_,_,⟨rfl,rfl,rfl⟩,cost,need,le,_,drive⟩ :=
    WP.Trace.sound (o := ⟨pc,[],[]⟩) (cap := 0) scan trace ⟨0,0,.refl _ _,Nat.le_refl _⟩
      (proof (WP.words i) i (context j f) s Q want)
  obtain ⟨k,path⟩ := path
  refine ⟨k+need,k+cost,k+need,by omega,Nat.le_refl _,fun gas => ?_⟩
  simp only [Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change eval j (proc f {} j gas) = _
  by_cases low : gas < k
  · rw [ite_eq_left (show gas < k+need by omega)]
    exact (path _).low low j
  rw [(path _).paid (Nat.le_of_not_gt low)]
  have last := eval_storage_at (j := j) (f := f) (drive (gas-k)) (by split <;> simp)
  simp only [show (gas-k < need) = (gas < k+need) by apply propext; omega] at last
  split at last <;> rename_i x <;> simpa [proc,observe,Pure.observed,s,x,Nat.sub_sub] using last

def Entry (c : EVM.Bytes) (allowed : List (Surface.FieldRead σ)) (h : Header) :=
  ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false → Region.sig (Pure.input f) = FixedEntry.tag h →
    Region.allowed h.size (Pure.input f) → Gate.locked j f.owner →
    Denied j f ∨ ∃ r ∈ allowed, r.endpoint.header = h ∧ Read j f r.slot

def Policy (c : EVM.Bytes) (allowed : List (Surface.FieldRead σ)) :=
  ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false → Gate.locked j f.owner →
    Denied j f ∨ ∃ r ∈ allowed, Region.sig (Pure.input f) = FixedEntry.tag r.endpoint.header ∧
      Region.allowed r.endpoint.header.size (Pure.input f) ∧ Read j f r.slot

theorem Policy.screened (policy : Policy c layout) : Gate.Screened c := by
  intro j f a img native busy ran
  rcases policy j f img native busy with ⟨b,actual,kept,quiet,failed⟩|⟨r,_,_,allow,_,_,_,_,_,all⟩
  · cases Option.some.inj (ran.symm.trans actual)
    exact ⟨congrArg (·.ledger) kept,quiet,by simp [failed]⟩
  have eq := Option.some.inj (ran.symm.trans (all f.gas))
  split at eq <;> subst a
  · exact ⟨rfl,rfl,fun _ => allow.1⟩
  · refine ⟨?_,rfl,fun _ => allow.1⟩
    exact congrArg (·.ledger) (patch_project j f.owner)

theorem policy (ok : FixedEntry.Checked c p hs rows false)
    (all : ∀ h ∈ hs, Entry c layout h) : Policy c layout := by
  intro j f img native busy
  by_cases selected : ∃ h ∈ hs, Region.sig (Pure.input f) = FixedEntry.tag h
  · obtain ⟨h,mem,hit⟩ := selected
    by_cases allow : Region.allowed h.size (Pure.input f)
    · rcases all h mem j f img native hit allow busy with denied|⟨r,m,rfl,got⟩
      · exact .inl denied
      · exact .inr ⟨r,m,hit,allow,got⟩
    exact .inl (malformed ok img native mem hit allow)
  · have miss := (ok.absent (i := Pure.input f)).mpr (by simpa using selected)
    have eq := GatedBucket.deniedAt ok.router img native (by simp) miss (.inr ok.closed)
    left
    unfold Denied
    rw [eq]
    split <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

variable {rs allowed : List (Surface.FieldRead σ)} {ts : List WP.Trace}

def checkReads (c : EVM.Bytes) (p : Bucket.Plan) (labels writes : List Nat) :
    List (Surface.FieldRead σ) → List Nat → List WP.Trace → Bool
  | [], [], [] => true
  | r::rs, tag::tags, t::ts =>
    let size := r.endpoint.header.size
    decide (r.count = none) && p.methods.any (fun m =>
      let start := Bucket.body m.pc size
      decide (m.tag = tag) && FixedEntry.gate false c p m size &&
      if r.slot ∈ writes then test c start (GatedBucket.rejectPC p false) && t.check c labels (start+5)
      else t.check c labels start) && checkReads c p labels writes rs tags ts
  | _, _, _ => false

def exposed (rs : List (Surface.FieldRead σ)) (writes : List Nat) :=
  rs.filter (fun r => decide (r.slot ∉ writes))

theorem getters (ok : FixedEntry.Checked c p hs rows false) (scan : jumpdests c = labels)
    (bytes : checkReads c p labels writes rs tags ts = true) (lifted : Surface.semantics rs ts)
    (member : rs ⊆ layout) (known : rs.map (fun r => r.endpoint.header) ⊆ hs)
    (wire : rs.map (fun r => FixedEntry.tag r.endpoint.header) = tags) :
    ∀ d ∈ rs.map Surface.FieldRead.endpoint, Surface.View c p d (Surface.Represents layout) false ∧
      Entry c (exposed layout writes) d.header := by
  subst tags
  induction rs generalizing ts with
  | nil => simp
  | cons r rs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.map_cons,checkReads,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at bytes
      obtain ⟨⟨scalar,m,mem,⟨tag,gate⟩,trace⟩,rest⟩ := bytes
      obtain ⟨realized,tail⟩ := lifted
      intro d hd
      rcases List.mem_cons.mp hd with rfl|later
      · have holds := member (List.mem_cons_self (a:=r))
        constructor
        · intro j f a img native hit rep
          refine ⟨trivial,fun free => ?_⟩
          have zero : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction free
          split
          next allow =>
            have path := route (h:=r.endpoint.header) ok img mem gate (hit.trans tag.symm) allow
            have fetched : Read j f r.slot := by
              split at trace
              · obtain ⟨guard,valid⟩ := Bool.and_eq_true_iff.mp trace
                exact read img native (path.opened (by rw [img]; exact test_ok guard) zero) scan valid scalar realized
              · exact read img native path scan trace scalar realized
            obtain ⟨cap,tariff⟩ := fetched
            have post := Surface.agrees (i:=Pure.input f) (ctx:=Surface.message j f) holds rep
            rw [Surface.wanted,scalar] at post
            exact ⟨cap,false,_,_,post,tariff⟩
          next bad => exact ok.malformed img native zero (known (by simp)) hit bad
        · intro j f img native hit allow busy
          have path := route (h:=r.endpoint.header) ok img mem gate (hit.trans tag.symm) allow
          split at trace
          · exact .inl (refused ok img native (Bool.and_eq_true_iff.mp trace).1 path busy)
          next stable =>
            exact .inr ⟨r,List.mem_filter.mpr ⟨holds,decide_eq_true stable⟩,rfl,
              read img native path scan trace scalar realized⟩
      · exact ih (bytes := rest) tail (fun _ h => member (List.mem_cons_of_mem _ h))
          (fun _ h => known (List.mem_cons_of_mem _ h)) _ later

theorem Route.run (path : Route j f pc) (native : Calls.precompile f.codeAt = false)
    (P : Option Outcome → Prop) (low : P (some ⟨j,.exception,0,[]⟩))
    (rest : ∀ gas, P (eval j (proc f ⟨pc,[],[]⟩ j gas))) :
    ∀ gas, P (Execution.run j {f with gas}) := by
  obtain ⟨cost,path⟩ := path
  intro gas
  simp only [Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change P (eval j (proc f {} j gas))
  by_cases short : gas < cost
  · rw [(path _).low short]
    exact low
  rw [(path _).paid (Nat.le_of_not_gt short)]
  exact rest _


def checked (c : EVM.Bytes) (p : Bucket.Plan) (tag size : Nat) (validate : Nat → Bool) :=
  p.methods.any fun m =>
    let pc := Bucket.body m.pc size
    decide (m.tag = tag) && FixedEntry.gate false c p m size &&
      test c pc (GatedBucket.rejectPC p false) && validate (pc+5)

def checkRead (c : EVM.Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (t : Hint) :=
  checked c p tag size fun pc =>
    if t.1 then t.2.check c labels pc else guards c pc && t.2.check c labels (pc+4)

def checkSend (c : EVM.Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (t : Sequence.Trace) :=
  checked c p tag size fun pc => guards c pc && t.check c labels (pc+4)

def Closed (c : EVM.Bytes) (h : Header) :=
  ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false → Region.sig (Pure.input f) = FixedEntry.tag h →
    Region.allowed h.size (Pure.input f) → Gate.locked j f.owner → Denied j f

def LinkedFor (c : EVM.Bytes) (pre : σ → Storage.State → Prop)
    (d : Endpoint σ) (spec : State → World.Frame → σ → Prop) :=
  Closed c d.header ∧ ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    Calls.precompile f.codeAt = false → Gate.Screened (j.ledger.code f.owner) →
    j.ledger.state.transient f.owner 0 = 0 →
    Region.sig (Pure.input f) = FixedEntry.tag d.header → pre a (project j f.owner) →
    Region.allowed d.header.size (Pure.input f) → spec j f a

def Linked (c : EVM.Bytes) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) :=
  LinkedFor c pre d fun j f a =>
    Receipt j f (!d.header.view) (Agrees encode d.header (project j f.owner)) (program d a j f)

def SendLinked (c : EVM.Bytes) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) :=
  LinkedFor c pre d fun j f a =>
    Sequence.Receipt j f (Sequence.Agrees encode d.header (project j f.owner)) (program d a j f)

theorem certifyRead {traces : List Hint}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows false)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyWith checkRead c p labels (pick ds indices) (pick tags indices) traces = true)
    (proofs : obligations (Semantics pre encode) (pick ds indices) traces) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Linked c pre encode d := by
  apply certifyHeaders (bySize checkRead) ok scan wire count bytes proofs
  intro d tag t table mem jump id valid imp
  simp only [bySize,checkRead,checked,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨m,member,⟨⟨eq,gate⟩,guard⟩,body⟩ := valid
  constructor
  · intro j f img native hit allow busy
    exact refused table img native guard
      (route (h:=d.header) table img member gate (hit.trans (id.trans eq.symm)) allow) busy
  intro j f a img native screen free hit rep allow
  have path := (route (h:=d.header) table img member gate (hit.trans (id.trans eq.symm)) allow).opened
    (by rw [img]; exact test_ok guard) free
  have proof := imp.2 j f a _ rep
  unfold Receipt
  rw [←imp.1] at body
  cases view : d.header.view <;> simp only [view,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at body proof ⊢
  · have acq := acquireOf body.1
    rw [←img] at acq
    refine path.run native (Handles j f true _ [] _) .exhausted ?_
    exact acquire acq fun rw => forgetPrice
      (Trace.pricedSound img scan ⟨free,fun _ => rw,fun _ => screen⟩ body.2 proof)
  · refine path.run native (Handles j f false _ [] _) .exhausted ?_
    exact withoutLock (forgetPrice (Trace.pricedSound img scan ⟨free,by simp,by simp⟩ body proof))

theorem certifySend {traces : List Sequence.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows false)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyWith checkSend c p labels (pick ds indices) (pick tags indices) traces = true)
    (proofs : obligations (Sequence.Semantics pre encode) (pick ds indices) traces) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, SendLinked c pre encode d := by
  apply certifyHeaders (bySize checkSend) ok scan wire count bytes proofs
  intro d tag t table mem jump id valid imp
  simp only [bySize,checkSend,checked,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨m,member,⟨⟨eq,gate⟩,guard⟩,body⟩ := valid
  constructor
  · intro j f img native hit allow busy
    exact refused table img native guard
      (route (h:=d.header) table img member gate (hit.trans (id.trans eq.symm)) allow) busy
  intro j f a img native screen free hit rep allow
  have path := (route (h:=d.header) table img member gate (hit.trans (id.trans eq.symm)) allow).opened
    (by rw [img]; exact test_ok guard) free
  have proof := imp.2 j f a _ rfl rep
  have acq := acquireOf body.1
  rw [←img] at acq
  refine path.run native (Sequence.Handles j f _ j [] _) .exhausted ?_
  exact Sequence.acquire acq fun rw => Sequence.forgetPrice
    (Sequence.Trace.pricedSound img scan ⟨free,fun _ => rw,fun _ => screen⟩ body.2 proof)

theorem complete {a b d : List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows false)
    (partition : (a ++ b ++ d).Perm (List.range ds.length))
    (reads : ∀ r ∈ pick ds a, Entry c allowed r.header)
    (remote : ∀ r ∈ pick ds b, Closed c r.header)
    (sends : ∀ r ∈ pick ds d, Closed c r.header) :
    Policy c allowed := by
  apply policy ok
  intro h mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  have inc := partition.mem_iff.mpr (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).choose)
  simp only [List.mem_append] at inc
  rcases inc with (ha|hb)|hd
  · exact reads r (List.mem_filterMap.mpr ⟨i,ha,hi⟩)
  · exact fun j f img native hit allow busy => .inl
      (remote r (List.mem_filterMap.mpr ⟨i,hb,hi⟩) j f img native hit allow busy)
  · exact fun j f img native hit allow busy => .inl
      (sends r (List.mem_filterMap.mpr ⟨i,hd,hi⟩) j f img native hit allow busy)

/-- Every observation of the locked owner is backed by an actual locked
    invocation of the exact image, including observations under a rollback. -/
def Visit (c : EVM.Bytes) (owner : Address) (o : Observation) : Prop :=
  o.frame.owner = owner → o.frame.codeAt = owner ∧ ∃ k b,
    k.ledger.code owner = c ∧ Gate.locked k owner ∧ Execution.run k o.frame = some b ∧
    b.exit = o.exit ∧ b.gasLeft = o.gasLeft ∧ b.pending.ledger = k.ledger ∧
    b.observed = [] ∧ (b.exit.success = true → o.frame.value = 0)

private theorem visitsOf {owner : Address} {a : Outcome}
    (img : j.ledger.code owner = c) (gate : Gate.Screened c) (busy : Gate.locked j owner)
    (direct : f.codeAt = f.owner) (ran : Execution.run j f = some a) (kind : World.Kind) :
    ∀ o ∈ (⟨kind,f,a.exit,a.gasLeft⟩ :: a.observed), Visit c owner o := by
  subst c
  intro o mem h
  obtain ⟨code,k,b,frozen,rest⟩ := gate.observations busy (fun e => direct.trans e) ran kind o mem h
  exact ⟨code,k,b,frozen.code,rest⟩

variable {obs : List Observation} {Q : Postcondition σ} {a : Outcome}
  {prog : DSL.Fixed.Flow (Result σ)} {init : State}

theorem readsSafe (gate : Gate.Screened c) (img : j.ledger.code f.owner = c)
    (ok : Handles j f true Q obs prog (some a))
    (initial : ∀ o ∈ obs, Visit c f.owner o) :
    ∀ o ∈ a.observed, Visit c f.owner o := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied | returned => cases h; exact initial
  | deep _ _ _ ih => exact ih initial h
  | unsupported => contradiction
  | @answered _ _ _ p target _ _ site fits ran _ _ ih =>
    apply ih _ h
    have child := site.child fits
    intro o mem
    exact (List.mem_append.mp mem).elim (initial o)
      (visitsOf (j:=StaticRead.entry p target) (by rw [child.imagesEq,img]) gate site.state
        child.direct ran .staticCall o)

theorem sendsSafe (gate : Gate.Screened c) (img : j.ledger.code f.owner = c)
    (ok : Sequence.Handles init f Q j obs prog (some a))
    (initial : ∀ o ∈ obs, Visit c f.owner o) :
    ∀ o ∈ a.observed, Visit c f.owner o := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied | explained | returned => cases h; exact initial
  | deep _ _ _ ih => exact ih img initial h
  | unsupported => contradiction
  | @answered j _ _ _ p target kind b _ site fits ran _ _ ih =>
    apply ih (by rw [site.images_after fits ran,img]) _ h
    intro o mem
    rcases List.mem_append.mp mem with old | fresh
    · exact initial o old
    have child := site.child fits
    obtain ⟨_,_,_,_,point,_⟩ := site.before
    have busy := site.locked
    rw [point.owner] at busy
    have cover := visitsOf (owner := f.owner) (by rw [child.imagesEq,img]) gate
      (show Gate.locked (kind.entry p target) f.owner by cases kind <;> exact busy) child.direct ran
    cases kind
    · exact cover .staticCall o fresh
    · exact cover (.call 0) o fresh

def CheckedCalls (c : EVM.Bytes) (pre : σ → Storage.State → Prop) (d : Endpoint σ) :=
  ∀ (j : State) (f : World.Frame) u, j.ledger.code f.owner = c → f.codeAt = f.owner →
    Calls.precompile f.codeAt = false → j.ledger.state.transient f.owner 0 = 0 →
    Region.sig (Pure.input f) = FixedEntry.tag d.header → pre u (project j f.owner) →
    Region.allowed d.header.size (Pure.input f) →
    (program d u j f).Requests (Supported j.ledger.code f.owner) →
    ∃ a, Execution.run j f = some a ∧
      (d.header.view = false → ∀ o ∈ a.observed, Visit c f.owner o)

theorem Linked.checked {d : Endpoint σ} (link : Linked c pre encode d)
    (gate : Gate.Screened c) : CheckedCalls c pre d := by
  intro j f u img same native free hit rep allow supported
  have receipt := link.2 j f u (by rw [same,img]) native (by rw [img]; exact gate) free hit rep allow
  obtain ⟨a,ran⟩ := receipt.total supported f.gas
  refine ⟨a,ran,fun write => ?_⟩
  have tree := receipt f.gas
  rw [ran,write] at tree
  exact readsSafe gate img tree (by simp)

theorem SendLinked.checked {d : Endpoint σ} (link : SendLinked c pre encode d)
    (gate : Gate.Screened c) : CheckedCalls c pre d := by
  intro j f u img same native free hit rep allow supported
  have receipt := link.2 j f u (by rw [same,img]) native (by rw [img]; exact gate) free hit rep allow
  obtain ⟨a,ran⟩ := receipt.total supported f.gas
  refine ⟨a,ran,fun _ => ?_⟩
  have tree := receipt f.gas
  rw [ran] at tree
  exact sendsSafe gate img tree (by simp)

end FormalEVM.IR.Auto.FrameProof.Remote.Window
