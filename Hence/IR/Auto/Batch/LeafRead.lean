import Hence.IR.Auto.Batch.Realized
import Hence.IR.Auto.Batch.ReadEstimates

/-! A single tariff for an external leaf's certified getters. The cap from
the leaf proof bounds both the child's threshold and consumption. The
client still needs the real call site, parent reserve, and DSL prediction. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Only named methods covered by this particular leaf proof are eligible.
    The recognizer further restricts them to unambiguous view selectors. -/
structure ReadPeer (Scope : Type) where
  profile : Leaf.Profile Scope
  headers : List Header
  effects : profile.Effects headers
  output : profile.output = write 32

variable {Scope : Type} {σ : Type} {j : State} {f : World.Frame}
  {s : DSL.State} {req : Request} {target : World.Address} {n : Nat}

def ReadPeer.rate (peer : ReadPeer Scope) (_ : Header) := peer.profile.cap

def ReadPeer.table (peer : ReadPeer Scope) (c : Bytes) (p : Bucket.Plan)
    (ds : List (Endpoint σ)) (indices : List Nat) (ts : List Remote.Hint) (image : Bytes)
    (hs : List Header := peer.headers) :=
  readEstimatesWith (priceSchedule peer.rate) peer.profile.code
    (fun hs => hs.all (fun h => decide (h ∈ peer.headers))) c p ds indices ts image hs

theorem paidReceipt {repr : Leaf.Relation} {logs : Leaf.Events} {output : Nat → Bytes}
    {cap : Nat} {ans : Leaf.Result} {o : Outcome}
    (bill : Leaf.Receipt repr logs output cap j f s ans) (ran : World.Execution.run j f = some o)
    (response : ans.1.result = .success n) (enough : cap ≤ f.gas) :
    n < 2^256 ∧ o.exit = .returned (output n) ∧ f.gas - o.gasLeft ≤ cap := by
  cases bill with
  | success fits _ _ paid =>
    cases response
    obtain ⟨cost,need,price,bound,exec⟩ := paid
    rw [ite_eq_right (by omega)] at exec
    cases Option.some.inj (ran.symm.trans exec)
    exact ⟨fits,rfl,by dsimp; omega⟩
  | _ => contradiction

/-- The child's input excludes every successful result. This is purely
    a property of the peer specification at the current logical state. -/
def ReadPeer.Rejects (peer : ReadPeer Scope) (owner : World.Address)
    (s : DSL.State) (req : Request) : Prop :=
  ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
    {sender := owner.val, args := req.args, read := s, static := req.method.view} [] ans.1 ans.2 →
    ∀ n, ans.1.result ≠ .success n

theorem ReadPeer.declined (peer : ReadPeer Scope) {scope : Scope} {s : DSL.State}
    (called : req.method ∈ peer.headers) (depth : j.depth + 1 ≤ 1024)
    (native : World.Calls.precompile target = false) (other : target ≠ f.owner)
    (loaded : j.ledger.code target = peer.profile.code)
    (rep : ∀ st : Storage.State, st.current = (project j target).current → peer.profile.repr scope s st)
    (address : req.target = target.val) (disabled : peer.Rejects f.owner s req) :
    Declined j f req target := by
  refine ⟨address,depth,other,?_⟩
  intro u child frame before ro valid
  have addr : child.codeAt = target := Fin.ext (frame.target.symm.trans address)
  obtain ⟨a,ans,ran,admit,summary⟩ := peer.effects called frame
    (by rw [addr];exact native) (by rw [addr];exact loaded) valid scope s
    (rep _ (by rw [←frame.direct,addr];exact before))
  rw [ro] at admit
  refine ⟨a,ran,Bool.eq_false_iff.mpr fun ok => ?_⟩
  obtain ⟨n,value,_⟩ := summary.success ok
  exact disabled ans admit n value

/-- Instantiate a tariff from the leaf's checked effects. The prediction
    below is purely about the peer's specification in a static context.
    A separate contract cannot be modified by this local read-only chain. -/
theorem ReadPeer.rule (peer : ReadPeer Scope) {scope : Scope} {held : Bool}
    (called : req.method ∈ peer.headers) (depth : j.depth + 1 ≤ 1024)
    (native : World.Calls.precompile target = false) (other : target ≠ f.owner)
    (loaded : j.ledger.code target = peer.profile.code)
    (rep : ∀ st : Storage.State, st.current = (project j target).current → peer.profile.repr scope s st)
    (read : ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
      {sender := f.owner.val, args := req.args, read := s, static := true} [] ans.1 ans.2 →
      ans.1.result = .success n) :
    ReadRule j f held peer.rate req target n := by
  intro p pc stack ws t ret xs gas reserve pt point paid
  let q := Remote.fund p gas
  have ok : p.journal.depth + 1 ≤ 1024 := by rw [point.depth]; exact depth
  have frame : Remote.Child p.journal.ledger.code f.owner req
      (StaticRead.entry q target) (StaticRead.child q target (Remote.calldata req)) := by
    exact ⟨rfl,Nat.zero_lt_succ _,ok,by
      change (target == target || p.journal.warm target) = true
      simp,point.address,rfl,pt.owner,rfl,rfl,fun _ => rfl⟩
  have code : p.journal.ledger.code target = peer.profile.code := by
    rw [pt.ledger]; cases held <;> exact loaded
  have before : peer.profile.repr scope s (project (StaticRead.entry q target) target) := by
    apply rep
    change p.journal.ledger.state.current target = _
    rw [pt.ledger]
    cases held <;> simp [patch,Remote.base,writeTransient,other,project]
  obtain ⟨a,ans,ran,admit,summary⟩ :=
    peer.effects called frame native code point.abi.2.1 scope s before
  have funded := Remote.Reserve.sufficient (Remote.Reserve.cold q target)
    (threshold := peer.profile.cap) (spend := peer.profile.cap)
    (guardFee := ret.cost) (tail := reserve) paid
  obtain ⟨fits,exit,spent⟩ := paidReceipt summary.exactBill ran (read ans admit) funded.1
  rw [peer.output] at exit
  have saved := Remote.Reserve.enough (ret.rest xs) ran funded.2 spent
  have cont : Remote.Continued q target req ret xs a := by
    refine ⟨by omega,ok,ran,?_,?_,by omega⟩
    · rw [exit]; rfl
    · rw [exit]; exact write_length ..
  refine ⟨a,cont,fits,exit,?_⟩
  change reserve ≤ (StaticRead.finish q target (Remote.calldata req) (ret.rest xs) a).env.gas - ret.cost
  omega

def pricedRows (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (ds : List (Endpoint σ)) (ts : List Remote.Hint) :=
  obligations (fun d t => PricedFrame c p pre encode d t.2) ds ts

theorem pricedSchedule {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ts : List Remote.Hint} {ds : List (Endpoint σ)}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith Remote.validate c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Remote.Semantics pre encode) (pick ds indices) ts) :
    pricedRows c p pre encode (pick ds indices) ts := by
  unfold pricedRows
  apply certifyRows (bySize Remote.validate) ok scan wire bytes proofs
  intro d tag t h m s id checked imp
  exact pricedFrameRuns h m s id (by rw [imp.1]; exact checked) imp.2

/-- Recover the original method proof and the price of exactly its trace
    for each entry accepted by the estimator. -/
theorem ReadPeer.table_funded (peer : ReadPeer Scope) {pre : σ → Storage.State → Prop}
    {encode : σ → List Nat} {c image : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {indices : List Nat} {ts : List Remote.Hint} {hs : List Header} {bs : List ReadEstimate}
    (proofs : pricedRows c p pre encode (pick ds indices) ts)
    (computed : peer.table c p ds indices ts image hs = some bs) :
    obligations (fun d b => ∃ t : Remote.Hint, PricedFrame c p pre encode d t.2 ∧
      priceReadWith (priceSchedule peer.rate) p hs d.header t = some b) (pick ds indices) bs :=
  readEstimatesWith_funded (rows := fun d t => PricedFrame c p pre encode d t.2) proofs computed

/-- Pair each estimated frame with the proof for the same client method,
    the same peer image and its certified tariff. An unpriced path or
    mismatched header yields no certificate. -/
def ReadPeer.checked (peer : ReadPeer Scope) {pre : σ → Storage.State → Prop}
    {encode : σ → List Nat} {c : Bytes} {p : Bucket.Plan} (ds : List (Endpoint σ))
    (indices : List Nat) {ts : List Remote.Hint}
    (proofs : pricedRows c p pre encode (pick ds indices) ts) :
    Option {bs : List ReadEstimate // obligations (fun d b => ∃ t : Remote.Hint,
      PricedFrame c p pre encode d t.2 ∧
      priceReadWith (priceSchedule peer.rate) p peer.headers d.header t = some b)
      (pick ds indices) bs} :=
  match eq : peer.table c p ds indices ts peer.profile.code with
  | none => none
  | some bs => some ⟨bs,peer.table_funded proofs eq⟩

/-- A prediction over the leaf DSL and the original client frame. No
    assumption on EVM outcomes, intermediate processes, or gas is needed. -/
inductive ReadPeer.Predict (peer : ReadPeer Scope) (j : State) (f : World.Frame) :
    Disposition σ → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {r : DSL.Fixed.Result σ} : peer.Predict j f (.done r) (.done r) []
  | fail {rest : List Header} : peer.Predict j f (.denied []) .fail rest
  | query {out : Disposition σ} {req : Request} {target : World.Address} {n : Nat} {scope : Scope} {s : DSL.State}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (called : req.method ∈ peer.headers)
      (native : World.Calls.precompile target = false) (other : target ≠ f.owner)
      (loaded : j.ledger.code target = peer.profile.code)
      (rep : ∀ st : Storage.State, st.current = (project j target).current → peer.profile.repr scope s st)
      (read : ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
        {sender := f.owner.val, args := req.args, read := s, static := true} [] ans.1 ans.2 →
        ans.1.result = .success n)
      (tail : peer.Predict j f out (k (.returned [n])) rest) :
      peer.Predict j f out (.call req k) (req.method::rest)
  | blocked {req : Request} {target : World.Address} {scope : Scope} {s : DSL.State}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (called : req.method ∈ peer.headers)
      (native : World.Calls.precompile target = false) (other : target ≠ f.owner)
      (loaded : j.ledger.code target = peer.profile.code)
      (rep : ∀ st : Storage.State, st.current = (project j target).current → peer.profile.repr scope s st)
      (enough : 2048 ≤ peer.profile.cap) (disabled : peer.Rejects f.owner s req) :
      peer.Predict j f (.denied []) (.call req k) (req.method::rest)

theorem ReadPeer.Predict.funded {peer : ReadPeer Scope} {r : Disposition σ}
    {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {methods : List Header} {held : Bool}
    (prediction : peer.Predict j f r prog methods) (depth : j.depth + 1 ≤ 1024) :
    FundedReads j f held peer.rate r prog methods := by
  induction prediction with
  | done => exact .done
  | fail => exact .fail
  | query addr called native other loaded rep read _ ih =>
    exact .query addr (.word (peer.rule called depth native other loaded rep read)) (fun _ => ih)
  | blocked addr called native other loaded rep enough disabled =>
    exact .query addr (.refused (peer.declined called depth native other loaded rep addr disabled) enough)
      (fun h => False.elim h)

theorem ReadPeer.runs (peer : ReadPeer Scope) {pre : σ → Storage.State → Prop}
    {encode : σ → List Nat} {c : Bytes} {p : Bucket.Plan} {d : Endpoint σ}
    {hint : Remote.Hint} {hs : List Header} {b : ReadEstimate}
    (funded : PricedFrame c p pre encode d hint.2)
    (computed : priceReadWith (priceSchedule peer.rate) p hs d.header hint = some b)
    {a : σ} {r : Disposition σ}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (ready : Remote.Ready j f (!d.header.view)) (rep : pre a (project j f.owner))
    (depth : j.depth + 1 ≤ 1024)
    (prediction : peer.Predict j f r (Remote.program d a j f) b.methods) :
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (b.frame + r.padding)
      (Disposition.matchesOutcome f.owner j (Remote.Agrees encode d.header (project j f.owner)) r) r.success := by
  simp only [priceReadWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at computed
  obtain ⟨_,_,_,_,_,_,_,actual,rfl⟩ := computed
  exact funded img native hit allow ready rep (prediction.funded depth) actual

end Hence.IR.Auto.Batch.Timed.Calls
