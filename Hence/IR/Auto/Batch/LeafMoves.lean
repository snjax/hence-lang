import Hence.IR.Auto.Batch.LeafRead
import Hence.IR.Auto.Batch.MovePlan

/-! A role with certified leaf methods can be mixed with ordinary tokens.
    Its physical post-state is recovered at every successful acknowledgement.
    The client needs no prediction of child gas, transaction warmth or returndata. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open Remote (calldata fund)
open Remote.Sequence (Accepted moveBack Kind)
set_option maxHeartbeats 1200000

variable {Scope : Type} {σ : Type} {peer : ReadPeer Scope} {scope : Scope}
  {f : World.Frame} {j : State} {target : World.Address} {req : Request}
  {s post : DSL.State} {n : Nat}

/-- The generic role's logical interpretation is independent of warmth
    and of changes outside its own persistent storage. -/
def ReadPeer.Stable (peer : ReadPeer Scope) (scope : Scope) : Prop :=
  ∀ s (u v : Storage.State), peer.profile.repr scope s u → v.current = u.current →
    peer.profile.repr scope s v

def ReadPeer.Change (peer : ReadPeer Scope) (owner : World.Address)
    (s : DSL.State) (req : Request) (post : DSL.State) : Prop :=
  ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
    {sender := owner.val, args := req.args, read := s, static := false} [] ans.1 ans.2 →
    ans.1.result = .success 1 ∧ ans.2 = post

theorem ReadPeer.moveRule (peer : ReadPeer Scope) (stable : peer.Stable scope)
    (called : req.method ∈ peer.headers) (depth : j.depth + 1 ≤ 1024)
    (native : World.Calls.precompile target = false) (other : target ≠ f.owner)
    (loaded : j.ledger.code target = peer.profile.code)
    (rep : peer.profile.repr scope s (project j target))
    (address : req.target = target.val) (mutable : req.method.view = false)
    (change : peer.Change f.owner s req post) :
    WriteRule j f peer.profile.cap req (fun k =>
      Preserved j f.owner target k ∧ peer.profile.repr scope post (project k target)) := by
  intro R success entry pc d ret reserve xs scratch t p mode ready pt abi ok room next
  have site : Remote.Token.Site p req mode pc d ret xs scratch :=
    ⟨by rw [pt.code];exact ok,abi,pt.cpu,room⟩
  rw [Remote.Sequence.moveBill.eq entry site,show (⟨req.target,site.bound⟩ : World.Address) = target
    from Fin.ext address]
  intro g budget
  let q := fund p g
  have dep : p.journal.depth + 1 ≤ 1024 := by rw [pt.depth]; exact depth
  have frame : Remote.Child p.journal.ledger.code f.owner req
      (AbiCall.entry q target) (AbiCall.child q target (calldata req)) :=
    ⟨rfl,Nat.zero_lt_succ _,dep,by
      change (target == target || p.journal.warm target) = true
      simp,address,rfl,pt.owner,rfl,rfl,by rw [mutable]; nofun⟩
  have code : p.journal.ledger.code target = peer.profile.code := by rw [pt.ledger];exact loaded
  have before : peer.profile.repr scope s (project (AbiCall.entry q target) target) := by
    apply stable _ _ _ rep
    change p.journal.ledger.state.current target = _
    rw [pt.ledger]
    simp [patch,Remote.base,writeTransient,other,project]
  have rw : (AbiCall.child q target (calldata req)).readOnly = false := by
    change p.env.readOnly = false
    rw [pt.env]
    exact ready.writable rfl
  simp only [Remote.Token.valid,Bool.and_eq_true] at abi
  obtain ⟨a,ans,ran,admit,summary⟩ :=
    peer.effects called frame native code abi.1.1.2 scope s before
  rw [rw] at admit
  obtain ⟨yes,state⟩ := change ans admit
  have funded := Remote.Reserve.sufficient (Remote.Reserve.cold q target)
    (threshold := peer.profile.cap) (spend := peer.profile.cap)
    (guardFee := mode.price (.returned (write 32 1))) (tail := reserve) budget
  obtain ⟨_,exit,spent⟩ := paidReceipt summary.exactBill ran yes funded.1
  rw [peer.output] at exit
  have remaining : mode.price a.exit + reserve ≤
      (AbiCall.finish q target (calldata req) (mode.rest req.target ret xs) a).env.gas := by
    rw [exit,AbiCall.exactGas ran]
    change AbiCall.grant q target - a.gasLeft ≤ _ at spent
    simp only [AbiCall.grant,AbiCall.fee] at spent ⊢
    omega
  have accepted : Accepted q target req ret xs mode a :=
    ⟨by unfold AbiCall.fee; omega,dep,ran,by rw [exit]; cases mode <;> rfl,by omega⟩
  have site' : Remote.Token.Site q req mode pc d ret xs scratch :=
    ⟨site.code,site.typed,site.cpu,site.room⟩
  obtain ⟨locked,gate⟩ := (pt.fund g).protected ready rfl
  have answer := site'.answer gate locked address ⟨accepted.paid,dep⟩ ran accepted.allowed accepted.budget
  obtain ⟨ready',img,ctx,slots,pt'⟩ := Remote.Sequence.rebase (pt.fund g) ready answer
  have repr := summary.post
  rw [exit,state] at repr
  have after := preserved (pt.fund g) mode summary.isolated
  rw [accepted.bill]
  apply next _ ready' ⟨after,stable _ _ _ repr rfl⟩ img ctx _ _ slots
    (by simp [Kind.after,writeTransient,project,answer.pending]) _ pt'
  change reserve ≤
    (AbiCall.finish q target (calldata req) (mode.rest req.target ret xs) a).env.gas -
      mode.price a.exit
  omega

theorem ReadRule.raise {lo hi : Header → Nat} (rule : ReadRule j f true lo req target n)
    (le : lo req.method ≤ hi req.method) : ReadRule j f true hi req target n := by
  intro p pc stack ws t ret xs gas reserve pt point paid
  apply rule pt point
  simp only [Remote.Reserve.call,Remote.Reserve.inverse] at paid ⊢
  omega

theorem WriteRule.raise {lo hi : Nat} {next : State → Prop} (rule : WriteRule j f lo req next)
    (le : lo ≤ hi) : WriteRule j f hi req next := by
  intro R success entry pc d ret reserve xs scratch t p mode ready pt abi ok room tail
  refine Remote.Reserve.Runs.weaken
    (rule (mode:=mode) (ret:=ret) (xs:=xs) (scratch:=scratch) (d:=d) ready pt abi ok room tail) ?_
  simp only [writeBill,Remote.Reserve.call,Remote.Reserve.inverse]
  omega

/-- A single static envelope covers both roles, including paths which
    bypass a move or read the same role again after updating it. -/
def ReadPeer.reader (peer : ReadPeer Scope) := max MoveTree.readCap peer.profile.cap
def ReadPeer.writer (peer : ReadPeer Scope) := max Token.MaxGas.reserve peer.profile.cap

structure Mixed (peer : ReadPeer Scope) where
  scope : Scope
  asset : World.Address
  peers : Peers
  keys : Keys
  stable : peer.Stable scope

structure Mixed.Ready (mix : Mixed peer) (owner : World.Address) (j : State)
    (book : Books) (s : DSL.State) : Prop where
  coins : Calls.Ready mix.peers mix.keys owner j book
  apart : ¬ mix.peers mix.asset
  other : mix.asset ≠ owner
  native : World.Calls.precompile mix.asset = false
  loaded : j.ledger.code mix.asset = peer.profile.code
  rep : peer.profile.repr mix.scope s (project j mix.asset)

/-- A logical path prediction advances only the touched role. It
    mentions no EVM outcome or physical state after a call. -/
inductive Mixed.Predict (mix : Mixed peer) (owner : World.Address) :
    Disposition σ → Books → DSL.State → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List Header → Prop where
  | done {r : DSL.Fixed.Result σ} {book : Books} {s : DSL.State} : Predict mix owner (.done r) book s (.done r) []
  | fail {book : Books} {s : DSL.State} : Predict mix owner (.denied []) book s .fail []
  | reason {msg : Reason} {book : Books} {s : DSL.State} : Predict mix owner (.denied msg.encode) book s (.reason msg) []
  | query {out : Disposition σ} {book : Books} {s : DSL.State} {req : Request} {target : World.Address} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = target.val) (listed : mix.peers target)
      (isView : req.method.view = true) (supported : TokenPeer.supports [req.method] = true)
      (seen : ∀ cell ∈ readCells req, mix.keys target cell)
      (read : readValue req (book target) = some n)
      (tail : Predict mix owner out book s (k (.returned [n])) rest) :
      Predict mix owner out book s (.call req k) (req.method::rest)
  | send {out : Disposition σ} {book : Books} {s : DSL.State} {req : Request} {target : World.Address} {m : Token.Method}
      {post : DSL.State} {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (step : Planned mix.peers mix.keys owner book req target m post)
      (tail : Predict mix owner out (put book target post) s (k (.returned [1])) rest) :
      Predict mix owner out book s (.call req k) (req.method::rest)
  | leafQuery {out : Disposition σ} {book : Books} {s : DSL.State} {req : Request} {n : Nat}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = mix.asset.val) (isView : req.method.view = true)
      (called : req.method ∈ peer.headers)
      (read : ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
        {sender := owner.val, args := req.args, read := s, static := true} [] ans.1 ans.2 →
        ans.1.result = .success n)
      (tail : Predict mix owner out book s (k (.returned [n])) rest) :
      Predict mix owner out book s (.call req k) (req.method::rest)
  | leafMove {out : Disposition σ} {book : Books} {s post : DSL.State} {req : Request}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = mix.asset.val) (mutable : req.method.view = false)
      (called : req.method ∈ peer.headers) (change : peer.Change owner s req post)
      (tail : Predict mix owner out book post (k (.returned [1])) rest) :
      Predict mix owner out book s (.call req k) (req.method::rest)
  | blocked {book : Books} {s : DSL.State} {req : Request} {target : World.Address} {m : Token.Method}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (step : Addressed mix.peers mix.keys owner req target m)
      (disabled : ¬ Eligible m owner req.args (book target)) :
      Predict mix owner (.denied []) book s (.call req k) (req.method::rest)
  | leafBlocked {book : Books} {s : DSL.State} {req : Request}
      {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List Header}
      (addr : req.target = mix.asset.val) (called : req.method ∈ peer.headers)
      (disabled : peer.Rejects owner s req) :
      Predict mix owner (.denied []) book s (.call req k) (req.method::rest)

theorem Mixed.Predict.funded {mix : Mixed peer} {book : Books}
    {r : Disposition σ} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    {methods : List Header}
    (prediction : mix.Predict f.owner r book s prog methods)
    (initial : mix.Ready f.owner j book s) (depth : j.depth + 1 ≤ 1024) (sender : f.owner.val ≠ 0) :
    FundedCalls f (fun _ => peer.reader) peer.writer r j prog methods := by
  induction prediction generalizing j with
  | done => exact .done
  | fail => exact .fail
  | reason => exact .reason
  | @query out book s req target n k headers addr listed isView supported seen read tail ih =>
    exact .query addr isView
      (.word (ReadRule.raise (hi:=fun _ => peer.reader) (tokenRule (TokenPeer.effects supported) initial.coins depth listed (by simp) seen read)
        (Nat.le_trans (MoveTree.queryCap _) (Nat.le_max_left ..)))) (fun _ => ih initial depth)
  | @send out book s req target m post k headers step tail ih =>
    refine .send step.toAddressed.mutable
      (.accepted (WriteRule.raise (step.rule initial.coins depth sender) (Nat.le_max_left ..))) ?_
    intro j' h
    have distinct : mix.asset ≠ target := fun eq => initial.apart (eq.symm ▸ step.listed)
    exact ih ⟨h.2,initial.apart,initial.other,initial.native,h.1.code ▸ initial.loaded,
      mix.stable _ _ _ initial.rep (h.1.other _ initial.other distinct)⟩
      (by rw [h.1.depth];exact depth)
  | leafQuery addr isView called read _ ih =>
    exact .query addr isView
      (.word (ReadRule.raise (hi:=fun _ => peer.reader) (peer.rule called depth initial.native initial.other initial.loaded
        (mix.stable _ _ · initial.rep) read) (Nat.le_max_right ..))) (fun _ => ih initial depth)
  | leafMove addr mutable called change _ ih =>
    refine .send mutable
      (.accepted (WriteRule.raise (peer.moveRule mix.stable called depth initial.native initial.other initial.loaded
        initial.rep addr mutable change) (Nat.le_max_right ..))) ?_
    intro j' h
    refine ih ⟨?_, initial.apart,initial.other,initial.native,h.1.code ▸ initial.loaded,h.2⟩
      (by rw [h.1.depth];exact depth)
    intro x listed
    obtain ⟨away,native,code,reach,rep⟩ := initial.coins x listed
    refine ⟨away,native,by rw [h.1.code];exact code,reach,?_⟩
    intro cell mem
    have distinct : x ≠ mix.asset := fun eq => initial.apart (eq ▸ listed)
    unfold Token.Cell.Matches
    rw [h.1.other _ away distinct]
    exact rep cell mem
  | blocked step disabled =>
    exact .send step.mutable (.refused (step.declined disabled initial.coins depth)
      (Nat.le_trans (by decide : 2944 ≤ Token.MaxGas.reserve) (Nat.le_max_left ..))) (fun _ h => False.elim h)
  | @leafBlocked book s req k headers addr called disabled =>
    have rule := peer.declined called depth initial.native initial.other initial.loaded
      (mix.stable _ _ · initial.rep) addr disabled
    cases isView : req.method.view with
    | true =>
      exact .query addr isView (.refused rule
        (Nat.le_trans (by decide : 2048 ≤ MoveTree.readCap) (Nat.le_max_left ..))) (fun h => False.elim h)
    | false =>
      exact .send isView (.refused rule
        (Nat.le_trans (by decide : 2944 ≤ Token.MaxGas.reserve) (Nat.le_max_left ..))) (fun _ h => False.elim h)

end Hence.IR.Auto.Batch.Timed.Calls
