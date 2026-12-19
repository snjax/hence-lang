import Hence.IR.Auto.Batch.Sends
import Hence.IR.Auto.Batch.TokenPeer

/-! Compose the actual, ordered external calls of a successful Fixed method
with the executable ERC-20 certificate. The initial token states are supplied
once. A second call to the same token must use the first call's post-state. -/
namespace Hence.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace Calls
open Remote.Sequence

abbrev Books := World.Address → DSL.State
abbrev Keys := World.Address → Token.Scope
abbrev Peers := World.Address → Prop

def Ready (peers : Peers) (keys : Keys) (owner : World.Address) (j : State) (book : Books) :=
  ∀ x, peers x → x ≠ owner ∧ World.Calls.precompile x = false ∧ j.ledger.code x = Token.code ∧
    DSL.Examples.Token.Reachable (book x) ∧ Token.Represents (keys x) (project j x) (book x)

/-- Only assumptions about the requested operations and storage-key separation.
In particular no outcome, post-state or behavior of the peers is assumed. -/
def Covered (hs : List Header) (peers : Peers) (keys : Keys) (owner : World.Address)
    (calls : List Request) :=
  ∀ req ∈ calls, req.method ∈ hs ∧ req.method.view = false ∧
    ∀ target : World.Address, req.target = target.val → peers target ∧
      ∀ m ∈ TokenPeer.entries, req.method = TokenPeer.interface m →
        ∀ i (e : Storage.Env), Token.arguments m i = req.args → e.caller = owner.val →
          Token.Covers (keys target) i e m

def put (book : Books) (target : World.Address) (post : DSL.State) : Books :=
  fun x => if x = target then post else book x

/-- The execution, ABI, unique logical effect and the concrete emitted logs
all describe the same child frame, result and chosen post-state. -/
structure Payment (keys : Token.Scope) (req : Request) (j : State) (f : World.Frame)
    (a : Outcome) (s t : DSL.State) (m : Token.Method) : Prop where
  abi : req.method = TokenPeer.interface m
  actual : World.Execution.run j f = some a
  decoded : Token.Decodes m (World.Pure.input f)
  args : Token.arguments m (World.Pure.input f) = req.args
  initial : DSL.Examples.Token.Reachable s
  before : Token.Represents keys (project j f.owner) s
  cover : Token.Covers keys (World.Pure.input f) (context j f) m
  summary : Token.External.Summary keys s j f a
  success : Token.External.Success keys s j f m a
  reachable : DSL.Examples.Token.Reachable t
  rep : Token.Represents keys (project a.pending f.owner) t
  applied : ∃ effects, (∀ out b, Token.Admits m (World.Pure.input f) (context j f) s out b ↔
      out = ⟨.success 1,effects⟩ ∧ b = t) ∧
    Token.Trace (context j f) (project j f.owner) effects a.pending.ledger.state.logs

inductive Transfers (peers : Peers) (keys : Keys) (f : World.Frame) (last : State) (final : Books) :
    State → List Observation → List Request → Books → Prop where
  | done {obs} : Transfers peers keys f last final last obs [] final
  | paid {j obs req p target mode a tail book next m}
      (site : Sent j f obs req p target (.move mode))
      (fits : j.depth+1 ≤ 1024) (registered : peers target)
      (child : Remote.Child j.ledger.code f.owner req ((Kind.move mode).entry p target)
        ((Kind.move mode).child p target req))
      (receipt : Payment (keys target) req ((Kind.move mode).entry p target)
        ((Kind.move mode).child p target req) a (book target) next m)
      (sub : Transfers peers keys f last final ((Kind.move mode).after j f a)
        (obs ++ (Kind.move mode).visits p target req a) tail (put book target next)) :
      Transfers peers keys f last final j obs (req :: tail) book

variable {peers : Peers} {keys : Keys} {book : Books} {f : World.Frame} {j last : State}
    {obs : List Observation} {req : Request} {p : Process} {target : World.Address}
    {mode : AbiCall.Ack} {a : Outcome} {next : DSL.State} {m : Token.Method}

theorem Ready.reframe {k : State} {t : Storage.State} {base : State}
    (start : Ready peers keys f.owner j book)
    (codeEq : base.ledger.code = j.ledger.code)
    (slots : base.ledger.state.current = j.ledger.state.current)
    (eq : k.ledger = (patch base f.owner t).ledger) : Ready peers keys f.owner k book := by
  intro x hx
  obtain ⟨distinct,native,code,reachable,rep⟩ := start x hx
  refine ⟨distinct,native,by rw [eq]; exact (congrFun codeEq x).trans code,reachable,?_⟩
  intro c hc
  change k.ledger.state.current x c.slot = _
  have unchanged : k.ledger.state.current x = j.ledger.state.current x := by
    rw [eq]
    exact (ite_eq_right distinct).trans (congrFun slots x)
  rw [unchanged]
  exact rep c hc

private theorem Ready.entry (start : Ready peers keys f.owner j book)
    (site : Sent j f obs req p target (.move mode)) :
    Ready peers keys f.owner ((Kind.move mode).entry p target) book := by
  obtain ⟨_,_,_,t,point,_⟩ := site.before
  exact start.reframe (base := Remote.base j f true) rfl rfl point.ledger

theorem Ready.after
    (before : Ready peers keys f.owner ((Kind.move mode).entry p target) book)
    (pay : Payment (keys target) req ((Kind.move mode).entry p target)
      ((Kind.move mode).child p target req) a (book target) next m) :
    Ready peers keys f.owner ((Kind.move mode).after j f a) (put book target next) := by
  intro x hx
  obtain ⟨distinct,native,code,reachable,rep⟩ := before x hx
  refine ⟨distinct,native,?_,?_⟩
  · change a.pending.ledger.code x = _
    rw [pay.summary.isolated]
    exact code
  · by_cases same : x = target
    · subst x
      rw [show put book target next target = next from ite_eq_left rfl]
      exact ⟨pay.reachable,pay.rep⟩
    · rw [show put book target next x = book x from ite_eq_right same]
      refine ⟨reachable,?_⟩
      intro c hc
      change a.pending.ledger.state.current x c.slot = _
      have unchanged : a.pending.ledger.state.current x =
          ((Kind.move mode).entry p target).ledger.state.current x := by
        rw [pay.summary.isolated]
        exact ite_eq_right same
      rw [unchanged]
      exact rep c hc

theorem Path.tokens {calls : List Request} {hs : List Header}
    (path : Path f last j obs (calls.map Sends.ack))
    (effects : TokenPeer.Effects hs Token.code)
    (start : Ready peers keys f.owner j book)
    (covered : Covered hs peers keys f.owner calls) :
    ∃ final, Transfers peers keys f last final j obs calls book ∧
      Ready peers keys f.owner last final := by
  generalize eq : calls.map Sends.ack = tr at path
  induction path generalizing calls book with
  | done =>
    cases calls <;> simp at eq
    exact ⟨_,.done,start⟩
  | refused =>
    cases calls <;> simp [Sends.ack] at eq
  | @answered j obs req p target kind a tail site fits child actual sub ih =>
    cases calls with
    | nil => contradiction
    | cons r more =>
      obtain ⟨head,rest⟩ := List.cons.inj eq
      have reqEq : r = req := congrArg Prod.fst head
      subst r
      have ack : kind.reply a.exit = .returned [1] := congrArg Prod.snd head.symm
      obtain ⟨member,view,registered⟩ := covered req List.mem_cons_self
      cases kind with
      | read => exact False.elim (Bool.false_ne_true (view.symm.trans site.site.1.1))
      | move mode =>
        obtain ⟨peer,allowed⟩ := registered target site.address
        have before := start.entry site
        obtain ⟨_,native,installed,reachable,_⟩ := start target peer
        obtain ⟨_,_,_,_,rep⟩ := before target peer
        obtain ⟨_,_,_,_,_,_,call⟩ := site.site
        have valid := call.typed
        simp only [Remote.Token.valid,Bool.and_eq_true] at valid
        obtain ⟨m,used,abi,exec⟩ := effects req.method member
        obtain ⟨decoded,args,result⟩ := exec child native installed rfl valid.1.1.2
        have cover := allowed m used abi _ (context ((Kind.move mode).entry p target)
          ((Kind.move mode).child p target req)) args (congrArg Fin.val child.sender)
        obtain ⟨out,ran,summary,effect⟩ := result (keys target) (book target) reachable rep cover
        have same := Option.some.inj (ran.symm.trans actual)
        subst out
        have succeeded : a.exit.success = true := by
          cases h : a.exit.success <;> simp [Kind.reply,Remote.Token.decode,h] at ack ⊢
        have success := effect view succeeded
        obtain ⟨ev,next,post,reach,after,logs⟩ := success.transition
        have pay : Payment (keys target) req ((Kind.move mode).entry p target)
            ((Kind.move mode).child p target req) a (book target) next m :=
          ⟨abi,actual,decoded,args,reachable,rep,cover,summary,success,reach,after,ev,post,logs⟩
        obtain ⟨final,trace,ready⟩ := ih (calls := more) (book := put book target next)
          (before.after pay) (fun q mem => covered q (List.mem_cons_of_mem _ mem)) rest
        exact ⟨final,.paid site fits peer child pay trace,ready⟩

section Deltas
attribute [local irreducible] Token.balanceSlot
open DSL.Examples.Token (bal sendNext sendPlan fromNext fromPlan spend limit)

variable {scope : Token.Scope} {s t : DSL.State} {src dst n : Nat}

/-- Equality in physical storage, including self-transfers and untouched cells.
Both affected slots are necessarily in the tracked scope. -/
def Delta (scope : Token.Scope) (j : State) (f : World.Frame) (a : Outcome)
    (src dst n : Nat) : Prop :=
  let old := (project j f.owner).current
  let new := (project a.pending f.owner).current
  scope (.balance src) ∧ scope (.balance dst) ∧ n ≤ old (Token.balanceSlot src) ∧
    ∀ who, scope (.balance who) →
      new (Token.balanceSlot who) + (if src = who then n else 0) =
      old (Token.balanceSlot who) + (if dst = who then n else 0)

private theorem Payment.delta (pay : Payment scope req j f a s t m)
    (layout : Token.Move.Layout scope src dst)
    (funds : n ≤ s (bal src)) {u : DSL.State}
    (same : ∀ who, u (bal who) = s (bal who))
    (post : t = DSL.move u (bal src) (bal dst) n) : Delta scope j f a src dst n := by
  have old : ∀ who, scope (.balance who) →
      (project j f.owner).current (Token.balanceSlot who) = s (bal who) :=
    fun who h => pay.before (.balance who) h
  refine ⟨layout.source,layout.dest,by rw [old _ layout.source]; exact funds,?_⟩
  intro who h
  have new : (project a.pending f.owner).current (Token.balanceSlot who) = t (bal who) :=
    pay.rep (.balance who) h
  rw [new,old who h,post]
  have eq : ∀ x y, (bal x = bal y) = (x = y) := by simp [bal]
  simp only [DSL.move,DSL.credit,DSL.replace,same,eq]
  by_cases hd : dst = who
  · subst dst
    by_cases hs : src = who
    · subst src; simp; omega
    · simp [hs]
  · by_cases hs : src = who
    · subst src; simp [hd]; omega
    · simp [hs,hd]

theorem Payment.transfer (pay : Payment scope req j f a s t m)
    (method : req.method = TokenPeer.interface .transfer)
    (args : req.args = [dst,n]) : Delta scope j f a f.sender.val dst n := by
  have tag : m = .transfer := by
    have h := pay.abi.symm.trans method
    cases m <;> first | rfl | contradiction
  subst m
  have wire := pay.decoded.2
  rw [DSL.Signature.accepts,Token.typed,pay.args,args] at wire
  simp [Token.inputTypes,DSL.Ty.fits] at wire
  obtain ⟨_,post,_⟩ := pay.applied
  have step := (post _ _).mpr ⟨rfl,rfl⟩
  unfold Token.Admits at step
  rw [pay.args,args] at step
  obtain ⟨ok,change⟩ := (DSL.Examples.Token.transfer_iff (isStatic := f.readOnly)
    pay.initial.valid.1 f.sender.isLt wire.1 wire.2).mp step
  have cover := pay.cover
  have ids := pay.args.trans args
  simp only [Token.arguments,List.cons.injEq] at ids
  rw [Token.Covers,ids.1] at cover
  unfold sendNext at change
  split at change
  · next paid => exact pay.delta cover paid.2.2.1 (fun _ => rfl) change
  · unfold sendPlan at ok
    repeat' first | split at ok | contradiction
    all_goals grind only

theorem Payment.transferFrom (pay : Payment scope req j f a s t m)
    (method : req.method = TokenPeer.interface .transferFrom)
    (args : req.args = [src,dst,n]) : Delta scope j f a src dst n := by
  have tag : m = .transferFrom := by
    have h := pay.abi.symm.trans method
    cases m <;> first | rfl | contradiction
  subst m
  have wire := pay.decoded.2
  rw [DSL.Signature.accepts,Token.typed,pay.args,args] at wire
  simp [Token.inputTypes,DSL.Ty.fits] at wire
  obtain ⟨_,post,_⟩ := pay.applied
  have step := (post _ _).mpr ⟨rfl,rfl⟩
  unfold Token.Admits at step
  rw [pay.args,args] at step
  obtain ⟨ok,change⟩ := (DSL.Examples.Token.transferFrom_iff (isStatic := f.readOnly)
    pay.initial.valid.1 f.sender.isLt wire.1 wire.2.1 wire.2.2).mp step
  have cover := pay.cover
  have ids := pay.args.trans args
  simp only [Token.arguments,List.cons.injEq] at ids
  rw [Token.Covers,ids.1,ids.2.1] at cover
  unfold fromNext at change
  split at change
  · next paid =>
    refine pay.delta cover.1 paid.2.2.2.2.1 ?_ change
    intro who
    unfold spend
    split <;> simp [DSL.replace,limit,bal]
  · unfold fromPlan sendPlan at ok
    repeat' first | split at ok | contradiction
    all_goals grind only

/-- Count both legs independently. Approval changes allowances only. -/
def movement (owner token : World.Address) (who : Nat) (req : Request) : Nat × Nat :=
  if req.target = token.val then
    match req.args with
    | [dst,n] =>
      if req.method = TokenPeer.interface .transfer then
        (if owner.val = who then n else 0, if dst = who then n else 0)
      else (0,0)
    | [src,dst,n] =>
      if req.method = TokenPeer.interface .transferFrom then
        (if src = who then n else 0, if dst = who then n else 0)
      else (0,0)
    | _ => (0,0)
  else (0,0)

def debits (owner token : World.Address) (who : Nat) (calls : List Request) : Nat :=
  (calls.map fun r => (movement owner token who r).1).sum

def credits (owner token : World.Address) (who : Nat) (calls : List Request) : Nat :=
  (calls.map fun r => (movement owner token who r).2).sum

def balance (j : State) (token : World.Address) (who : Nat) : Nat :=
  j.ledger.state.current token (Token.balanceSlot who)

/-- Gross amounts are summed in Nat, even when a physical word is touched
many times. The equality also applies to tracked tokens with no requests. -/
def Net (peers : Peers) (keys : Keys) (owner : World.Address)
    (j k : State) (calls : List Request) : Prop :=
  ∀ token, peers token → ∀ who, keys token (.balance who) →
    balance k token who + debits owner token who calls =
      balance j token who + credits owner token who calls

theorem Payment.net (pay : Payment scope req j f a s t m)
    (address : req.target = f.owner.val) (view : req.method.view = false)
    (who : Nat) (tracked : scope (.balance who)) :
    balance a.pending f.owner who + (movement f.sender f.owner who req).1 =
      balance j f.owner who + (movement f.sender f.owner who req).2 := by
  rw [pay.abi] at view
  have args := pay.args.symm
  cases m <;> try (change true = false at view; contradiction)
  case transfer =>
    have eq := (pay.transfer pay.abi args).2.2.2 who tracked
    simp only [Token.arguments] at args
    simp [movement,address,args,pay.abi]
    exact eq
  case transferFrom =>
    have eq := (pay.transferFrom pay.abi args).2.2.2 who tracked
    simp only [Token.arguments] at args
    simp [movement,address,args,pay.abi]
    exact eq
  case approve =>
    have wire := pay.decoded.2
    rw [DSL.Signature.accepts,Token.typed] at wire
    simp [Token.arguments,Token.inputTypes,DSL.Ty.fits] at wire
    obtain ⟨_,post,_⟩ := pay.applied
    have step := (post _ _).mpr ⟨rfl,rfl⟩
    obtain ⟨_,change⟩ := (DSL.Examples.Token.approve_iff (isStatic := f.readOnly)
      pay.initial.valid.1 f.sender.isLt wire.1 wire.2).mp step
    have pre : balance j f.owner who = s (bal who) := pay.before (.balance who) tracked
    have eq : balance a.pending f.owner who = t (bal who) := pay.rep (.balance who) tracked
    have diff : TokenPeer.interface .approve ≠ TokenPeer.interface .transfer := by decide +kernel
    rw [eq,pre,change]
    simp only [Token.arguments] at args
    simp [movement,address,args,pay.abi,diff,DSL.Examples.Token.approveNext]
    split <;> simp [DSL.replace,limit,bal]

private theorem balance_patch {base k : State} {owner token : World.Address}
    {localState : Storage.State} {who : Nat} (eq : k.ledger = (patch base owner localState).ledger)
    (distinct : token ≠ owner) : balance k token who = balance base token who := by
  unfold balance
  rw [eq]
  exact congrFun (ite_eq_right distinct) _

private theorem Transfers.netAtAnchor {final : Books} {calls : List Request} {hs : List Header}
    (chain : Transfers peers keys f last final j obs calls book)
    (separate : ∀ x, peers x → x ≠ f.owner) (covered : Covered hs peers keys f.owner calls) :
    Net peers keys f.owner j last calls := by
  induction chain with
  | done => intro token _ who _; simp [debits,credits]
  | @paid j obs req p target mode a tail book next m site fits registered child pay sub ih =>
    intro token registeredToken who tracked
    have rest := ih (fun r h => covered r (List.mem_cons_of_mem _ h)) token registeredToken who tracked
    change balance last token who + debits f.owner token who tail =
      balance a.pending token who + credits f.owner token who tail at rest
    have old : balance ((Kind.move mode).entry p target) token who = balance j token who := by
      obtain ⟨_,_,_,_,point,_⟩ := site.before
      exact balance_patch (base := Remote.base j f true) (k := p.journal) point.ledger
        (separate token registeredToken)
    have head : balance a.pending token who + (movement f.owner token who req).1 =
        balance j token who + (movement f.owner token who req).2 := by
      rw [←old]
      by_cases same : token = target
      · subst token
        rw [←child.sender]
        exact pay.net site.address (covered req List.mem_cons_self).2.1 who tracked
      · have diff : req.target ≠ token.val := fun h => same (Fin.ext (h.symm.trans site.address))
        simp [movement,diff]
        exact balance_patch (k := a.pending) (base := (Kind.move mode).entry p target)
          (owner := target) (congrArg (·.ledger) pay.summary.isolated) same
    simp only [debits,credits,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem Transfers.net {final : Books} {calls : List Request} {hs : List Header}
    {k : State} {localState : Storage.State}
    (chain : Transfers peers keys f last final j obs calls book)
    (initial : Ready peers keys f.owner j book)
    (covered : Covered hs peers keys f.owner calls)
    (ledger : k.ledger = (patch last f.owner localState).ledger) :
    Net peers keys f.owner j k calls := by
  intro token registered who tracked
  have sep := fun x h => (initial x h).1
  rw [balance_patch ledger (sep token registered)]
  exact chain.netAtAnchor sep covered token registered who tracked

end Deltas

end Calls

variable {σ : Type} {rt : Bytes} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {encode : σ → List Nat} {ready : σ → Storage.State → Prop}
    {name : String} {spec : Sends.Spec σ} {hs : List Header}

def TokenOutgoing (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (name : String) (spec : Sends.Spec σ) (hs : List Header) : Prop :=
  ∀ ⦃j : State⦄ ⦃a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, j.ledger.code f.codeAt = rt →
    f.codeAt = f.owner → ready a (project j f.owner) → StrictStep router ds groups encode j a f o b →
    ∀ d ∈ ds, d.header.name = name → Hit f d → o.exit.success = true →
      let expected := spec a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) b
      expected.defined ∧
      let calls := expected.calls
      ∀ peers keys book, Calls.Ready peers keys f.owner j book →
        Calls.Covered hs peers keys f.owner calls →
        ∃ anchor t final, Calls.Path f anchor j [] (calls.map Sends.ack) ∧
          o.pending.ledger = (patch anchor f.owner t).ledger ∧
          Calls.Transfers peers keys f anchor final j [] calls book ∧
          Calls.Ready peers keys f.owner o.pending final ∧
          Calls.Net peers keys f.owner j o.pending calls

theorem Outgoing.tokens (h : Outgoing rt router ds groups encode ready name spec)
    (effects : TokenPeer.Effects hs Token.code) :
    TokenOutgoing rt router ds groups encode ready name spec hs := by
  intro j a f o b image direct start step d mem method hit success
  obtain ⟨defined,anchor,t,path,ledger⟩ := h image direct start step d mem method hit success
  refine ⟨defined,?_⟩
  intro calls peers keys book initial covered
  obtain ⟨final,trace,post⟩ := path.tokens effects initial covered
  exact ⟨anchor,t,final,path,ledger,trace,post.reframe rfl rfl ledger,trace.net initial covered ledger⟩

end Hence.IR.Auto.Batch.Timed
