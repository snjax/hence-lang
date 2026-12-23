import Hence.Market.Exact.Continuation
import Hence.Market.Exact.Quote
import Hence.Market.RegistryProgress
import Hence.Market.TransferProgress
import Hence.Market.NextRoute

/-! Static progress for exact-input and exact-output orders. Check the
    selected peer before interpreting the route. Reuse the direct swap
    certificate after collection, including any refund to a locked pool. -/
namespace Hence.Market.Route.SafeInput
open World World.Execution
open Costed Market.Exact
open Replay.Next (registryMatches)
set_option maxRecDepth 32000
set_option maxHeartbeats 240000
attribute [local irreducible] run project Direct.execute

def Supported (j : State) (addr : Address) :=
  ∃ live s, Exchange.Represents live (project j addr) s ∧ DSL.Exchange.Valid s

def accepts (j : State) (addr : Address) :=
  !Calls.precompile addr && j.ledger.code addr == code &&
  Exact.leaf j.ledger.code (Direct.Meter.token j addr)

/-- A rejected order needs no exchange at the supplied address. An
    exact-output order can return ETH after collecting tokens. The source
    must be separate from the token so its gate survives collection. -/
def selected (roots : List Address) (p : Process) (k : Kind) (asset peer : Address) : Bool :=
  let d := snapshot p
  if (k.order d.input).admissible (ambient d) peer.val then
    roots.contains peer && accepts p.journal peer && peer != p.env.owner &&
      decide (p.journal.ledger.balance p.env.owner + p.journal.ledger.balance peer < 2^256) &&
      peer != asset && Exact.leaf p.journal.ledger.code asset &&
      (decide (k.exact = .input) ||
        (p.env.owner != asset && paymentTarget p.journal p.env.owner))
  else true

def children (c : Registry.Config) (roots : List Address) (p : Process) (k : Kind) (s : DSL.State) :=
  let asset := address (DSL.Exchange.token s)
  let arg := address (k.order (snapshot p).input).address
  if k.market = .token then
    registryMatches c p.journal (address (DSL.Exchange.factory s)) arg &&
      selected roots p k asset (address (c.lookup arg.val).val)
  else selected roots p k asset arg

/-- Admission uses the calldata and metadata at the frame boundary.
    No interpreter step or exploratory gas budget is required. -/
def check (c : Registry.Config) (roots : List Address) (j : State) (f : Frame) (k : Kind) : Bool :=
  if j.ledger.state.transient f.owner 0 = 0 then
    let p := Execution.start j f
    if k.Ready (snapshot p) then
      f.readOnly || children c roots {p with journal := writeTransient j f.owner 0 1}
        k (Replay.Next.projected j f)
    else true
  else true

/-- Frame progress requires no lower gas bound. Recheck transaction
    funding separately if the prepaid gas allowance changes. -/
theorem check.gas (c : Registry.Config) (roots : List Address) (j : State) (f : Frame) (k : Kind)
    (gas : Nat) : check c roots j {f with gas} k = check c roots j f k := by
  rfl

-- Abstract over the two control-flow steps so the kernel need not evaluate
-- the dispatch table to compare the calldata, ledger and caller.
private theorem positions (c : Registry.Config) (roots : List Address) (j : State)
    (f : Frame) (k : Kind) (fee cost : Nat) (init cpu : EVM.Frame) :
    let p := next (Execution.start j f) fee init j
    let q := next p cost cpu (writeTransient p.journal p.env.owner 0 1)
    check c roots j f k =
      (if j.ledger.state.transient f.owner 0 = 0 then
          if k.Ready (snapshot p) then
            p.env.readOnly || children c roots q k (Replay.Next.projected j f)
          else true
        else true) := by
  rfl

private theorem enteredCheck (c : Registry.Config) (roots : List Address) (j : State)
    (f : Frame) (k : Kind) :
    let p := entered j f k.pc
    check c roots j f k =
      (if j.ledger.state.transient f.owner 0 = 0 then
          if k.Ready (snapshot p) then
            p.env.readOnly || children c roots (k.enter p) k (Replay.Next.projected j f)
          else true
        else true) :=
  positions c roots j f k (IR.GatedBucket.fee plan f) k.cost
    ⟨k.pc,[IR.Region.sig (Pure.input f)],[]⟩ (k.body (snapshot (entered j f k.pc)))

def priceMode : Peer.Mode → DSL.Exchange.Exact
  | .input => .input
  | .output _ => .output

variable {mode : Peer.Mode} {e : DSL.Exchange.Exact}

/-- Each mode selects one peer arm for every forwarded amount and
    recipient. The direct checker covers the reserve read, potential
    refund and token transfer. -/
theorem child (p : Process) (peer dst : Address) (eth : Nat) (i : EVM.Input)
    (rep : Supported (PeerCall.entry p peer eth) peer)
    (ok : accepts (PeerCall.entry p peer eth) peer = true)
    (cash : (PeerCall.entry p peer eth).ledger.balance peer < 2^256)
    (sent : eth ≤ (PeerCall.entry p peer eth).ledger.balance peer)
    (refund : priceMode mode = .output → paymentTarget (PeerCall.entry p peer eth) p.env.owner = true) :
    Exact.Closed (PeerCall.entry p peer eth)
      (run (PeerCall.entry p peer eth) (PeerCall.child p peer eth (mode.data i dst))) := by
  let j := PeerCall.entry p peer eth
  let f := PeerCall.child p peer eth (mode.data i dst)
  obtain ⟨live,s,repr,valid⟩ := rep
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨native,img⟩,leaf⟩ := ok
  have hit : (Operation.direct .ethToToken (priceMode mode) true).Hit (Pure.input f) := by
    apply Operation.hit
    change EVM.read 4 (mode.data i dst) = _
    simp only [Peer.Mode.data,Peer.first,List.append_assoc,Proof.Inline.read_prefix]
    cases mode <;> simp only [Peer.Mode.selector,priceMode] <;> decide +kernel
  have start := hit.execution (f:=f) (j:=j) (by simpa [f,PeerCall.child] using native) img
  refine (show Exact.Closed j (run j f) from ?_)
  have eq : run j f = Direct.execute (.ether (priceMode mode) true) j f :=
    start.trans (Direct.exact (.ether (priceMode mode) true) (pool live j f s) f img rfl rfl repr valid cash sent)
  rw [eq]
  apply Direct.closed
  unfold Direct.covered
  split
  · split
    · rfl
    refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨leaf,?_⟩))
    cases mode with
    | input => rfl
    | output _ => exact refund rfl
  · rfl

variable {p : Process} {peer asset dst : Address} {j : State} {eth n : Nat}

/-- The cash bound allows the parent to forward any funded amount. -/
structure Ready (j : State) (src peer : Address) : Prop where
  supported : Supported j peer
  ok : accepts j peer = true
  away : peer ≠ src
  limit : j.ledger.balance src + j.ledger.balance peer < 2^256

variable {src : Address} {m : State}

theorem same (ok : accepts j peer = true) (img : m.ledger.code = j.ledger.code)
    (eq : (project m peer).current = (project j peer).current) : accepts m peer = true := by
  simpa only [accepts,Direct.Meter.token,img,eq] using ok

theorem keeping (h : Supported j peer)
    (eq : (project m peer).current = (project j peer).current) : Supported m peer := by
  obtain ⟨live,s,rep,valid⟩ := h
  exact ⟨live,s,rep.same eq,valid⟩

theorem Ready.keep (h : Ready j src peer) (img : m.ledger.code = j.ledger.code)
    (cash : m.ledger.balance = j.ledger.balance)
    (eq : (project m peer).current = (project j peer).current) : Ready m src peer :=
  ⟨keeping h.supported eq,same h.ok img eq,h.away,by rw [cash]; exact h.limit⟩

theorem Ready.send (h : Ready p.journal p.env.owner peer) (paid : ¬ PeerCall.denied p eth)
    (dst : Address) (i : EVM.Input)
    (refund : priceMode mode = .output → paymentTarget p.journal p.env.owner = true) :
    Closed (PeerCall.entry p peer eth)
      (run (PeerCall.entry p peer eth) (PeerCall.child p peer eth (mode.data i dst))) := by
  have images : (PeerCall.entry p peer eth).ledger.code = p.journal.ledger.code := by
    simp only [PeerCall.entry,Send.entry,Calls.Ledger.transfer]
    split <;> rfl
  have slots : (project (PeerCall.entry p peer eth) peer).current =
      (project p.journal peer).current := by
    unfold project PeerCall.entry Send.entry Calls.Ledger.transfer
    dsimp only
    split <;> rfl
  have result : (PeerCall.entry p peer eth).ledger.balance peer = p.journal.ledger.balance peer + eth := by
    by_cases z : eth = 0
    · subst eth; rfl
    simp [PeerCall.entry,Send.entry,Calls.Ledger.transfer,h.away,Ne.symm h.away,z]
  have room := h.limit
  have credit := Nat.le_of_not_lt (fun less => paid (.inr less))
  refine child p peer dst eth i (keeping h.supported slots) (same h.ok images slots)
    (by rw [result]; omega) (by rw [result]; omega) ?_
  intro output
  apply paymentTarget.keep (refund output) (congrFun images _)
  simp only [PeerCall.entry,Send.entry,Calls.Ledger.transfer]
  split <;> rfl

attribute [local irreducible] PeerCall.child Gate.rejected Gate.finalResult PeerCall.result low

theorem payClosed (h : Ready p.journal p.env.owner peer)
    (refund : priceMode mode = .output → paymentTarget p.journal p.env.owner = true) :
    Closed j (Costed.pay j mode eth peer dst p) := by
  unfold Costed.pay
  dsimp only
  apply Closed.low
  split
  · exact .exception
  split
  · exact .rejected
  next paid =>
    obtain ⟨a,ran,_⟩ := Ready.send (mode:=mode) (p:=mode.ready p eth peer dst [])
      h paid dst (Pure.input p.env) refund
    rw [ran,Option.bind_some]
    split
    · exact .rejected
    · exact .low .returned

structure Link (j : State) (src asset peer : Address) (e : DSL.Exchange.Exact) : Prop where
  ready : Ready j src peer
  away : peer ≠ asset
  leaf : Exact.leaf j.ledger.code asset = true
  refund : e = .output → src ≠ asset ∧ paymentTarget j src = true

theorem collectClosed (h : Link p.journal p.env.owner asset peer (priceMode mode)) :
    Closed j (Costed.collect j p asset mode n eth peer dst) := by
  unfold Costed.collect
  refine .transferKeeping h.leaf ?_
  intro q owner img cash slots
  apply payClosed
  · rw [owner]
    exact h.ready.keep img cash (by unfold project; exact (slots peer h.away).persistent)
  intro output
  rw [owner]
  obtain ⟨away,ok⟩ := h.refund output
  exact paymentTarget.keep ok (congrFun img _) (congrFun (slots _ away).transient 0)

theorem Link.keep {q : Process} (h : Link p.journal p.env.owner asset peer e)
    (owner : q.env.owner = p.env.owner) (ledger : q.journal.ledger = p.journal.ledger) :
    Link q.journal q.env.owner asset peer e := by
  rw [owner]
  refine ⟨h.ready.keep (congrArg _ ledger) (congrArg _ ledger) ?_,h.away,?_,?_⟩
  · unfold project
    rw [ledger]
  · rw [ledger]
    exact h.leaf
  · intro output
    obtain ⟨away,ok⟩ := h.refund output
    exact ⟨away,paymentTarget.keep ok (by rw [ledger]) (by rw [ledger])⟩

attribute [local irreducible] DSL.Exchange.price Price.cost Costed.collect
theorem enoughClosed (h : Link p.journal p.env.owner asset peer .input) :
    Closed j (Costed.minimum j p asset peer dst eth) := by
  unfold Costed.minimum
  dsimp only
  split
  · exact .rejected
  · apply Closed.low
    apply collectClosed
    exact h

theorem pricedClosed (h : Link p.journal p.env.owner asset peer .input) :
    Closed j (Costed.inputPrice j p asset peer dst n) := by
  unfold Costed.inputPrice
  dsimp only
  split
  · exact .rejected
  · apply Closed.low
    apply enoughClosed
    exact h

theorem inputClosed (h : Link p.journal p.env.owner asset peer .input) :
    Closed j (reserveIn j p asset peer dst) := by
  unfold reserveIn Costed.read
  refine .low (.low (.queryKeeping h.leaf ?_))
  intro q owner ledger
  apply pricedClosed
  exact Link.keep (p:=p) (q:=q) h owner ledger

theorem maximumClosed (h : Link p.journal p.env.owner asset peer .output) :
    Closed j (Costed.maximum j p asset peer dst n eth) := by
  unfold Costed.maximum
  dsimp only
  split
  · apply Closed.low
    apply collectClosed
    exact h
  · exact .rejected

theorem outputPriceClosed {r : Nat} (h : Link p.journal p.env.owner asset peer .output) :
    Closed j (Costed.outputPrice j p asset peer dst r n) := by
  unfold Costed.outputPrice
  split
  · exact .rejected
  dsimp only
  split
  · exact .rejected
  · apply Closed.low
    apply maximumClosed
    exact h

theorem outputClosed (h : Link p.journal p.env.owner asset peer .output) :
    Closed j (reserveOut j p asset peer dst n) := by
  unfold reserveOut Costed.read
  refine .low (.low (.queryKeeping h.leaf ?_))
  intro q owner ledger
  apply outputPriceClosed
  exact Link.keep (p:=p) (q:=q) h owner ledger

/-- The route encodes a fresh quote. No assumptions about the original
    calldata are needed for the peer to decode this message. -/
theorem quoteRequest (p : Process) (peer : Address) (i : EVM.Input) :
    Exchange.Decodes (Exchange.quoteMethod .ethToToken .output)
      (Pure.input (StaticRead.child p peer (Peer.quoteData i))) := by
  refine ⟨Eq.trans ?_ (Exchange.selectors _).symm,⟨rfl,?_⟩,(Exchange.wellTyped _ _).mpr rfl⟩
  · change EVM.read 4 (Peer.quoteData i) = _
    simp only [Peer.quoteData,Peer.first,Proof.Inline.read_prefix]
    decide +kernel
  · change 36 ≤ (Peer.quoteData i).length
    exact Nat.le_of_eq (Peer.quoteLength i).symm

theorem Ready.quote (h : Ready p.journal p.env.owner peer) (i : EVM.Input) :
    ∃ a, run (StaticRead.entry p peer) (StaticRead.child p peer (Peer.quoteData i)) = some a := by
  obtain ⟨_,_,rep,valid⟩ := h.supported
  have ok := h.ok
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨native,img⟩,leaf⟩ := ok
  refine Quote.total (token:=Direct.Meter.token p.journal peer) ?_ img (quoteRequest p peer i) ?_ ?_ leaf
  · change Calls.precompile peer = false
    simpa using native
  · rw [show (project (StaticRead.entry p peer) (StaticRead.child p peer (Peer.quoteData i)).owner).current =
        (project p.journal peer).current by unfold project; rfl]
    change (project p.journal peer).current 0 = (Direct.Meter.token p.journal peer).val
    unfold Direct.Meter.token
    dsimp only
    rw [rep.token,Nat.mod_eq_of_lt valid.metadata.token]
  · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.limit

attribute [local irreducible] reserveIn reserveOut StaticRead.child
theorem quoteClosed (h : Link p.journal p.env.owner asset peer .output) :
    Closed j (Costed.quote j p asset peer dst) := by
  let q := Peer.Quote.ready p peer [dst.val]
  unfold Costed.quote
  dsimp only
  apply Closed.low
  split
  · exact .exception
  split
  · exact .rejected
  obtain ⟨a,ran⟩ := Ready.quote (p:=q) h.ready (Pure.input p.env)
  rw [ran,Option.bind_some]
  split
  · exact .rejected
  · apply Closed.low
    apply outputClosed
    exact Link.keep (p:=p) (q:=PeerCall.proceed
      (StaticRead.finish q peer (Peer.quoteData (Pure.input p.env)) [peer.val,dst.val] a)
      [peer.val,dst.val]) h rfl (StaticRead.ledger ran [peer.val,dst.val])

variable {k : Kind} {c : Registry.Config} {roots : List Address}

theorem chosen (valid : ∀ a ∈ roots, Supported p.journal a)
    (ok : selected roots p k asset peer = true)
    (good : (k.order (snapshot p).input).admissible (ambient (snapshot p)) peer.val) :
    Link p.journal p.env.owner asset peer k.exact := by
  simp only [selected,good,↓reduceIte,Bool.and_eq_true,List.contains_iff_mem,
    bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨mem,checks⟩,apart⟩,room⟩,away⟩,leaf⟩,refund⟩ := ok
  refine ⟨⟨valid peer mem,checks,apart,room⟩,away,leaf,?_⟩
  intro output
  simpa [output] using refund

theorem resolveClosed
    (linked : (k.order (snapshot p).input).admissible (ambient (snapshot p)) peer.val →
      Link p.journal p.env.owner asset peer k.exact) :
    Closed j (Costed.resolve j p k asset peer dst) := by
  unfold Costed.resolve
  dsimp only
  split
  next good =>
    have link := linked good
    apply Closed.low
    cases mode : k.exact with
    | input => apply inputClosed; rwa [mode] at link
    | output => apply quoteClosed; rwa [mode] at link
  · exact .rejected

theorem bodyClosed {s : DSL.State}
    (valid : ∀ a ∈ roots, Supported p.journal a)
    (pass : children c roots p k s = true) :
    Closed j (Costed.body j p k s) := by
  unfold children at pass
  unfold Costed.body
  dsimp only at pass ⊢
  split
  next lookup =>
    rw [ite_eq_left lookup] at pass
    obtain ⟨query,ok⟩ := Bool.and_eq_true_iff.mp pass
    unfold Costed.lookup
    refine registryMatches.resume query ?_
    intro q owner ledger snap
    apply resolveClosed
    rw [snap]
    exact fun good => Link.keep (p:=p) (q:=q) (chosen valid ok good) owner ledger
  next direct =>
    rw [ite_eq_right direct] at pass
    exact resolveClosed (chosen valid pass)

theorem closed {f : Frame} {live : LP.Scope} (valid : ∀ a ∈ roots, Supported j a)
    (ok : check c roots j f k = true) :
    Closed j (Costed.execute k (pool live j f (Replay.Next.projected j f)) f) := by
  rw [enteredCheck] at ok
  unfold Costed.execute
  split
  next free =>
    change j.ledger.state.transient f.owner 0 = 0 at free
    rw [ite_eq_left free] at ok
    split
    · exact .exception
    next =>
      unfold beginAt
      try dsimp only at ok ⊢
      split
      next ready =>
        change k.Ready (snapshot (entered j f k.pc)) at ready
        rw [ite_eq_left ready] at ok
        split
        · exact .exception
        next mutable =>
          change ¬ (entered j f k.pc).env.readOnly = true at mutable
          obtain ok := (Bool.or_eq_true_iff.mp ok).resolve_left mutable
          apply Closed.low
          refine bodyClosed ?_ ok
          intro a mem
          apply keeping (valid a mem)
          unfold project
          rfl
      · exact .rejected
  · unfold Gate.refusal
    split
    · exact .exception
    · exact ⟨_,rfl,.inr ⟨rfl,.inl rfl⟩⟩

end Hence.Market.Route.SafeInput
