import Hence.Market.Exact.Continuation
import Hence.Market.RegistryProgress
import Hence.Market.TransferProgress
import Hence.Market.NextRoute

/-! Static progress for exact-input orders. Check potential peer contracts
    before interpreting the route. Use the direct swap certificate recursively
    for the ETH purchase after a successful source token collection. -/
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

/-- A rejected order needs no exchange at the supplied address. -/
def selected (roots : List Address) (p : Process) (k : Kind) (asset peer : Address) : Bool :=
  let d := snapshot p
  if (k.order d.input).admissible (ambient d) peer.val then
    roots.contains peer && accepts p.journal peer && peer != p.env.owner &&
      decide (p.journal.ledger.balance p.env.owner + p.journal.ledger.balance peer < 2^256) &&
      peer != asset && Exact.leaf p.journal.ledger.code asset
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
  decide (k.exact = .input) &&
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
      (decide (k.exact = .input) &&
        if j.ledger.state.transient f.owner 0 = 0 then
          if k.Ready (snapshot p) then
            p.env.readOnly || children c roots q k (Replay.Next.projected j f)
          else true
        else true) := by
  rfl

private theorem enteredCheck (c : Registry.Config) (roots : List Address) (j : State)
    (f : Frame) (k : Kind) :
    let p := entered j f k.pc
    check c roots j f k =
      (decide (k.exact = .input) &&
        if j.ledger.state.transient f.owner 0 = 0 then
          if k.Ready (snapshot p) then
            p.env.readOnly || children c roots (k.enter p) k (Replay.Next.projected j f)
          else true
        else true) :=
  positions c roots j f k (IR.GatedBucket.fee plan f) k.cost
    ⟨k.pc,[IR.Region.sig (Pure.input f)],[]⟩ (k.body (snapshot (entered j f k.pc)))

/-- All forwarded amounts and recipients select the same child arm.
    The direct checker covers the reserve read and token transfer. -/
theorem child (p : Process) (peer dst : Address) (eth : Nat) (i : EVM.Input)
    (rep : Supported (PeerCall.entry p peer eth) peer)
    (ok : accepts (PeerCall.entry p peer eth) peer = true)
    (cash : (PeerCall.entry p peer eth).ledger.balance peer < 2^256)
    (sent : eth ≤ (PeerCall.entry p peer eth).ledger.balance peer) :
    Exact.Closed (PeerCall.entry p peer eth)
      (run (PeerCall.entry p peer eth) (PeerCall.child p peer eth (Peer.Mode.input.data i dst))) := by
  let j := PeerCall.entry p peer eth
  let f := PeerCall.child p peer eth (Peer.Mode.input.data i dst)
  obtain ⟨live,s,repr,valid⟩ := rep
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨native,img⟩,leaf⟩ := ok
  have hit : (Operation.direct .ethToToken .input true).Hit (Pure.input f) := by
    apply Operation.hit
    change EVM.read 4 (Peer.Mode.input.data i dst) = _
    simp only [Peer.Mode.data,Peer.first,List.append_assoc,Proof.Inline.read_prefix]
    decide +kernel
  have start := hit.execution (f:=f) (j:=j) (by simpa [f,PeerCall.child] using native) img
  refine (show Exact.Closed j (run j f) from ?_)
  have eq : run j f = Direct.execute (.ether .input true) j f :=
    start.trans (Direct.exact (.ether .input true) (pool live j f s) f img rfl rfl repr valid cash sent)
  rw [eq]
  apply Direct.closed
  unfold Direct.covered
  split
  · split
    · rfl
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨leaf,rfl⟩))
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
    (dst : Address) (i : EVM.Input) :
    Closed (PeerCall.entry p peer eth)
      (run (PeerCall.entry p peer eth) (PeerCall.child p peer eth (Peer.Mode.input.data i dst))) := by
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
  exact child p peer dst eth i (keeping h.supported slots) (same h.ok images slots)
    (by rw [result]; omega) (by rw [result]; omega)

attribute [local irreducible] PeerCall.child Gate.rejected Gate.finalResult PeerCall.result low

theorem payClosed (h : Ready p.journal p.env.owner peer) :
    Closed j (Costed.pay j .input eth peer dst p) := by
  unfold Costed.pay
  dsimp only
  apply Closed.low
  split
  · exact .exception
  split
  · exact .rejected
  next paid =>
    obtain ⟨a,ran,_⟩ := Ready.send (p:=Peer.Mode.input.ready p eth peer dst [])
      h paid dst (Pure.input p.env)
    rw [ran,Option.bind_some]
    split
    · exact .rejected
    · exact .low .returned

structure Link (j : State) (src asset peer : Address) : Prop where
  ready : Ready j src peer
  away : peer ≠ asset
  leaf : Exact.leaf j.ledger.code asset = true

theorem collectClosed (h : Link p.journal p.env.owner asset peer) :
    Closed j (Costed.collect j p asset .input n eth peer dst) := by
  unfold Costed.collect
  refine .transferKeeping h.leaf ?_
  intro q owner img cash slots
  apply payClosed
  rw [owner]
  exact h.ready.keep img cash (slots peer h.away)

theorem Link.keep {q : Process} (h : Link p.journal p.env.owner asset peer)
    (owner : q.env.owner = p.env.owner) (ledger : q.journal.ledger = p.journal.ledger) :
    Link q.journal q.env.owner asset peer := by
  rw [owner]
  refine ⟨h.ready.keep (congrArg _ ledger) (congrArg _ ledger) ?_,h.away,?_⟩
  · unfold project
    rw [ledger]
  · rw [ledger]
    exact h.leaf

attribute [local irreducible] DSL.Exchange.price Price.cost Costed.collect
theorem enoughClosed (h : Link p.journal p.env.owner asset peer) :
    Closed j (Costed.minimum j p asset peer dst eth) := by
  unfold Costed.minimum
  dsimp only
  split
  · exact .rejected
  · apply Closed.low
    apply collectClosed
    exact h

theorem pricedClosed (h : Link p.journal p.env.owner asset peer) :
    Closed j (Costed.inputPrice j p asset peer dst n) := by
  unfold Costed.inputPrice
  dsimp only
  split
  · exact .rejected
  · apply Closed.low
    apply enoughClosed
    exact h

theorem inputClosed (h : Link p.journal p.env.owner asset peer) :
    Closed j (reserveIn j p asset peer dst) := by
  unfold reserveIn Costed.read
  refine .low (.low (.queryKeeping h.leaf ?_))
  intro q owner ledger
  apply pricedClosed
  exact Link.keep (p:=p) (q:=q) h owner ledger

attribute [local irreducible] reserveIn
variable {k : Kind} {c : Registry.Config} {roots : List Address}

theorem chosen (valid : ∀ a ∈ roots, Supported p.journal a)
    (ok : selected roots p k asset peer = true)
    (good : (k.order (snapshot p).input).admissible (ambient (snapshot p)) peer.val) :
    Link p.journal p.env.owner asset peer := by
  simp only [selected,good,↓reduceIte,Bool.and_eq_true,List.contains_iff_mem,
    bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨mem,checks⟩,apart⟩,room⟩,away⟩,leaf⟩ := ok
  exact ⟨⟨valid peer mem,checks,apart,room⟩,away,leaf⟩

theorem resolveClosed (mode : k.exact = .input)
    (linked : (k.order (snapshot p).input).admissible (ambient (snapshot p)) peer.val →
      Link p.journal p.env.owner asset peer) :
    Closed j (Costed.resolve j p k asset peer dst) := by
  unfold Costed.resolve
  dsimp only
  split
  next good =>
    rw [mode]
    apply Closed.low
    apply inputClosed
    exact linked good
  · exact .rejected

theorem bodyClosed {s : DSL.State}
    (mode : k.exact = .input) (valid : ∀ a ∈ roots, Supported p.journal a)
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
    apply resolveClosed mode
    rw [snap]
    exact fun good => Link.keep (p:=p) (q:=q) (chosen valid ok good) owner ledger
  next direct =>
    rw [ite_eq_right direct] at pass
    exact resolveClosed mode (chosen valid pass)

theorem closed {f : Frame} {live : LP.Scope} (valid : ∀ a ∈ roots, Supported j a)
    (pass : check c roots j f k = true) :
    Closed j (Costed.execute k (pool live j f (Replay.Next.projected j f)) f) := by
  simp only [enteredCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨mode,ok⟩ := pass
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
          refine bodyClosed mode ?_ ok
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
