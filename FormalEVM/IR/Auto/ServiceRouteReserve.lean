import FormalEVM.IR.Auto.ServiceRoutePrice
import FormalEVM.IR.Auto.ServiceReserveHistory
import FormalEVM.IR.Auto.StaticWordResult

/-! The pricing phase consumes a reserve read, preceded by a peer quote
    in exact-output mode. Keep its subtree available for composition with
    the optional registry lookup and later payments. -/
namespace FormalEVM.IR.Auto.ServiceRoutePrice
open World World.Execution Market
open ServiceReserveHistory
open ServiceRouteSource (Reads matchRead)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Service (Answer)
open DSL.Exchange (Exact price)
open ServiceRoutes (Sites Settlements)
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

variable {j : State} {p : Process} {o : Outcome} {token peer to pool : Address}
  {head ret fee n r query gas reject exit pc : Nat} {xs : List Nat}
  {k : StaticWord.Continuation} {e : Exact} {ends : Settlements}

/-- Both vectors are in DSL order. The observed suffix also contains all
    nested calls, and each is covered by the same gate. -/
def Prefix (pool : Address) (rs : List Answer) (tr : Trace)
    (before after : List Observation) : Prop :=
  ∃ logs, after = before ++ logs ∧ ∀ {answers trace os}, Reads pool answers trace os →
    Reads pool (rs ++ answers) (tr ++ trace) (logs ++ os)

theorem Prefix.append {rs tr before middle more actions after}
    (a : Prefix pool rs tr before middle) (b : Prefix pool more actions middle after) :
    Prefix pool (rs ++ more) (tr ++ actions) before after := by
  obtain ⟨first,rfl,one⟩ := a
  obtain ⟨last,rfl,two⟩ := b
  refine ⟨first ++ last,List.append_assoc ..,?_⟩
  intro answers trace os tail
  simp only [List.append_assoc]
  exact one (two tail)

private theorem paid {k : Option Outcome} (eq : Market.Exact.low j p fee k = some o)
    (ok : o.exit.success = true) : k = some o := by
  unfold Market.Exact.low at eq
  split at eq
  · cases eq; contradiction
  exact eq

theorem reserve_success (eq : reserve j p token head ret xs k = some o) (ok : o.exit.success = true)
    (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner) :
    ∃ b r, Read p token b.observations r ∧
      Prefix p.env.owner [.abi (.returned r)] [effect p.env.owner token r] p.observations b.observations ∧
      snapshot b = snapshot p ∧ b.journal.ledger = p.journal.ledger ∧
      EVM.read 32 b.cpu.memory = r ∧ k b r = some o := by
  unfold reserve at eq
  obtain ⟨a,r,ran,word,finish⟩ := query_success (paid eq ok) ok
  have kept := Query.preserved ran word head ret xs
  rw [kept.mload] at finish
  obtain ⟨logs,seen,extend⟩ := lockedQuery ran word kept gate busy
  refine ⟨_,r,ofQuery ran word kept rfl rfl,⟨logs,seen,?_⟩,?_,kept.ledger,kept.mload,finish⟩
  · intro _ _ _ tail
    exact extend tail
  · unfold snapshot; rw [kept.ledger,kept.frame]; rfl

private theorem priced_success (eq : priced j fee reject exit pc xs e n k p r = some o)
    (ok : o.exit.success = true) :
    ∃ b x, price e r (snapshot p).balance n = .success x ∧ b.observations = p.observations ∧
      snapshot b = snapshot p ∧ b.journal.ledger = p.journal.ledger ∧ k b x = some o := by
  unfold priced at eq
  dsimp only at eq
  split at eq
  · exact (denied ok eq).elim
  next x result =>
    have finish := paid eq ok
    refine ⟨_,x,result,?_,?_,?_,finish⟩ <;> rfl

def peerEffect (p : Process) (peer : Address) (n : Nat) : DSL.Service.Effect :=
  .call (Peer.quoteRequest p peer) (.abi (.returned n))

theorem peer_match (p : Process) (gas : Nat) (peer to : Address) (a : Outcome)
    (word : PeerCall.result a.exit = some n) :
    matchRead p.env.owner (Peer.quoteRequest p peer) (.abi (.returned n))
      ⟨.staticCall,StaticRead.child (ServicePeerQuote.ready p gas peer to) peer
        (Peer.quoteData (Pure.input p.env)),a.exit,a.gasLeft⟩ = true := by
  unfold matchRead Peer.quoteRequest
  dsimp only
  apply decide_eq_true
  exact ⟨rfl,rfl,congrArg (Option.map (fun i : EVM.Input => (i.data,i.value)))
    (Peer.quoteMessage p peer),rfl,rfl,rfl,rfl,
    congrArg DSL.Service.Answer.abi (PeerCall.reply.mp word).symm⟩

private theorem peer_success (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner)
    (eq : StaticWord.invoke j (ServicePeerQuote.ready p gas peer to) peer
      (Peer.quoteData (Pure.input p.env)) [peer.val,to.val] k = some o)
    (ok : o.exit.success = true) :
    ∃ b n, n < EVM.modulus ∧
      Prefix p.env.owner [.abi (.returned n)] [peerEffect p peer n] p.observations b.observations ∧
      snapshot b = snapshot p ∧ b.env.owner = p.env.owner ∧
      b.journal.ledger = p.journal.ledger ∧ k b n = some o := by
  obtain ⟨a,n,ran,word,_,finish⟩ := StaticWord.invoke_success eq ok
  let q := ServicePeerQuote.ready p gas peer to
  let child := StaticRead.child q peer (Peer.quoteData (Pure.input p.env))
  let logs : List Observation := ⟨.staticCall,child,a.exit,a.gasLeft⟩ :: a.observed
  let b := PeerCall.proceed (StaticRead.finish q peer (Peer.quoteData (Pure.input p.env))
    [peer.val,to.val] a) [peer.val,to.val]
  have ledger : b.journal.ledger = p.journal.ledger := StaticRead.ledger ran [peer.val,to.val]
  refine ⟨b,n,of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp word)),⟨logs,rfl,?_⟩,
    ?_,rfl,ledger,finish⟩
  · intro _ _ _ tail
    exact Reads.cons ran (StaticWord.blocked (q:=q) (reject:=reject) gate busy ran).1
      (peer_match p gas peer to a word) tail
  · unfold snapshot; rw [ledger]; rfl

def answers : Exact → Nat → Nat → List Answer
  | .input,_,r => [.abi (.returned r)]
  | .output,n,r => [.abi (.returned n),.abi (.returned r)]

def effects (p : Process) (token peer : Address) : Exact → Nat → Nat → Trace
  | .input,_,r => [effect p.env.owner token r]
  | .output,n,r => [peerEffect p peer n,effect p.env.owner token r]

def Observed (p : Process) (token peer : Address) (e : Exact) (k : Continue) (o : Outcome) : Prop :=
  ∃ b r n x, n < EVM.modulus ∧ r < EVM.modulus ∧
    (e = .input → n = ServiceReplay.arg (snapshot p) 0) ∧
    Prefix p.env.owner (answers e n r) (effects p token peer e n r) p.observations b.observations ∧
    price e r (snapshot p).balance n = .success x ∧ snapshot b = snapshot p ∧
    b.journal.ledger = p.journal.ledger ∧ k b x n = some o

attribute [local irreducible] price reserve priced Peer.quoteData EVM.read

theorem input_success {k : Continue} (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner)
    (eq : input j p query reject exit ends token peer to k = some o) (ok : o.exit.success = true) :
    Observed p token peer .input k o := by
  unfold input at eq
  dsimp only at eq
  have call := paid eq ok
  obtain ⟨b,r,read,seen,snap,book,_,step⟩ := reserve_success call ok gate busy
  obtain ⟨a,x,result,obs,after,kept,finish⟩ := priced_success step ok
  change snapshot b = snapshot p at snap
  refine ⟨a,r,ServiceReplay.arg (snapshot p) 0,x,EVM.read_lt 32 _,read.fit,fun _ => rfl,
    ?_,?_,after.trans snap,kept.trans book,finish⟩
  · rw [obs]; exact seen
  · rw [snap] at result; exact result

theorem output_success {k : Continue} (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner)
    (eq : output j p query reject exit gas ends token peer to k = some o) (ok : o.exit.success = true) :
    Observed p token peer .output k o := by
  unfold output at eq
  dsimp only at eq
  obtain ⟨q,n,fit,first,same,owner,ledger,go⟩ := peer_success gate busy (paid eq ok) ok
  have gateQ : Gate.Installed (q.journal.ledger.code q.env.owner) reject := by
    rw [owner,ledger]; exact gate
  have busyQ : Gate.locked q.journal q.env.owner := by
    rw [Gate.locked,owner,ledger]; exact busy
  unfold fromPeer at go
  dsimp only at go
  have call := paid go ok
  obtain ⟨b,r,read,seen,snap,book,_,step⟩ := reserve_success call ok gateQ busyQ
  split at step
  · exact (denied ok step).elim
  obtain ⟨a,x,result,obs,after,kept,finish⟩ := priced_success step ok
  change snapshot b = snapshot q at snap
  change Prefix q.env.owner _ [effect q.env.owner token r] q.observations b.observations at seen
  rw [owner] at seen
  refine ⟨a,r,n,x,fit,read.fit,by simp,?_,?_,after.trans (snap.trans same),kept.trans (book.trans ledger),finish⟩
  · rw [obs]; exact first.append seen
  · rw [snap,same] at result; exact result

variable {code : EVM.Bytes} {sites : Sites} {f : World.Frame} {hop : ServiceRoutes.Hop}

/-- Compose the optional registry prefix, the optional peer quote and the
    mandatory balanceOf read. No assumption is made about child behaviour. -/
def Priced (j : State) (f : World.Frame) (p : Process) (hop : ServiceRoutes.Hop)
    (token peer : Address) (k : Continue) (o : Outcome) : Prop :=
  ∃ b r n x, n < EVM.modulus ∧ r < EVM.modulus ∧
    (hop.exact = .input → n = ServiceReplay.arg (snapshot p) 0) ∧
    price hop.exact r (snapshot p).balance n = .success x ∧ snapshot b = snapshot p ∧
    b.journal.ledger = p.journal.ledger ∧ k b x n = some o ∧
    ∀ s, ServiceRouteSource.sameFactory j f hop s →
      Reads f.owner (ServiceRouteSource.answers hop peer.val (answers hop.exact n r))
        (ServiceRouteSource.history hop (snapshot p) s peer.val ++ effects p token peer hop.exact n r)
        b.observations

theorem Observed.priced {k : Continue}
    (h : Observed p token peer hop.exact k o)
    (ready : ServiceRoutes.Ready code sites j f hop token peer to p) :
    Priced j f p hop token peer k o := by
  obtain ⟨b,r,n,x,fit,width,amount,⟨logs,seen,add⟩,result,same,book,finish⟩ := h
  refine ⟨b,r,n,x,fit,width,amount,result,same,book,finish,?_⟩
  intro s slot
  have tail := add Reads.nil
  rw [List.append_nil,List.append_nil,List.append_nil] at tail
  rw [show p.env.owner = f.owner by rw [ready.frame]] at tail
  rw [seen]
  exact (ServiceRouteSource.observed ready slot).2 tail

def replay (j : State) (p : Process) (query reject exit gas : Nat) (ends : Settlements)
    (token peer to : Address) (e : Exact) (k : Continue) :=
  match e with
  | .input => input j p query reject exit ends token peer to k
  | .output => output j p query reject exit gas ends token peer to k

structure History (code : EVM.Bytes) (sites : Sites) (ends : Settlements)
    (query reject exit gas : Nat) : Prop extends Certificate code sites ends query reject exit gas where
  observed : ∀ {j f p hop token peer to k o},
    ServiceRoutes.Ready code sites j f hop token peer to p →
    replay j p query reject exit gas ends token peer to hop.exact k = some o →
    o.exit.success = true → Priced j f p hop token peer k o
  eval : ∀ {j f p hop token peer to o}, ServiceRoutes.Ready code sites j f hop token peer to p →
    World.Execution.eval j p = some o → o.exit.success = true →
    Priced j f p hop token peer (fun b _ _ => World.Execution.eval j b) o

theorem Certificate.history (h : Certificate code sites ends query reject exit gas) :
    History code sites ends query reject exit gas := by
  have observed : ∀ {j f p hop token peer to k o},
      ServiceRoutes.Ready code sites j f hop token peer to p →
      replay j p query reject exit gas ends token peer to hop.exact k = some o →
      o.exit.success = true → Priced j f p hop token peer k o := by
    intro j f p hop token peer to k o ready eq ok
    have gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject := by
      rw [←ready.owner,show p.journal.ledger.code p.env.codeAt = code from ready.img]
      exact h.peer.gate
    apply Observed.priced _ ready
    cases side : hop.exact <;> rw [side] at eq
    · exact input_success gate ready.busy eq ok
    · exact output_success gate ready.busy eq ok
  refine ⟨h,observed,?_⟩
  intro j f p hop token peer to o ready eq ok
  have ctx : Site code token p :=
    ⟨ready.img,ready.slot,ready.balance,ready.rw,ready.size,ready.busy,ready.owner⟩
  have cpu := ready.cpu
  apply observed ready _ ok
  cases side : hop.exact <;> rw [side] at cpu
  · exact (h.input ctx cpu (ready.positive side) j (fun b _ _ => eval j b) (by intros; rfl)).symm.trans eq
  · exact (h.output ctx cpu j (fun b _ _ => eval j b) (by intros; rfl)).symm.trans eq

end FormalEVM.IR.Auto.ServiceRoutePrice
