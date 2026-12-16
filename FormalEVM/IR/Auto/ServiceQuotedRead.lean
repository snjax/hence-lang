import FormalEVM.IR.Auto.ServicePriceFailure

/-! A decoded word advances the checked STATICCALL continuation without
    assuming a successful outer frame. The next read uses that exact child
    result, including prior observations, remaining gas and warm addresses. -/
namespace FormalEVM.IR.Auto.ServiceFirstRead
open World World.Execution Market
open DSL.Exchange (Exact)
open ServiceReserveHistory (subtree)
open ServiceRouteSource (Reads)
open ServiceRoutePrice (peerEffect)
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

def Site.finish (s : Site) (a : Outcome) :=
  StaticRead.finish s.q s.target s.args s.stack a

structure Returned (s : Site) (a : Outcome) (n : Nat) : Prop where
  paid : s.afford
  depth : s.q.journal.depth + 1 ≤ 1024
  ran : run (StaticRead.entry s.q s.target) (StaticRead.child s.q s.target s.args) = some a
  word : PeerCall.result a.exit = some n

variable {g : Limits} {l : Layout} {p : Process} {token peer to : Address}
  {s : Site} {a b : Outcome} {n reject : Nat}

theorem Returned.resume (h : Returned s a n) (j : State) (k : StaticWord.Continuation)
    (paid : 27 ≤ (s.finish a).env.gas) :
    StaticWord.invoke j s.q s.target s.args s.stack k =
      k (PeerCall.proceed (s.finish a) s.stack) n := by
  unfold Site.finish at paid
  simp only [StaticWord.invoke,ite_eq_right (Nat.not_lt.mpr h.paid),
    ite_eq_right (Nat.not_lt.mpr h.depth),h.ran,Option.bind,StaticWord.settle,h.word,
    ite_eq_right (Nat.not_lt.mpr paid)]
  rfl

def afterQuote (l : Layout) (p : Process) (peer to : Address) (a : Outcome) (n : Nat) :=
  let q := ServicePeerQuote.ready p l.gas peer to
  let xs := [peer.val,to.val]
  let f := StaticRead.finish q peer (Peer.quoteData (Pure.input p.env)) xs a
  ServicePeerQuote.atQuery (PeerCall.proceed f xs) l.query (l.ends .output).reserve n xs

/-- The access charge at the second call implies enough gas for both
    the successful first decoder and the jump to the shared read routine. -/
theorem Returned.reserveFailure (h : Returned (site l p token peer to .output) a n)
    (fail : ReserveStop g (afterQuote l p peer to a n) token b .output (snapshot p).balance n)
    (j : State) (budget : Fee) :
    ServiceRoutePrice.output j p l.query reject l.exit l.gas l.ends token peer to (g.resume budget j) =
      rejection j budget .output reject l.exit p n b.exit
        (Query.finish (afterQuote l p peer to a n) token n (l.ends .output).reserve [peer.val,to.val] b) := by
  let s := site l p token peer to .output
  let q := afterQuote l p peer to a n
  have start : 2 ≤ p.env.gas - Peer.Quote.cost p.cpu.memory :=
    Nat.le_trans (Nat.le_add_right 2 _) h.paid
  have fuel : 2 ≤ (s.finish a).env.gas - 27 - 22 - Query.fee q :=
    Nat.le_trans (Nat.le_add_right 2 _) fail.access
  have prepare : Peer.Quote.cost p.cpu.memory ≤ p.env.gas := by omega
  have decode : 27 ≤ (s.finish a).env.gas := by omega
  have jump : 22 ≤ (s.finish a).env.gas - 27 := by omega
  have fee : Query.fee q ≤ q.env.gas := by change _ ≤ (s.finish a).env.gas - 27 - 22; omega
  unfold ServiceRoutePrice.output
  refine (ite_eq_right (Nat.not_lt.mpr prepare)).trans <|
    (h.resume j (ServiceRoutePrice.fromPeer j l.query reject l.exit l.ends token peer to (g.resume budget j)) decode).trans <|
    (ite_eq_right (Nat.not_lt.mpr jump)).trans <|
    (ite_eq_right (Nat.not_lt.mpr fee)).trans ?_
  have led : q.journal.ledger = p.journal.ledger := StaticRead.ledger h.ran [peer.val,to.val]
  have cash : (snapshot q).balance = (snapshot p).balance := by
    rw [snapshot,snapshot,led]; rfl
  simpa only [rejection,reduceCtorEq,true_and,↓reduceIte] using! fail.query (reject:=reject) cash j n
    (l.ends .output).reserve l.exit (l.ends .output).price [peer.val,to.val] budget

theorem Returned.reads (h : Returned (site l p token peer to .output) a n)
    (fail : ReserveStop g (afterQuote l p peer to a n) token b .output (snapshot p).balance n)
    (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner) :
    let q := afterQuote l p peer to a n
    ∃ logs, q.observations ++ subtree q token b = p.observations ++ logs ∧
      Reads p.env.owner [.abi (.returned n),ServiceReserveHistory.answer b.exit]
        [peerEffect p peer n,ServiceReserveHistory.event p.env.owner token b.exit] logs := by
  let q := afterQuote l p peer to a n
  let pre := ServicePeerQuote.ready p l.gas peer to
  have led : q.journal.ledger = p.journal.ledger :=
    StaticRead.ledger h.ran [peer.val,to.val]
  have rest := fail.reads (reject:=reject) (by rw [led]; exact gate)
    (by rw [Gate.locked,led]; exact busy)
  refine ⟨_,?_,Reads.cons h.ran (StaticWord.blocked (q:=pre) (reject:=reject) gate busy h.ran).1
    (ServiceRoutePrice.peer_match p l.gas peer to a h.word) rest⟩
  exact List.append_assoc ..

/-- The exact-output path consumes a peer word before the reserve call.
    The actual child exits determine failures of both decoding and pricing. -/
inductive Attempt (g : Limits) (l : Layout) (p : Process) (token peer to : Address) :
    Exact → Option Nat → Nat → Exit → Process → Bool → Prop where
  | first {e ex fin launched} (paid : (site l p token peer to e).afford)
      (fail : Failed (site l p token peer to e) ex fin launched) :
      Attempt g l p token peer to e none (ServiceReplay.arg (snapshot p) 0) ex fin launched
  | input {a : Outcome} (stop : initial g l p token peer to a) :
      Attempt g l p token peer to .input none (ServiceReplay.arg (snapshot p) 0) a.exit
        (Query.finish (reserve l p peer to) token peer.val (l.ends .input).reserve [to.val] a) true
  | next {a b : Outcome} {n : Nat}
      (prior : Returned (site l p token peer to .output) a n)
      (fail : ReserveStop g (afterQuote l p peer to a n) token b .output (snapshot p).balance n) :
      Attempt g l p token peer to .output (some n) n b.exit
        (Query.finish (afterQuote l p peer to a n) token n (l.ends .output).reserve [peer.val,to.val] b) true

def replies (ex : Exit) : Option Nat → List DSL.Service.Answer
  | none => [ServiceReserveHistory.answer ex]
  | some n => [.abi (.returned n),ServiceReserveHistory.answer ex]

def events (p : Process) (token peer : Address) (e : Exact) (ex : Exit) :
    Option Nat → DSL.Exchange.Full.Liquidity.Trace
  | none => [.call (request p token peer e) (ServiceReserveHistory.answer ex)]
  | some n => [ServiceRoutePrice.peerEffect p peer n,ServiceReserveHistory.event p.env.owner token ex]

variable {fin : Process} {e : Exact} {ex : Exit} {launched : Bool} {prior : Option Nat}

theorem Attempt.replay (h : Attempt g l p token peer to e prior n ex fin launched)
    (j : State) (budget : Fee) :
    ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to e (g.resume budget j) =
      rejection j budget e reject l.exit p n ex fin := by
  cases h with
  | first paid fail =>
    have bad : PeerCall.result ex = none := by cases fail with
      | depth => rfl
      | child _ _ bad => exact bad
    simp only [rejection,charge,bad]
    exact fail.replay paid j (g.resume budget j)
  | input stop => exact initial.replay (reject:=reject) stop j budget
  | next ret fail => exact ret.reserveFailure (reject:=reject) fail j budget

def Prior (e : Exact) : Option Nat → Prop
  | none => True
  | some n => e = .output ∧ n < EVM.modulus

def DeniedAt (g : Limits) (p : Process) (e : Exact) (prior : Option Nat) (ex : Exit) :=
  match prior with
  | none => match e with
    | .input => denied g .input (snapshot p).balance (ServiceReplay.arg (snapshot p) 0) ex
    | .output => PeerCall.result ex = none
  | some n => denied g .output (snapshot p).balance n ex

theorem Attempt.reads (h : Attempt g l p token peer to e prior n ex fin launched)
    (gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject)
    (busy : Gate.locked p.journal p.env.owner) :
    Prior e prior ∧ DeniedAt g p e prior ex ∧
      if launched then ∃ logs, fin.observations = p.observations ++ logs ∧
        Reads p.env.owner (replies ex prior) (events p token peer e ex prior) logs
      else fin.observations = p.observations := by
  cases h with
  | @first e _ _ _ _ fail =>
    obtain ⟨bad,reads⟩ := fail.reads gate busy
    exact ⟨trivial,by cases e <;> simp [DeniedAt,denied,bad],reads⟩
  | input stop =>
    exact ⟨trivial,stop.reason,_,rfl,stop.reads gate busy⟩
  | next ret fail =>
    exact ⟨⟨rfl,of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp ret.word))⟩,fail.reason,
      ret.reads fail gate busy⟩

end FormalEVM.IR.Auto.ServiceFirstRead
