import Hence.IR.Auto.Batch.MoveTotal

/-! Certify coin peer availability for a forecast using only the request
and its covered keys. An ERC-20 refusal still yields a prediction. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open DSL.Fixed FrameProof JournalReplay.Participants

variable {Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer} {dom : Domain mix}
  {multi : Bool} {owner : World.Address} {oracle : Oracle peer} {q : Request}

/-- Reuse the predictor's exact footprint. The spender of a transferFrom
is the calling contract, even when the caller of that contract is different. -/
def coinCells (owner : World.Address) (q : Request) :=
  if q.method.view then readCells q else touched owner q

/-- Derive the reader or writer obligations from the admitted ABI.
The peer must be an actual address distinct from the mixed asset. -/
theorem Available.coin (args : q.method.accepts q.args = true) (other : q.target ≠ mix.asset.val)
    (peerAt : ∃ t : World.Address, q.target = t.val ∧ mix.peers t)
    (called : q.method ∈ [TokenPeer.interface .balanceOf, TokenPeer.interface .transfer,
        TokenPeer.interface .transferFrom])
    (use : ∀ t : World.Address, q.target = t.val → ∀ k ∈ coinCells owner q, mix.keys t k) :
    Available dom multi owner oracle q := by
  obtain ⟨t,addr,mem⟩ := peerAt
  specialize use t addr
  obtain ⟨target,method,xs⟩ := q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at called
  rcases called with rfl | rfl | rfl
  · refine .query args other t addr mem rfl rfl use ?_
    change DSL.Fixed.accepts [.address] xs = true at args
    match xs with
    | [] | [_] | _::_::_ =>
      simp [DSL.Fixed.accepts] at args <;> simp [readValue]
  all_goals
    refine .send args other t addr mem rfl use ?_
    first
    | change DSL.Fixed.accepts [.address,.uint] xs = true at args
    | change DSL.Fixed.accepts [.address,.address,.uint] xs = true at args
    match xs with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ =>
      simp [DSL.Fixed.accepts,Atom.accepts] at args <;> simp [Forecast.parseSend,args]

/-- For a participant book only the address arguments and caller matter.
The final argument of each supported write is an amount, never a key. -/
theorem Available.coinOfParticipants {who : List Nat} (args : q.method.accepts q.args = true)
    (other : q.target ≠ mix.asset.val)
    (peerAt : ∃ t : World.Address, q.target = t.val ∧ mix.peers t)
    (called : q.method ∈ [TokenPeer.interface .balanceOf, TokenPeer.interface .transfer,
        TokenPeer.interface .transferFrom])
    (keys : mix.keys = coinKeys who) (member : owner.val ∈ who)
    (addresses : (if q.method.view then q.args else q.args.dropLast) ⊆ who) :
    Available dom multi owner oracle q := by
  apply Available.coin args other peerAt called
  intro t _
  rw [keys]
  cases v : q.method.view <;>
    match eq : q.args with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ =>
      simp [v,eq,List.cons_subset] at addresses
      simp only [coinCells,v,eq,readCells,touched,↓reduceIte,Bool.false_eq_true]
      repeat' split
      all_goals simp [coinKeys,Token.tracked,AddressBook.cells,AddressBook.pairs,member,addresses]

end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
