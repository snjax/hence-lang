import Hence.IR.Auto.Batch.ReadForecast

/-! Totality of the token reader for supported word queries. The premises concern
the request and the set of represented keys. They are independent of balances,
allowances, gas and the result of the forecast. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open DSL.Fixed JournalReplay.Participants

variable {σ : Type} {hs : List Header} {ps : Peers} {keys : Keys} {book : Books}
  {listed : ∀ t, Decidable (ps t)} {tracked : ∀ t k, Decidable (keys t k)}
  {q : Request}

structure CoinReadable (hs : List Header) (ps : Peers) (keys : Keys) (q : Request) : Prop where
  bound : q.target < 2^160
  member : ps ⟨q.target,bound⟩
  called : q.method ∈ hs
  valid : q.method.accepts q.args = true
  seen : ∀ k ∈ readCells q, keys ⟨q.target,bound⟩ k

/-- A participant book contains every balance and every ordered allowance
pair of its members. A supply query consumes no key. -/
theorem CoinReadable.ofParticipants {who : List Nat} (bound : q.target < 2^160)
    (member : ps ⟨q.target,bound⟩) (called : q.method ∈ hs)
    (valid : q.method.accepts q.args = true) (args : q.args ⊆ who) :
    CoinReadable hs ps (coinKeys who) q := by
  refine ⟨bound,member,called,valid,?_⟩
  match eq : q.args with
  | [] | [_] | [_,_] | _::_::_::_ =>
    rw [eq] at args
    simp [readCells, eq, coinKeys, Token.tracked, AddressBook.cells, AddressBook.pairs]
    all_goals
      simp [List.cons_subset] at args
      exact fun _ => args

private theorem pass {p : Prop} [Decidable p] {β : Type} {k : PLift p → Option β}
    (h : p) (rest : ∃ a, k ⟨h⟩ = some a) :
    ∃ a, (if ok : p then some (PLift.up ok) else none).bind k = some a := by
  rw [dite_eq_left h]
  exact rest

private theorem coinValue (effects : TokenPeer.Effects hs Token.code) (called : q.method ∈ hs)
    (valid : q.method.accepts q.args = true) (viewing : q.method.view = true) (s : DSL.State) :
    ∃ n, readValue q s = some n := by
  obtain ⟨m,entry,tag,_⟩ := effects _ called
  rw [tag] at viewing valid
  cases m <;> try (simp [TokenPeer.entries] at entry)
  all_goals try (change false = true at viewing; contradiction)
  all_goals
    match eq : q.args with
    | [] | [_] | [_,_] | _::_::_::_ =>
      rw [eq] at valid
      simp [readValue,tag,eq] <;>
        simp [TokenPeer.interface, Token.method, Token.header, DSL.Examples.Token,
          TokenPeer.atom, Header.accepts, Header.layout, Field.layout, DSL.Fixed.accepts] at valid

/-- A supported, covered view request always has an answer for any logical
book. The corresponding physical read and gas checks remain in `readRuns`. -/
theorem coins_total (effects : TokenPeer.Effects hs Token.code)
    (h : CoinReadable hs ps keys q) (v : q.method.view = true) :
    ∃ a, (coins (σ:=σ) hs ps keys book listed tracked).read q v = some a := by
  let t : World.Address := ⟨q.target,h.bound⟩
  let _ := listed t
  let _ := tracked t
  refine pass h.bound (pass h.member (pass h.called (pass h.seen ?_)))
  obtain ⟨n,ans⟩ := coinValue effects h.called h.valid v (book t)
  dsimp only
  split
  · exact ⟨_, rfl⟩
  next miss =>
    rw [ans] at miss
    contradiction

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
