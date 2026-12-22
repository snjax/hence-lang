import Hence.IR.Auto.TokenQuery
import Hence.Market.NextQuote

/-! Turn the conditional quote forecast into a total price check on
    covered pool and token pairs. One rule handles both directions and
    both rounding modes, including arithmetic failures. -/
namespace Hence.Market.Replay.Next
open IR IR.Auto IR.Auto.ServiceReplay World World.Execution
open DSL.Exchange (Direction Exact ordered)
open Exchange (quoteMethod amount)
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
attribute [local irreducible] run project Quote.fee Query.fee TokenPeers.reserve amount
  Query.child Query.entry Query.finish Query.ready

/-- Sufficient frame gas, excluding transaction intrinsic costs. -/
def quoteGas : Nat := 115 + 212 + TokenPeers.queryGas 206

def price (j : State) (f : Frame) (x : Address) (d : Direction) (e : Exact) :=
  if amount f = 0 then DSL.Result.failure .empty
  else ordered d e (j.ledger.balance f.owner) (TokenPeers.reserve j f.owner x) (amount f)

private theorem query {j : State} {p : Process} {x : Address} {d : Direction} {e : Exact}
    {n : Nat} {agrees : Exit → Prop} {actual : Option Outcome}
    (h : Quote.Resolution j p x d e n agrees actual)
    (asset : TokenPeers.Backed p.journal p.env.owner x)
    (room : p.journal.depth+1 ≤ 1024) (left : TokenPeers.queryGas 206 ≤ p.env.gas) :
    let result := ordered d e (p.journal.ledger.balance p.env.owner)
      (TokenPeers.reserve p.journal p.env.owner x) n
    ∃ o, actual = some o ∧ o.exit = Exchange.Answer.discharge (some result) ∧
      p.env.gas ≤ o.gasLeft + TokenPeers.queryGas 206 := by
  obtain ⟨query,fee,a,ran,ex,fit,_,rest,used⟩ :=
    asset.query left n (Quote.landing d e) [Layout.reply]
  have depth : (Query.ready p).journal.depth+1 ≤ 1024 := by unfold Query.ready; exact room
  unfold Quote.Resolution at h
  dsimp only at h
  rw [ite_eq_right (Nat.not_lt.mpr query),ite_eq_right (Nat.not_lt.mpr fee),
    ite_eq_right (Nat.not_lt.mpr depth),ran] at h
  have done := h.2.1.2.2
  let result := ordered d e (p.journal.ledger.balance p.env.owner)
    (TokenPeers.reserve p.journal p.env.owner x) n
  have value : Exchange.Answer.answer d e (p.journal.ledger.balance p.env.owner)
      n a.exit = some result := by
    rw [ex,Exchange.Answer.answer,Exchange.decodeAmount fit]
  have tail := Quote.returnBound e (some result)
  rw [value,Gate.finalResult,ite_eq_right (Nat.not_lt.mpr (Nat.le_trans tail rest))] at done
  refine ⟨_,done,rfl,?_⟩
  dsimp only
  omega

private theorem stage (j : State) (f : Frame) (d : Direction) (e : Exact) :
    let p := Quote.entry j f d e
    p.journal = j ∧ p.env.owner = f.owner ∧
    p.env.gas = f.gas - (115 + Quote.fee (Pure.input f)) := by
  have base (g : Nat) (b : EVM.Frame) :
      let p := next (start j f) g b j
      p.journal = j ∧ p.env.owner = f.owner ∧ p.env.gas = f.gas - g :=
    ⟨rfl,rfl,rfl⟩
  unfold Quote.entry
  exact base _ _

attribute [local irreducible] Quote.entry
private theorem funded {j : State} {f : Frame} {s : DSL.State} {x : Address}
    {d : Direction} {e : Exact}
    (h : Quote.Agreement j f s x d e)
    (asset : TokenPeers.Backed j f.owner x)
    (depth : j.depth+1 ≤ 1024) (paid : quoteGas ≤ f.gas) :
    ∃ o, run j f = some o ∧
      o.exit = Exchange.Answer.discharge (some (price j f x d e)) ∧
      f.gas ≤ o.gasLeft + quoteGas := by
  have head := Quote.bound (Pure.input f)
  have cap : 115 + 212 + 5 ≤ quoteGas := by decide
  unfold Quote.Agreement at h
  dsimp only at h
  unfold price
  split at h
  next zero =>
    rw [ite_eq_left zero,h.2,Gate.rejected]
    change ∃ o, (if f.gas < _ then _ else _) = some o ∧ _
    rw [ite_eq_right (by omega)]
    exact ⟨_,rfl,rfl,by dsimp [start]; omega⟩
  next pos =>
    rw [ite_eq_right pos]
    rw [ite_eq_right (by omega)] at h
    obtain ⟨ledger,owner,gas⟩ := stage j f d e
    have left : TokenPeers.queryGas 206 ≤ (Quote.entry j f d e).env.gas := by
      unfold quoteGas at paid; omega
    obtain ⟨o,ran,ex,used⟩ := query h (by rw [ledger,owner]; exact asset)
      (by rw [ledger]; exact depth) left
    rw [ledger,owner] at ex
    refine ⟨o,ran,ex,?_⟩
    unfold quoteGas
    omega

/-- Eligibility uses only the prefix ledger, the book and the proposed request.
    A certified token must occupy the pool's current token slot. -/
def checkQuote (who : List Nat) (tokens : List Address) (owner : Address) (k : State)
    (d : Direction) (e : Exact) (i : Request) : Bool :=
  let input := Pure.input i.frame
  let m := quoteMethod d e
  i.frame.codeAt == owner && i.frame.owner == owner && i.opening.isSome &&
    decide (i.payable k) && decide (quoteGas ≤ i.frame.gas) &&
    who.contains owner.val && tokens.contains (Direct.Meter.token k owner) &&
    ambientOK (i.credit k) i.frame &&
    decide (Region.sig input = (Exchange.entry m).tag ∧
      Region.allowed (StaticABI.size (Exchange.method m)) input)

/-- The predicted result uses the checked arithmetic and credited ETH
    balance without running the parent or the token. -/
def quotePrice (k : State) (d : Direction) (e : Exact) (i : Request) :=
  price (i.credit k) i.frame (Direct.Meter.token k i.frame.owner) d e

/-- A successful DSL price returns its word. A DSL failure reverts with
    empty data. Both outcomes finish within the same sufficient budget. -/
def Priced (who : List Nat) (tokens : List Address) (owner : Address) (k : State) :=
  ∀ d e i, checkQuote who tokens owner k d e i = true →
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit = Exchange.Answer.discharge (some (quotePrice k d e i)) ∧
      i.frame.gas ≤ o.gasLeft + quoteGas

theorem priced {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    {tokens : List Address} {live : LP.Scope}
    (img : k.ledger.code owner = code) (native : Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents live (project k owner) s)
    (assets : owner.val ∈ who → ∀ x ∈ tokens, TokenPeers.Backed k owner x) :
    Priced who tokens owner k := by
  intro d e i pass
  simp only [checkQuote,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨site,own⟩,start⟩,pay⟩,enough⟩,book⟩,asset⟩,eth⟩,tag,size⟩ := pass
  have dec : Exchange.Decodes (quoteMethod d e) (Pure.input i.frame) :=
    ⟨tag.trans (Exchange.selectors _).symm,size,
      (Exchange.wellTyped _ _).mpr (by cases d <;> cases e <;> rfl)⟩
  have opened : (i.credit k).ledger.state.transient i.frame.owner 0 = 0 ∧
      (i.credit k).depth+1 ≤ 1024 := by
    obtain ⟨op,h⟩ := Option.isSome_iff_exists.mp start
    unfold Request.credit Calls.Ledger.transfer
    dsimp only
    split <;> simp [Request.before,Invocation.enter,h,Opening.enter]
  have agreement := Quote.agreement (j := i.credit k) (f := i.frame)
    (by rw [site,native]) (by rw [i.images,site,img]) opened.1
    (ambientOK.sound eth).balance dec valid clean
    (rep.same (by simp only [project,i.slots,own]))
  have slot : Direct.Meter.token k owner = ⟨DSL.Exchange.token s,valid.metadata.token⟩ := by
    apply Fin.ext
    change (project k owner).current 0 % 2^160 = DSL.Exchange.token s
    rw [rep.token,Nat.mod_eq_of_lt valid.metadata.token]
  rw [← slot] at agreement
  obtain ⟨o,ran,ex,used⟩ := funded agreement (by rw [own]; exact (assets book _ asset).credit i)
    opened.2 enough
  exact ⟨o,by simp [driveJournal,pay,ran],by unfold quotePrice; rw [own]; exact ex,used⟩

end Hence.Market.Replay.Next
