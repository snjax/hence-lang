import Hence.Market.Exact.Progress
import Hence.Market.NextSwap

/-! Forecast all four Market price queries using the exact costs in
    Quote.Agreement. Only a balance query that reaches the token runs
    the interpreter, and its entire observation tree is retained. -/
namespace Hence.Market.Replay.Next
open IR IR.Auto IR.Auto.ServiceReplay World World.Execution
open DSL.Exchange (Direction Exact)
open Exchange (quoteMethod amount)
open Quote (landing fee returnFee)
attribute [local irreducible] run project Quote.entry landing fee amount
  Query.child Query.entry Query.finish Query.ready Query.fee
set_option maxHeartbeats 500000
set_option maxRecDepth 30000

private def answer (j : State) (p q : Process) (d : Direction) (e : Exact) (n : Nat) (ex : Exit) :=
  let out := Exchange.Answer.answer d e (p.journal.ledger.balance p.env.owner) n ex
  Gate.finalResult j q (returnFee e out) q.journal (Exchange.Answer.discharge out)

private def resolve (j : State) (p : Process) (token : Address) (d : Direction) (e : Exact) (n : Nat) :=
  let r := Query.ready p
  if p.env.gas < Query.fee p then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else if r.env.gas < StaticRead.fee r token then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else if r.journal.depth+1 > 1024 then
    answer j p (StaticRead.declined r token [n,landing d e,Layout.reply]) d e n .refused
  else
    match run (Query.entry p token) (Query.child p token) with
    | none => none
    | some a => answer j p (Query.finish p token n (landing d e) [Layout.reply] a) d e n a.exit

private theorem resolved {j p token d e n agrees actual}
    (h : Quote.Resolution j p token d e n agrees actual) :
    actual = resolve j p token d e n := by
  unfold Quote.Resolution at h
  unfold resolve
  dsimp only at h ⊢
  split at h <;> simp only [*,↓reduceIte]
  split at h <;> simp only [*,↓reduceIte]
  have step := h.2
  split at step
  next stop => rw [ite_eq_left stop]; exact step.2.2
  next go =>
    rw [ite_eq_right go]
    split at step
    next eq => rw [eq]; exact step
    next a eq => rw [eq]; exact step.1.2.2

variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {d : Direction} {e : Exact}

private def through (j : State) (f : Frame) (token : Address) (d : Direction) (e : Exact) :=
  let n := amount f
  let g := 115 + fee (Pure.input f)
  if n = 0 then Gate.rejected j (start j f) (g+5)
  else if f.gas < g then some ⟨j,.exception,0,[]⟩
  else resolve j (Quote.entry j f d e) token d e n

private theorem computed {token : Address} (h : Quote.Agreement j f s token d e) :
    run j f = through j f token d e := by
  unfold Quote.Agreement at h
  unfold through
  dsimp only at h ⊢
  split at h
  next zero => rw [ite_eq_left zero]; exact h.2
  next pos =>
    rw [ite_eq_right pos]
    split at h
    next gas => rw [ite_eq_left gas]; exact h
    next gas => rw [ite_eq_right gas]; exact resolved h

private def malformed (j : State) (f : Frame) (m : Exchange.Method) :=
  Gate.rejected j (start j f)
    (115 + (GatedBucket.cost plan (Pure.input f) + Bucket.gateCost (StaticABI.size (Exchange.method m))) + 5)

private theorem denied {m : Exchange.Method} (h : Ready live j f s)
    (hit : (Operation.base m).Hit (Pure.input f)) (free : j.ledger.state.transient f.owner 0 = 0)
    (bad : ¬ Region.allowed (StaticABI.size (Exchange.method m)) (Pure.input f)) :
    run j f = malformed j f m := by
  have pre := GatedBucket.prepend checked h.img free
    ((GatedBucket.enter checked (listed m).1 hit.base).trans
      (Bucket.guarded (guards m) deny hit.long))
  rw [ite_eq_right bad] at pre
  rw [run,h.ordinary,ite_eq_right (by decide : ¬ false = true)]
  have stop : Gate.Deny (j.ledger.code f.codeAt) reject := h.img.symm ▸ installed.deny
  have stopAt (g : Nat) (b : EVM.Frame) :
      Gate.Deny (Execution.image (next (start j f) g b j)) reject := stop
  have eq := Gate.Deny.linear (stopAt _ _) pre (s:=[]) (m:=[]) rfl (by simp) j
  exact eq

private def dispatchQuote (j : State) (f : Frame) (d : Direction) (e : Exact) : Option Outcome :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if Region.allowed (StaticABI.size (Exchange.method (quoteMethod d e))) (Pure.input f) then
      through j f (Direct.Meter.token j f.owner) d e
    else malformed j f (quoteMethod d e)
  else some (Gate.refusal j f.gas)

private theorem executed (h : Ready live j f s)
    (hit : (Operation.base (quoteMethod d e)).Hit (Pure.input f)) :
    run j f = dispatchQuote j f d e := by
  unfold dispatchQuote
  split
  next free =>
    split
    next ok =>
      have dec : Exchange.Decodes (quoteMethod d e) (Pure.input f) :=
        ⟨hit.base.trans (((listed _).2).trans (Exchange.selectors _).symm),ok,
        (Exchange.wellTyped _ _).mpr (by cases d <;> cases e <;> rfl)⟩
      have eq : Direct.Meter.token j f.owner = ⟨DSL.Exchange.token s,h.valid.metadata.token⟩ := by
        apply Fin.ext
        change (project j f.owner).current 0 % 2^160 = DSL.Exchange.token s
        rw [h.rep.token,Nat.mod_eq_of_lt h.valid.metadata.token]
      rw [eq]
      exact computed (Quote.agreement h.ordinary h.img free h.fit.balance dec h.valid h.clean h.rep)
    next bad => exact denied h hit free bad
  next busy =>
    have gate : Gate.Installed (j.ledger.code f.codeAt) reject := h.img.symm ▸ installed
    exact gate.run_locked h.ordinary busy

def quoteRows : List (Direction × Exact) :=
  [(.ethToToken,.input),(.ethToToken,.output),(.tokenToEth,.input),(.tokenToEth,.output)]

def quoteOp (x : Direction × Exact) := Operation.base (quoteMethod x.1 x.2)

def quoteRow (f : Frame) :=
  quoteRows.find? (fun x => Region.sig (Pure.input f) == (quoteOp x).row.tag)

private def evaluateQuote (j : State) (f : Frame) :=
  (quoteRow f).map (fun x => dispatchQuote j f x.1 x.2)

private theorem exactQuote {r : Option Outcome} (h : Ready live j f s)
    (pass : evaluateQuote j f = some r) : run j f = r := by
  obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp pass
  have same := List.find?_some found
  exact executed h (Operation.hit (x:=quoteOp x) (i:=Pure.input f) (eq_of_beq same))

/-- The outer option checks the request and selector. The inner option
    propagates unsupported execution in the token contract. -/
def quote (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  runForecast evaluateQuote who owner k i

def Quotes (who : List Nat) (owner : Address) (k : State) : Prop :=
  Forecast evaluateQuote who owner k

theorem quotes {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    Quotes who owner k :=
  forecasted img native valid clean rep sep exactQuote

/-- Coverage of the optional STATICCALL does not assume that the balance
    query returns a valid price or even succeeds. -/
def quoteCovered (j : State) (f : Frame) :=
  (quoteRow f).isSome && Market.Exact.leaf j.ledger.code (Direct.Meter.token j f.owner)

private theorem dispatch_defined (ok : Market.Exact.leaf j.ledger.code (Direct.Meter.token j f.owner) = true) :
    dispatchQuote j f d e ≠ none := by
  let p := Quote.entry j f d e
  let token := Direct.Meter.token j f.owner
  obtain ⟨native,localCode⟩ := Bool.and_eq_true_iff.mp ok
  have atCode : (Query.child p token).codeAt = token := by with_unfolding_all rfl
  obtain ⟨o,ran⟩ := Coverage.local_total (j:=Query.entry p token) (f:=Query.child p token)
    localCode (by with_unfolding_all rfl) (by rw [atCode]; simpa [token] using native)
  have rejectOK (p g) : Gate.rejected j p g ≠ none := by unfold Gate.rejected; split <;> simp
  have finishOK (p g k ex) : Gate.finalResult j p g k ex ≠ none := by
    unfold Gate.finalResult
    split <;> simp
  unfold dispatchQuote through malformed resolve answer
  dsimp only
  rw [ran]
  dsimp only
  repeat' first | exact Option.some_ne_none _ | apply finishOK | apply rejectOK | split

theorem quote_defined {who : List Nat} {owner : Address} {k : State} {i : Request}
    (ok : eligible who owner k i = true) (covered : quoteCovered (i.credit k) i.frame = true) :
    (quote who owner k i).isSome = true ∧ quote who owner k i ≠ some none := by
  obtain ⟨row,leaf⟩ := Bool.and_eq_true_iff.mp covered
  obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp row
  simp only [quote,runForecast,ok,↓reduceIte,evaluateQuote,found,Option.map_some]
  exact ⟨rfl,fun bad => dispatch_defined leaf (Option.some.inj bad)⟩

end Hence.Market.Replay.Next
