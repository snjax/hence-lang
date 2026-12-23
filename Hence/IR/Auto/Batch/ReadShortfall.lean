import Hence.IR.Auto.Batch.ReadQuote
import Hence.IR.Auto.Remote.Total
import Hence.IR.Auto.Remote.Fault

/-! All-grant checker for fixed STATICCALL paths. We reuse the reader that
estimates a sufficient budget. A separate check on the forecast path rules
out recovery after a failed child. No receipt is an input to that check. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants
attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {σ Scope : Type} {j : State} {f : World.Frame} {held : Bool}
  {prog : Flow (Result σ)} {r : Disposition σ} {q : Request} {hs : List Header}
  {obs : List Observation} {Q : Remote.Postcondition σ} {out : Option Outcome}

/-- A recovery handler makes this path ineligible. The original program
still controls execution. Only the prediction is made stricter. -/
def stops : Flow (Result σ) → Bool
  | .fail => true
  | _ => false

def strict : Flow (Result σ) → Flow (Result σ)
  | .call req k =>
    if stops (k .reverted) then .call req fun a => strict (k a)
    else .reason "unhandled child failure"
  | m => m

private theorem stop {m : Flow (Result σ)} (h : stops m = true) : m = .fail := by
  cases m <;> first | rfl | contradiction

/-- Both the exact EIP-150 grant and the executed child are fixed by the
call site. The resource bound comes from the peer's checked tariff. -/
structure ShortChild (j : State) (f : World.Frame) (held : Bool)
    (obs : List Observation) (q : Request) (p : Process) (t : World.Address)
    (a : Outcome) (cap : Nat) : Prop where
  sent : Remote.Sent j f held obs q p t
  run : World.Execution.run (StaticRead.entry p t)
    (StaticRead.child p t (Remote.calldata q)) = some a
  low : StaticRead.grant p t < cap
  empty : a.observed = []
  exit : a.exit = .exception
  left : a.gasLeft = 0
  retry : ∃ n, ∀ gas, cap ≤ gas → ∃ o, World.Execution.run (StaticRead.entry p t)
    {StaticRead.child p t (Remote.calldata q) with gas} = some o ∧
    Remote.decode o.exit = .returned [n]

def ChildGap (rate : Header → Nat) (j : State) (f : World.Frame) (held : Bool) (o : Outcome) :=
  ∃ obs q p t a, ShortChild j f held obs q p t a (rate q.method) ∧
    o.observed = obs ++ Remote.visits p t q a

/-- Each child produces the prescribed reply, or runs short. An expected
refusal has no fallback branch and need not be a successful getter. -/
def Services (j : State) (f : World.Frame) (q : Request) (expected : Reply) (cap : Nat) :=
  ∀ {held obs p t}, Remote.Sent j f held obs q p t → j.depth + 1 ≤ 1024 →
    ∃ a, World.Execution.run (StaticRead.entry p t) (StaticRead.child p t (Remote.calldata q)) = some a ∧
      (Remote.decode a.exit = expected ∨ ShortChild j f held obs q p t a cap)

inductive Route (rate : Header → Nat) (j : State) (f : World.Frame) : Disposition σ → Flow (Result σ) → Prop where
  | done {r : Result σ} : Route rate j f (.done r) (.done r)
  | fail : Route rate j f (.denied []) .fail
  | call {q : Request} {k : Reply → Flow (Result σ)} {reply} {r : Disposition σ} (child : Services j f q reply (rate q.method))
      (halt : k .reverted = .fail) (tail : Route rate j f r (k reply)) :
      Route rate j f r (.call q k)

def Classified (rate : Header → Nat) (j : State) (f : World.Frame) (held : Bool) (Q : Remote.Postcondition σ)
    (r : Disposition σ) (o : Outcome) :=
  Disposition.matchesOutcome f.owner j Q r o ∨
    (o.pending = j ∧ o.exit = .exception ∧ o.gasLeft = 0) ∨
    (o.pending = j ∧ o.exit = .reverted [] ∧ ChildGap rate j f held o)

/-- Induction on the projected read chain, independent of the lifted
code or number of invocations. In particular an unsupported call cannot
be counted as an exception. -/
theorem Route.complete {rate : Header → Nat} (h : Route rate j f r prog) (depth : j.depth + 1 ≤ 1024)
    (actual : Remote.Handles j f held Q obs prog out) :
    ∃ o, out = some o ∧ Classified rate j f held Q r o := by
  induction h generalizing obs out with
  | done =>
    cases actual with
    | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    | returned _ state h =>
      exact ⟨_,rfl,.inl ⟨_,_,rfl,by simp [state,patch],h⟩⟩
  | fail =>
    cases actual with
    | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    | denied => exact ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩
  | call child halt _ ih =>
    cases actual with
    | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    | deep _ full => exact False.elim (Nat.not_lt.mpr depth full)
    | unsupported site fits missing =>
      obtain ⟨a,ran,_⟩ := child site fits
      rw [missing] at ran
      contradiction
    | answered site fits ran _ sub =>
      obtain ⟨a,ok,answer⟩ := child site fits
      cases Option.some.inj (ran.symm.trans ok)
      rcases answer with reply | low
      · rw [reply] at sub
        exact ih sub
      · rw [low.exit,show Remote.decode .exception = .reverted from rfl,halt] at sub
        cases sub with
        | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
        | denied => exact ⟨_,rfl,.inr (.inr ⟨rfl,rfl,_,_,_,_,_,low,rfl⟩)⟩

theorem replenish {images caller u frame} (h : Remote.Child images caller q u frame)
    (gas : Nat) : Remote.Child images caller q u {frame with gas} :=
  ⟨h.imagesEq,h.positive,h.depth,h.warm,h.target,h.direct,h.sender,h.zero,h.abi,h.static⟩

theorem queryService {catalog : List Header} {ps : Peers} {keys : Keys} {book : Books}
    {req : Request} {token : World.Address} {n : Nat}
    (ready : Ready ps keys f.owner j book) (effects : TokenPeer.Effects catalog Token.code)
    (addr : req.target = token.val) (listed : ps token) (member : req.method ∈ catalog)
    (seen : ∀ cell ∈ readCells req, keys token cell)
    (value : readValue req (book token) = some n) :
    Services j f req (.returned [n]) (queryCost req.method) := by
  intro held obs p t site fits
  have eq : t = token := Fin.ext (site.address.symm.trans addr)
  subst t
  obtain ⟨away,native,code,reach,rep⟩ := ready token listed
  have access : Token.Represents (keys token) (project (StaticRead.entry p token) token)
      (book token) := fun c h => (congrFun (site.others token away) c.slot).trans (rep c h)
  obtain ⟨a,ran,v,val,_,empty,left,ex,decoded⟩ :=
    readRuns effects member site.view site.inputs (site.child fits) native code reach access seen
  cases Option.some.inj (val.symm.trans value)
  refine ⟨a,ran,?_⟩
  split at decoded
  next low =>
    rw [ite_eq_left low] at ex
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt low)] at left
    refine .inr ⟨site,ran,Nat.lt_of_lt_of_le low (tariff_le site.inputs _),empty,ex,left,n,?_⟩
    intro gas enough
    obtain ⟨o,runAt,w,check,_,_,_,_,reply⟩ :=
      readRuns effects member site.view site.inputs (replenish (site.child fits) gas) native code reach access seen
    cases Option.some.inj (check.symm.trans value)
    refine ⟨o,runAt,reply.trans (ite_eq_right ?_)⟩
    exact Nat.not_lt.mpr (Nat.le_trans (tariff_le site.inputs _) enough)
  next => exact .inl decoded

theorem tokens {catalog : List Header} {ps : Peers} {keys : Keys} {book : Books}
    (ready : Ready ps keys f.owner j book) (effects : TokenPeer.Effects catalog Token.code)
    (path : PredictedReads catalog ps keys book r (strict prog) hs) :
    Route queryCost j f r prog := by
  induction prog generalizing hs r with
  | done => cases path; exact .done
  | fail => cases path; exact .fail
  | reason => cases path
  | call req k ih =>
    rw [strict] at path
    split at path
    next good =>
      cases path with
      | @query _ _ token n _ _ addr listed member seen value tail =>
        refine .call (reply := .returned [n]) ?_ (stop good) (ih _ tail)
        exact queryService ready effects addr listed member seen value
    next => cases path

theorem leafService {peer : ReadPeer Scope} {token : World.Address} {n : Nat}
    {scope : Scope} {req : Request} {s : DSL.State}
    (addr : req.target = token.val) (member : req.method ∈ peer.headers)
    (native : World.Calls.precompile token = false) (away : token ≠ f.owner)
    (loaded : j.ledger.code token = peer.profile.code)
    (rep : ∀ st : EVM.Storage.State, st.current = (project j token).current → peer.profile.repr scope s st)
    (read : ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
        {sender := f.owner.val, args := req.args, read := s, static := true} [] ans.1 ans.2 →
        ans.1.result = .success n) :
    Services j f req (.returned [n]) peer.profile.cap := by
  intro held obs p t site fits
  have eq : t = token := Fin.ext (site.address.symm.trans addr)
  subst t
  obtain ⟨a,ans,ran,admit,summary⟩ := peer.effects member (site.child fits)
    native loaded site.inputs scope s (rep _ (site.others token away))
  have answer := read ans admit
  refine ⟨a,ran,?_⟩
  cases summary.exactBill with
  | success bounded _ _ paid =>
    cases answer
    obtain ⟨_,need,_,bound,exec⟩ := paid
    have actual := Option.some.inj (ran.symm.trans exec)
    split at actual
    next low =>
      refine .inr ⟨site,ran,Nat.lt_of_lt_of_le low bound,summary.leaf,
        by rw [actual],by rw [actual],n,?_⟩
      intro gas enough
      obtain ⟨o,plan,runAt,allow,report⟩ := peer.effects member
        (replenish (site.child fits) gas) native loaded site.inputs scope s (rep _ (site.others token away))
      have out := report.enough enough
      rw [read plan allow,peer.output] at out
      refine ⟨o,runAt,?_⟩
      simp [Remote.decode,out,World.Exit.success,World.Calls.data,
        EVM.write_length,EVM.read_write,Nat.mod_eq_of_lt (show _ < 256^32 from bounded)]
    next =>
      cases actual
      left
      simp [Remote.decode,peer.output,World.Exit.success,World.Calls.data,
        EVM.write_length,EVM.read_write,
        Nat.mod_eq_of_lt (show _ < 256^32 from bounded)]
  | _ => contradiction

theorem leafRoute {peer : ReadPeer Scope} (depth : j.depth + 1 ≤ 1024)
    (path : peer.Predict j f r (strict prog) hs) : Route peer.rate j f r prog := by
  induction prog generalizing hs r with
  | done => cases path; exact .done
  | fail => cases path; exact .fail
  | reason => cases path
  | call req k ih =>
    rw [strict] at path
    split at path
    next good =>
      cases path with
      | @query _ _ token n scope s _ _ addr member native away loaded rep read tail =>
        refine .call (reply := .returned [n]) ?_ (stop good) (ih _ tail)
        exact leafService addr member native away loaded rep read
      | @blocked _ token _ _ _ _ addr member native away loaded rep _ disabled =>
        refine .call (reply := .reverted) ?_ (stop good) (by rw [stop good];exact .fail)
        intro held obs p t site fits
        have eq : t = token := Fin.ext (site.address.symm.trans addr)
        subst t
        have rule := peer.declined member depth native away loaded rep addr disabled
        obtain ⟨a,ran,bad⟩ := rule.refuses (site.child fits) (site.others token away)
          site.view.symm site.inputs
        exact ⟨a,ran,.inl (by simp [Remote.decode,bad])⟩
    next => cases path

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
