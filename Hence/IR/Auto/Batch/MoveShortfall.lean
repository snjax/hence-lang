import Hence.IR.Auto.Batch.ReadShortfall
import Hence.IR.Auto.Remote.Sequence.Fault

/-! Classify a variable sequence of STATICCALLs and zero-value CALLs
at the actual EIP-150 grants. The owner and the frame entry stay fixed,
while peer state advances after each acknowledged write. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open World.Execution DSL.Fixed FrameProof
open Remote.Sequence (Kind)
attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 250000
set_option maxRecDepth 16000

variable {σ Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer}
  {j entry : State} {f : World.Frame} {q : Request} {obs : List Observation}
  {p : Process} {t : World.Address} {a : Outcome} {k : Kind}
  {out : Option Outcome} {r : Disposition σ} {Q : Remote.Postcondition σ}
  {book : Books} {s : DSL.State} {prog : Flow (Result σ)} {hs : List Header}

/-- A path with an error handler needs a different rule. Mark a reached
unsupported continuation out of band, preserving ordinary error payloads. -/
def checked : Flow (Result σ) → Flow (Result (Option σ))
  | .done x => .done ⟨some x.state,x.values,x.logs⟩
  | .fail => .fail
  | .reason msg => .reason msg
  | .call req cont =>
      if ReadForecast.stops (cont .reverted) then .call req fun a => checked (cont a)
      else .done ⟨none,[],[]⟩

def result : Disposition (Option σ) → Option (Disposition σ)
  | .done ⟨none,_,_⟩ => none
  | .done ⟨some x,vs,ls⟩ => some (.done ⟨x,vs,ls⟩)
  | .denied raw => some (.denied raw)

/-- The original child journal and every frame field other than gas are
fixed. A call that still fails with the certified budget cannot be called
a shortfall. -/
structure ShortChild (p : Process) (t : World.Address) (q : Request) (k : Kind)
    (a : Outcome) (cap : Nat) : Prop where
  low : (k.child p t q).gas < cap
  empty : a.observed = []
  exit : a.exit = .exception
  left : a.gasLeft = 0
  retry : ∃ n, ∀ gas, cap ≤ gas → ∃ o, World.Execution.run (k.entry p t)
    {k.child p t q with gas} = some o ∧ k.reply o.exit = .returned [n]

def ChildGap (f : World.Frame) (o : Outcome) :=
  ∃ j obs q p t k a cap, Remote.Sequence.Sent j f obs q p t k ∧
    World.Execution.run (k.entry p t) (k.child p t q) = some a ∧
    ShortChild p t q k a cap ∧ o.observed = obs ++ k.visits p t q a

def Services (j : State) (f : World.Frame) (q : Request) (reply : Reply) (P : State → Prop) :=
  ∀ ⦃obs p t k⦄, Remote.Sequence.Sent j f obs q p t k → j.depth + 1 ≤ 1024 →
    ∃ a, World.Execution.run (k.entry p t) (k.child p t q) = some a ∧
      ((k.reply a.exit = reply ∧ P (k.after j f a)) ∨ ∃ cap, ShortChild p t q k a cap)

inductive Route (f : World.Frame) : State → Disposition σ → Flow (Result σ) → Prop where
  | done {j : State} {x : Result σ} : Route f j (.done x) (.done x)
  | fail {j : State} : Route f j (.denied []) .fail
  | reason {j : State} {msg : Reason} : Route f j (.denied msg.encode) (.reason msg)
  | call {j : State} {q : Request} {cont : Reply → Flow (Result σ)} {reply P} {r : Disposition σ}
      (child : Services j f q reply P) (halt : cont .reverted = .fail)
      (tail : ∀ u, P u → u.depth + 1 ≤ 1024 → Route f u r (cont reply)) : Route f j r (.call q cont)

def Classified (entry : State) (f : World.Frame) (Q : Remote.Postcondition σ)
    (r : Disposition σ) (o : Outcome) :=
  Disposition.matchesOutcome f.owner entry Q r o ∨
    (o.pending = entry ∧ o.exit = .exception ∧ o.gasLeft = 0) ∨
    (o.pending = entry ∧ o.exit = .reverted [] ∧ ChildGap f o)

theorem Route.complete (h : Route f j r prog) (depth : j.depth + 1 ≤ 1024)
    (actual : Remote.Sequence.Handles entry f Q j obs prog out) :
    ∃ o, out = some o ∧ Classified entry f Q r o := by
  induction h generalizing obs out with
  | done =>
    cases actual with
    | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    | returned _ state _ h => exact ⟨_,rfl,.inl ⟨_,_,rfl,by simp [state,patch],h⟩⟩
  | fail | reason =>
    cases actual with
    | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    | _ => exact ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩
  | call child halt _ ih =>
    cases actual with
    | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    | deep _ full => exact False.elim (Nat.not_lt.mpr depth full)
    | unsupported site fits missing =>
      obtain ⟨a,ran,_⟩ := child site fits
      rw [missing] at ran
      contradiction
    | @answered j obs req resume p t kind a out site fits ran _ sub =>
      obtain ⟨a',ok,answer⟩ := child site fits
      cases Option.some.inj (ran.symm.trans ok)
      rcases answer with ⟨reply,post⟩ | ⟨cap,low⟩
      · rw [reply] at sub
        exact ih _ post (by cases kind <;> exact fits) (by cases kind <;> exact fits) sub
      · rw [low.exit,show kind.reply .exception = .reverted by cases kind <;> rfl,halt] at sub
        cases sub with
        | exhausted => exact ⟨_,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
        | denied => exact ⟨_,rfl,.inr (.inr ⟨rfl,rfl,_,_,_,_,_,_,_,_,site,ran,low,rfl⟩)⟩

private theorem mutableCall {mode} (site : Remote.Sequence.Sent j f obs q p t (.move mode)) :
    q.method.view = false ∧ q.method.accepts q.args = true := by
  obtain ⟨_,_,_,_,_,_,call⟩ := site.site
  have abi := call.typed
  simp only [Remote.Token.valid,Bool.and_eq_true,Bool.not_eq_true'] at abi
  exact ⟨abi.1.1.1.1,abi.1.1.2⟩

private theorem reads {n cap} (isView : q.method.view = true)
    (service : ReadForecast.Services j f q (.returned [n]) cap) :
    Services j f q (.returned [n]) (· = j) := by
  intro obs p t k site depth
  cases k with
  | move mode => exact Bool.false_ne_true ((mutableCall site).1.symm.trans isView) |>.elim
  | read =>
    obtain ⟨_,_,_,_,pt,_⟩ := site.before
    obtain ⟨abi,paid,call⟩ := site.site
    have read : Remote.Sent j f true obs q p t := by
      refine ⟨isView,abi.2.1,abi.2.2.1,site.address,pt.owner,pt.depth,by rw [pt.ledger];rfl,
        site.seen,paid,call,by rw [←pt.owner]; exact site.locked,?_,?_⟩
      all_goals intro x hx; rw [pt.ledger]; simp [patch,Remote.base,writeTransient,hx]
    obtain ⟨a,ran,res⟩ := service read depth
    exact ⟨a,ran,res.imp (fun ok => ⟨ok,rfl⟩)
      (fun h => ⟨cap,h.low,h.empty,h.exit,h.left,h.retry⟩)⟩

private theorem declined (write : f.readOnly = false) (rule : Declined j f q t) :
    Services j f q .reverted (fun _ => True) := by
  intro obs p dest k site depth
  have eq : dest = t := Fin.ext (site.address.symm.trans rule.address)
  subst dest
  obtain ⟨_,_,_,_,pt,_⟩ := site.before
  have same : (project (k.entry p t) t).current = (project j t).current := by
    cases k <;> change p.journal.ledger.state.current t = _ <;> rw [pt.ledger] <;>
      simp [patch,Remote.base,writeTransient,rule.other,project]
  have valid : (k.child p t q).readOnly = q.method.view ∧ q.method.accepts q.args = true := by
    cases k with
    | read => exact ⟨site.site.1.1.symm,site.site.1.2.1⟩
    | move =>
      have abi := mutableCall site
      exact ⟨by change p.env.readOnly = _;rw [pt.env];exact write.trans abi.1.symm,abi.2⟩
  obtain ⟨a,ran,bad⟩ := rule.refuses (site.child depth) same valid.1 valid.2
  exact ⟨a,ran,.inl ⟨by cases k <;> simp [Kind.reply,Remote.decode,Remote.Token.decode,bad],trivial⟩⟩

private theorem truth {mode} : (Kind.move mode).reply (.returned (EVM.write 32 1)) = .returned [1] := by
  change Remote.Token.decode _ = _
  decide +kernel

private theorem leafChanges {post}
    (initial : mix.Ready f.owner j book s) (write : f.readOnly = false)
    (addr : q.target = mix.asset.val) (mutable : q.method.view = false)
    (called : q.method ∈ peer.headers) (change : peer.Change f.owner s q post) :
    Services j f q (.returned [1]) (fun u => mix.Ready f.owner u book post) := by
  intro obs p t k site depth
  have eq : t = mix.asset := Fin.ext (site.address.symm.trans addr)
  subst t
  cases k with
  | read => exact Bool.false_ne_true (mutable.symm.trans site.site.1.1) |>.elim
  | move mode =>
    obtain ⟨_,_,_,_,pt,_⟩ := site.before
    have frame := site.child depth
    have before : peer.profile.repr mix.scope s (project (AbiCall.entry p mix.asset) mix.asset) := by
      apply mix.stable _ _ _ initial.rep
      change p.journal.ledger.state.current mix.asset = _
      rw [pt.ledger]
      simp [patch,Remote.base,writeTransient,initial.other,project]
    have ro : ((Kind.move mode).child p mix.asset q).readOnly = false := by
      change p.env.readOnly = false
      rw [pt.env];exact write
    have valid := (mutableCall site).2
    obtain ⟨a,ans,ran,admit,summary⟩ :=
      peer.effects called frame initial.native initial.loaded valid mix.scope s before
    rw [ro] at admit
    obtain ⟨ansEq,after⟩ := change ans admit
    refine ⟨a,ran,?_⟩
    cases summary.exactBill with
    | success _ _ _ paid =>
      cases ansEq
      obtain ⟨_,need,_,bound,exec⟩ := paid
      have actual := Option.some.inj (ran.symm.trans exec)
      split at actual
      next low =>
        refine .inr ⟨peer.profile.cap,Nat.lt_of_lt_of_le low bound,summary.leaf,
          by rw [actual],by rw [actual],1,?_⟩
        intro gas enough
        obtain ⟨o,plan,runAt,allow,report⟩ :=
          peer.effects called (ReadForecast.replenish frame gas)
            initial.native initial.loaded valid mix.scope s before
        have out := report.enough enough
        dsimp only at allow
        rw [ro] at allow
        rw [(change plan allow).1,peer.output] at out
        exact ⟨o,runAt,by rw [out];exact truth⟩
      next =>
        have advance := preserved (target:=mix.asset) pt mode summary.isolated
        have rep := summary.post
        rw [actual,after] at rep
        refine .inl ⟨by rw [actual,peer.output];exact truth,?_,initial.apart,initial.other,initial.native,
          by rw [advance.code];exact initial.loaded,?_⟩
        · intro x mem
          obtain ⟨away,native,code,reach,rep⟩ := initial.coins x mem
          refine ⟨away,native,by rw [advance.code];exact code,reach,?_⟩
          intro c h
          unfold Token.Cell.Matches
          rw [advance.other x away (fun eq => initial.apart (eq ▸ mem))]
          exact rep c h
        · rw [actual]
          exact mix.stable _ _ _ rep rfl
    | _ => contradiction

private theorem transfers {target m post}
    (initial : mix.Ready f.owner j book s) (write : f.readOnly = false)
    (nz : f.owner.val ≠ 0) (step : Planned mix.peers mix.keys f.owner book q target m post) :
    Services j f q (.returned [1]) (fun u => mix.Ready f.owner u (put book target post) s) := by
  intro obs p t k site depth
  have eq : t = target := Fin.ext (site.address.symm.trans step.address)
  subst t
  cases k with
  | read => exact Bool.false_ne_true (step.toAddressed.mutable.symm.trans site.site.1.1) |>.elim
  | move mode =>
    obtain ⟨_,_,_,_,pt,_⟩ := site.before
    have before : Ready mix.peers mix.keys f.owner (AbiCall.entry p target) book :=
      initial.coins.reframe (base:=Remote.base j f true) rfl rfl pt.ledger
    obtain ⟨_,native,image,reach,rep⟩ := before target step.listed
    let frame := AbiCall.child p target (Remote.calldata q)
    let u := AbiCall.entry p target
    have known : m ∈ TokenPeer.entries := by rcases step.method with rfl|rfl <;> decide
    obtain ⟨dec,args⟩ := TokenPeer.decode known step.tag (site.child depth) (mutableCall site).2
    have eq : frame.sender = f.owner := pt.owner
    have ro : frame.readOnly = false := by change p.env.readOnly = _;rw [pt.env];exact write
    change Token.arguments m (World.Pure.input frame) = q.args at args
    have sender : (World.Execution.context u frame).caller = f.owner.val := congrArg Fin.val eq
    have cfg : Token.External.Configured (mix.keys target) (book target) u frame :=
      ⟨native,by change u.ledger.code target = _ at image; change Token.External.Profile (u.ledger.code target)
                 rw [image];exact Token.External.standard,
       reach,rep,fun _ other => Token.unambiguous dec other ▸ step.scope _ _ args sender⟩
    have enabled : Eligible m frame.sender (Token.arguments m (World.Pure.input frame)) (book target) := by
      rw [eq,args]
      obtain ⟨effects,spec⟩ := step.step
      exact ⟨effects,post,spec⟩
    have nonzero : frame.sender.val ≠ 0 := by rw [eq];exact nz
    obtain ⟨a,ran,summary,res⟩ := moveChildResult cfg step.method dec nonzero ro enabled
    refine ⟨a,ran,?_⟩
    rcases res with ⟨paid,_⟩|⟨low,ex,left⟩
    · obtain ⟨effects,expected⟩ := step.step
      have intended : Token.Admits m (World.Pure.input frame) (World.Execution.context u frame) (book target)
          ⟨.success 1,effects⟩ post := by
        rw [Token.Admits,args,sender,show (World.Execution.context u frame).static = false from ro]
        exact expected
      obtain ⟨ev,next,unique,reachable,after,logs⟩ := paid.transition
      have same := ((unique _ _).mp intended).2
      subst next
      have other := preserved (target:=target) pt mode summary.isolated
      have distinct : mix.asset ≠ target := fun eq => initial.apart (eq.symm ▸ step.listed)
      exact .inl ⟨by rw [paid.data];exact truth,
        Ready.after (p:=p) (mode:=mode) (req:=q) (m:=m) before
          ⟨step.tag,ran,dec,args,reach,rep,step.scope _ _ args sender,summary,
            paid,reachable,after,ev,unique,logs⟩,
        initial.apart,initial.other,initial.native,other.code ▸ initial.loaded,
        mix.stable _ _ _ initial.rep (other.other _ initial.other distinct)⟩
    · refine .inr ⟨Token.MaxGas.reserve,low,summary.leaf,ex,left,1,?_⟩
      intro gas enough
      have funded : Token.External.Configured (mix.keys target) (book target) u {frame with gas} :=
        ⟨cfg.native,cfg.installed,cfg.valid,cfg.rep,cfg.covers⟩
      obtain ⟨o,runAt,_,success,_⟩ := moveChild funded step.method dec nonzero ro enabled enough
      exact ⟨o,runAt,by rw [success.data];exact truth⟩

/-- Compile the branch-sensitive forecast to one reusable all-grant rule.
Reads leave the anchor alone. Successful writes update exactly the affected
book. A known denial has no successor that can reach another call. -/
theorem route {answer : Disposition (Option σ)}
    (initial : mix.Ready f.owner j book s) (write : f.readOnly = false)
    (nz : f.owner.val ≠ 0) (depth : j.depth + 1 ≤ 1024)
    (path : mix.Predict f.owner answer book s (checked prog) hs)
    (target : result answer = some r) : Route f j r prog := by
  induction prog generalizing hs j book s answer with
  | done => cases path; cases target; exact .done
  | fail => cases path; cases target; exact .fail
  | reason => cases path; cases target; exact .reason
  | call req cont ih =>
    rw [checked] at path
    split at path
    next good =>
      have halt : cont .reverted = .fail := by
        cases e : cont .reverted <;> rw [e] at good <;> first | rfl | contradiction
      cases path with
      | query addr listed isView supported seen read tail =>
        refine .call (reads isView (ReadForecast.queryService initial.coins
          (TokenPeer.effects supported) addr listed (by simp) seen read)) halt ?_
        intro _ e _
        subst_vars
        exact ih _ initial depth tail target
      | send step tail =>
        refine .call (transfers initial write nz step) halt ?_
        intro _ after stamp
        exact ih _ after stamp tail target
      | leafQuery addr isView called read tail =>
        refine .call (reads isView (ReadForecast.leafService addr called initial.native initial.other
          initial.loaded (mix.stable _ _ · initial.rep) read)) halt ?_
        intro _ e _
        subst_vars
        exact ih _ initial depth tail target
      | leafMove addr mutable called change tail =>
        refine .call (leafChanges initial write addr mutable called change) halt ?_
        intro _ after stamp
        exact ih _ after stamp tail target
      | blocked step disabled =>
        cases target
        refine .call (declined write (step.declined disabled initial.coins depth)) halt ?_
        intro _ _ _
        rw [halt];exact .fail
      | leafBlocked addr called disabled =>
        cases target
        refine .call (declined write (peer.declined called depth initial.native initial.other initial.loaded
          (mix.stable _ _ · initial.rep) addr disabled)) halt ?_
        intro _ _ _
        rw [halt];exact .fail
    next => cases path; contradiction

end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
