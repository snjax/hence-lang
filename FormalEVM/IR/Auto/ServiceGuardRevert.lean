import FormalEVM.IR.Auto.ServiceRouteRefusal
import FormalEVM.IR.Auto.ServiceRevert
import FormalEVM.IR.Auto.ServiceVisit
import FormalEVM.IR.Auto.ServiceAttempt

/-! Invert a verified entry path without a witness indicating which failure
    occurred. Success of the prefix means all continuations visit one point. -/
namespace FormalEVM.IR.Auto.ServiceRouteRefusal
open World World.Execution Market Exchange ServiceReplay
open DSL.Service (Program Answer)
open ServiceRouteSource (answers history sameFactory)
open ServiceRoutes (Hop address)
open DSL.Exchange.Full
set_option maxRecDepth 18000
set_option maxHeartbeats 550000

variable {prog : Program} {r : Hop} {j : State} {f : World.Frame} {o : Outcome}
  {bs : EVM.Bytes} {p b : Process} {token peer to factory asset : Address}
  {code : EVM.Bytes} {reject find gas g fee : Nat} {path : ServiceRoutes.EntryPath r code reject find}
  {k : ServiceRoutes.Continue} {post : Process → Address → Address → Prop}

/-- Recover a failed source transition and its exact attempted prefix,
    with no hypothesis identifying the failed child or its exit. -/
def Reverted (prog : Program) (r : Hop) (j : State) (f : World.Frame) (token : Address)
    (o : Outcome) (bs : EVM.Bytes) : Prop :=
  bs = [] ∧ o.pending = j ∧
    ∀ s, sameFactory j f r s → DSL.Ambient.Clean s → DSL.Exchange.Valid s →
      DSL.Exchange.token s = token.val →
      ∃ rs tr, ServiceAttempt.Trace f.owner rs tr o.observed ∧
        Stopped prog (snapshot (start j f)) (fun suffix => rs ++ suffix) tr s

theorem answers_append (r : Hop) (n : Nat) (xs ys : List Answer) :
    answers r n (xs ++ ys) = answers r n xs ++ ys := by
  cases h : r.lookup <;> simp [answers,h]

theorem Stopped.existsPrefix {pool os} {s : DSL.State} {d : Snapshot} {rs : List Answer} {tr : Liquidity.Trace}
    (failed : Stopped prog d (fun more => answers r peer.val (rs ++ more)) tr s)
    (trace : ServiceAttempt.Trace pool (answers r peer.val rs) tr os) :
    ∃ pre tr, ServiceAttempt.Trace pool pre tr os ∧ Stopped prog d (fun more => pre ++ more) tr s := by
  exact ⟨answers r peer.val rs,tr,trace,by simpa only [answers_append] using failed⟩

theorem ReadReceipt.reverted {prior ex launched}
    (h : ReadReceipt j f prog r p b token peer prior ex launched fee)
    (declined : launched = false → prior = none ∧ ex = .refused)
    (snap : snapshot p = snapshot (start j f))
    (ran : run j f = some o) (stop : o.exit = .reverted bs) :
    Reverted prog r j f token o bs := by
  obtain ⟨_,run',out,_,_,post⟩ := h
  obtain ⟨empty,restore,_⟩ := Revert.rejected (out.trans (run'.symm.trans ran)) stop
  refine ⟨empty,restore,?_⟩
  intro s slot clean valid coin
  rw [←snap]
  obtain ⟨trace,failed⟩ := post s slot
  refine Stopped.existsPrefix (failed coin clean valid) ?_
  cases Option.some.inj (run'.symm.trans ran)
  cases launched
  · obtain ⟨rfl,rfl⟩ := declined rfl
    obtain ⟨_,reads⟩ := trace
    rw [←List.nil_append (ServiceFirstRead.replies .refused none),answers_append]
    have last := ServiceAttempt.Last.suffix (pool:=f.owner) (base:=o.observed)
      (ServiceAttempt.Last.declined (req:=ServiceFirstRead.request p token peer r.exact)) reads
    cases side : r.exact <;> rw [side] at last <;> exact last
  exact .reads trace

theorem LookupReceipt.reverted {ex launched}
    (h : LookupReceipt j f prog r b factory asset ex launched)
    (declined : launched = false → ex = .refused)
    (ran : run j f = some o) (stop : o.exit = .reverted bs) :
    Reverted prog r j f token o bs := by
  obtain ⟨_,run',out,_,_,trace,post⟩ := h
  obtain ⟨empty,restore,_⟩ := Revert.rejected (out.trans (run'.symm.trans ran)) stop
  refine ⟨empty,restore,?_⟩
  intro s slot clean valid _
  refine ⟨[Factory.reply ex],_,?_,post s slot clean valid⟩
  cases Option.some.inj (run'.symm.trans ran)
  cases launched
  · have eq := declined rfl
    rw [eq,show _ = [] from trace]
    exact .stop .nil (.nil []) (.declined (req:=Factory.request factory asset))
  exact .reads trace

theorem Denial.reverted (h : Denial path j f prog b peer to post)
    (ran : run j f = some o) (stop : o.exit = .reverted bs)
    (eq : path.guarded j k to b peer = some o) :
    Reverted prog r j f token o bs ∨
      ∃ p x y, Visits (fun c => path.guarded j c to b peer) p x y ∧ post p x y := by
  simp only [Denial] at h
  split at h
  next passed =>
    simp only [ServiceRoutes.EntryPath.guarded,ite_eq_left passed] at eq
    obtain ⟨fuel,_⟩ := Revert.low eq stop
    refine .inr ⟨_,_,_,?_,h (Nat.le_of_not_lt fuel)⟩
    intro c
    simp only [ServiceRoutes.EntryPath.guarded,ite_eq_left passed,Market.Exact.low,ite_eq_right fuel]
  next =>
    obtain ⟨_,run',out,_,_,post⟩ := h
    obtain ⟨empty,restore,_⟩ := Revert.rejected (out.trans (run'.symm.trans ran)) stop
    refine .inl ⟨empty,restore,?_⟩
    intro s slot clean valid _
    cases Option.some.inj (run'.symm.trans ran)
    exact Stopped.existsPrefix (r:=r) (peer:=peer) (rs:=[]) ((post s slot).2 clean valid)
      (.reads (post s slot).1)

theorem Guarded.reverted (h : Guarded path j f prog factory gas post g)
    (ran : run j f = some o) (stop : o.exit = .reverted bs)
    (eq : path.outcome j (atEntry j f g r.reader.finish (r.stack (snapshot (start j f)))) gas factory k = some o) :
    Reverted prog r j f token o bs ∨
      ∃ p x y, Visits (path.outcome j (atEntry j f g r.reader.finish
        (r.stack (snapshot (start j f)))) gas factory) p x y ∧ post p x y := by
  let d := snapshot (start j f)
  let p := atEntry j f g r.reader.finish (r.stack d)
  let b := r.arrival find p
  let asset := address (r.target d)
  let to := address (r.recipient d)
  have cut {t : Process} {x : Address} (denied : Denial path j f prog t x to post)
      (link : ∀ c, path.outcome j p gas factory c = path.guarded j c to t x) :
      Reverted prog r j f token o bs ∨
        ∃ a u v, Visits (path.outcome j p gas factory) a u v ∧ post a u v := by
    rcases denied.reverted (token:=token) ran stop ((link k).symm.trans eq) with bad | ⟨a,u,v,visit,ok⟩
    · exact .inl bad
    exact .inr ⟨a,u,v,fun c => (link c).trans (visit c),ok⟩
  obtain ⟨write,begin⟩ := Revert.low eq stop
  obtain ⟨fuel,step⟩ := Revert.low begin stop
  have guarded := h (Nat.le_of_not_lt fuel)
  split at guarded
  next lookup =>
    rw [ite_eq_left lookup] at step
    change ServiceFind.search j b gas factory asset r.resume [to.val]
      (fun t x => path.guarded j k to t (address x)) = some o at step
    obtain ⟨cost,found⟩ := Revert.low step stop
    obtain ⟨access,rest⟩ := Revert.low found stop
    have guard := guarded (Nat.le_of_not_lt cost) (Nat.le_of_not_lt access)
    split at guard
    next deep => exact .inl (guard.reverted (fun _ => rfl) ran stop)
    next depth =>
      obtain ⟨a,child,decoded⟩ := Option.bind_eq_some_iff.mp ((ite_eq_right depth).symm.trans rest)
      have after := guard a child
      dsimp only at after decoded
      split at after
      next bad => exact .inl (after.reverted (by simp) ran stop)
      next n word =>
        rw [word] at decoded
        obtain ⟨budget,_⟩ := Revert.low decoded stop
        refine cut (after (Nat.le_of_not_lt budget)) ?_
        intro c
        refine (ite_eq_right write).trans ((ite_eq_right fuel).trans ((ite_eq_left lookup).trans ?_))
        refine (ite_eq_right cost).trans ((ite_eq_right access).trans ((ite_eq_right depth).trans ?_))
        change (run (StaticRead.entry (Find.readyAt gas b asset r.resume [to.val]) factory)
          (StaticRead.child (Find.readyAt gas b asset r.resume [to.val]) factory (Factory.query asset))).bind _ = _
        simp only [child,Option.bind_some,word]
        exact ite_eq_right budget
  next direct =>
    exact cut guarded fun _ => (ite_eq_right write).trans ((ite_eq_right fuel).trans (ite_eq_right direct))

end FormalEVM.IR.Auto.ServiceRouteRefusal
