import Hence.IR.Auto.MigrationProxy

/- Ordinary calls in either proxy epoch use the certified Auto runtime.
   Keep the child's DSL result even if the parent runs out of gas after
   the return and discards the child journal. -/
namespace Hence.IR.Auto.Migration
open World World.Execution Proof.Account
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
attribute [local irreducible] run eval drive

variable {a : DSL.Contract} {l : Layout} {j : State} {f : Frame} {o : Outcome}
  {d : Proxy.Recode.Image} {rt : EVM.Bytes} {v : Bool}

private theorem words (xs : List Nat) : (xs.flatMap (EVM.write 32)).length = 32*xs.length := by
  induction xs <;> simp_all [Nat.mul_add, Nat.add_comm]

theorem boundedPayload {name ty} {args : List Nat}
    (h : Isolated a l) (mem : (⟨name,ty⟩ : DSL.ErrorDef) ∈ a.errors)
    (arity : ty.length = args.length) : (payload ⟨name,ty⟩ args).length ≤ 100 := by
  have len : args.length ≤ 3 := by rw [← arity]; exact h.errors _ mem
  simp only [payload,List.length_append,EVM.write_length,words]
  omega

/-- Typed errors are the largest possible replies on the scalar path. -/
theorem fits {d : Proxy.Config} (h : Isolated a l)
    (wide : ∀ e ∈ a.errors, d.wide = true) (out : Explains a l j f o) :
    (Calls.data o.exit).length ≤ d.width ∧
      (o.exit.success = false → d.wide = false → Calls.data o.exit = []) := by
  rcases out with ⟨e,_⟩|⟨_,e⟩|⟨m,_,_,r,_,_,_,_,reply⟩
  · rw [e]; exact ⟨Nat.zero_le _,fun _ _ => rfl⟩
  · rw [e]; exact ⟨Nat.zero_le _,fun _ _ => rfl⟩
  cases r with
  | success n =>
    rw [reply.1]
    refine ⟨?_, fun bad => Bool.noConfusion bad⟩
    simp only [Calls.data,response]
    split <;> simp [d.width_ge]
  | failure err =>
    cases err with
    | empty => rw [reply]; exact ⟨Nat.zero_le _,fun _ _ => rfl⟩
    | staticViolation => rw [reply.2.1]; exact ⟨Nat.zero_le _,fun _ _ => rfl⟩
    | typed name args =>
      obtain ⟨ty,mem,arity,e⟩ := reply
      rw [e,Proxy.Config.width,ite_eq_left (wide _ mem)]
      exact ⟨boundedPayload h mem arity,fun _ eq => Bool.noConfusion ((wide _ mem).symm.trans eq)⟩

theorem bounded (h : Isolated a l) (out : Explains a l j f o) : (Calls.data o.exit).length ≤ 100 :=
  (fits (d := ⟨0,0,0,true⟩) h (fun _ _ => rfl) out).1

def Typed (a : DSL.Contract) (l : Layout) (v : Bool) (s : EVM.Storage.State) :=
  Good a l s ∧ s.current Proxy.tag = v.toNat ∧ ∀ k, k ≠ Proxy.tag → ¬ Allocated l k → s.current k = 0

theorem initial {s : EVM.Storage.State} (h : Isolated a l) :
    Typed a l false s ↔ Ready a l s := by
  refine ⟨fun init => ⟨init.1,?_⟩,fun ready => ⟨ready.1,ready.2 _ h.outside,fun k _ => ready.2 k⟩⟩
  intro k free
  by_cases eq : k = Proxy.tag
  · subst k; exact init.2.1
  · exact init.2.2 k eq free

theorem repeated (h : WorldReady a l d.runtime j f)
    (active : Typed a l true (project j f.owner))
    (hit : EVM.read 4 f.data = Proxy.selector) :
    Gate.Tariff j f 2195 true [] (project j f.owner) :=
  denied h hit fun x => Nat.one_ne_zero (active.2.1.symm.trans x.2.2)

private theorem reset {s t : EVM.Storage.State} (h : Good a l s)
    (stable : Durable l) (same : t.current = s.current) : Good a l t := by
  refine ⟨?_,?_⟩
  · unfold EVM.Storage.State.Valid
    rw [same]
    exact h.1
  · rw [stable.same same]; exact h.2

private theorem ready {child : Frame} {entry : State} {target : Address}
    (ordinary : Calls.precompile target = false) (installed : j.ledger.code target = rt)
    (orig : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus)
    (h : Good a l (project j f.owner)) (stable : Durable l)
    (owner : child.owner = f.owner) (atCode : child.codeAt = target)
    (code : entry.ledger.code = j.ledger.code)
    (original : entry.ledger.state.original = j.ledger.state.original)
    (current : (project entry f.owner).current = (project j f.owner).current) :
    WorldReady a l rt entry child := by
  constructor
  · rw [atCode]; exact ordinary
  · rw [code,atCode]; exact installed
  · rw [original,owner]; exact orig
  · rw [owner]; exact reset h stable current

/-- Forwarding depends on the protected storage predicate, the reply size
    and the child's postcondition. The proxy can discard a successful child
    when returning would exceed its own budget. -/
theorem routeWith {d : Proxy.Config} {P : EVM.Storage.State → Prop} {Q : State → Frame → Outcome → Prop}
    (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (h : P (project j f.owner)) (good : Good a l (project j f.owner))
    (version : (project j f.owner).current Proxy.tag = v.toNat)
    (impl : j.ledger.code (if v then d.second else d.first) = rt)
    (normal : Calls.precompile (if v then d.second else d.first) = false)
    (orig : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus)
    (stable : Durable l)
    (step : ∀ i g, WorldReady a l rt i g → g.owner = f.owner →
      (project i f.owner).current = (project j f.owner).current →
      ∃ o, run i g = some o ∧
        (Calls.data o.exit).length ≤ d.width ∧ P (project o.pending f.owner) ∧ Q i g o) :
    ∃ r, ProxyJournal.route d j f = some r ∧
      P (project (r.result d j f).pending f.owner) ∧
      WorldReady a l rt (Proxy.ticket d j f).entry (Proxy.child d j f) ∧
      (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current ∧
      state l (project (Proxy.ticket d j f).entry f.owner) = state l (project j f.owner) ∧
      ∀ o, r = .delegated o → Q (Proxy.ticket d j f).entry (Proxy.child d j f) o := by
  have selected : (Proxy.message d j f).target = if v then d.second else d.first := by
    change Fin.ofNat _ (d.word ((project j f.owner).current Proxy.tag)) = _
    rw [version,d.link]
  have current : (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current := by
    change (project (patch j f.owner (Proxy.localState j f)) f.owner).current = _
    rw [project_patch]
    rfl
  have sameC : (Proxy.ticket d j f).entry.ledger.code = j.ledger.code := rfl
  have sameO : (Proxy.ticket d j f).entry.ledger.state.original = j.ledger.state.original := rfl
  have ord : Calls.precompile (Proxy.message d j f).target = false :=
    (congrArg Calls.precompile selected).trans normal
  have installed : j.ledger.code (Proxy.message d j f).target = rt :=
    (congrArg j.ledger.code selected).trans impl
  -- Unfold the child record directly. Reducing the gas expression or
  -- comparing target addresses by normalization is needlessly expensive.
  have own : (Proxy.child d j f).owner = f.owner := by unfold Proxy.child; rfl
  have atC : (Proxy.child d j f).codeAt = (Proxy.message d j f).target := by unfold Proxy.child; rfl
  have child := ready (a := a) (l := l) (rt := rt) (j := j) (f := f)
    (target := (Proxy.message d j f).target)
    (child := Proxy.child d j f) (entry := (Proxy.ticket d j f).entry)
    ord installed orig good stable own atC sameC sameO current
  obtain ⟨o,exec,fit,after,proof⟩ := step _ _ child own current
  suffices path : ∃ r, ProxyJournal.route d j f = some r ∧
      P (project (r.result d j f).pending f.owner) by
    obtain ⟨r,route,done⟩ := path
    refine ⟨r,route,done,child,current,stable.same current,?_⟩
    rintro result rfl
    have eq : some result = some o := (ProxyJournal.entered route).2.1.symm.trans exec
    exact (Option.some.inj eq).symm ▸ proof
  unfold ProxyJournal.route
  rw [ite_eq_right miss]
  split
  · exact ⟨.short,rfl,h⟩
  split
  · refine ⟨.deep,rfl,?_⟩
    simp only [ProxyJournal.Route.result,Proxy.denied]
    split <;> exact h
  rw [exec]
  change ∃ r, (if (Calls.data o.exit).length ≤ d.width then some (ProxyJournal.Route.delegated o) else none) = some r ∧ _
  rw [ite_eq_left fit]
  refine ⟨.delegated o,rfl,?_⟩
  unfold ProxyJournal.Route.result ProxyJournal.relay
  dsimp only
  split
  next ok =>
    unfold Proxy.accepted
    split
    · exact h
    · change P (project (o.finish (Proxy.paused d j f).journal) f.owner)
      rw [World.Attempt.finish,ite_eq_left ok]
      exact after
  next =>
    unfold Proxy.denied
    split <;> exact h

theorem ordinaryWith {P : EVM.Storage.State → Prop} {Q : State → Frame → Outcome → Prop}
    (proxy : j.ledger.code f.codeAt = d.runtime) (native : Calls.precompile f.codeAt = false)
    (wide : d.wide = true) (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (h : P (project j f.owner)) (good : Good a l (project j f.owner))
    (version : (project j f.owner).current Proxy.tag = v.toNat)
    (impl : j.ledger.code (if v then d.second else d.first) = rt)
    (normal : Calls.precompile (if v then d.second else d.first) = false)
    (orig : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus)
    (stable : Durable l)
    (step : ∀ i g, WorldReady a l rt i g → g.owner = f.owner →
      (project i f.owner).current = (project j f.owner).current →
      ∃ o, run i g = some o ∧
        (Calls.data o.exit).length ≤ 100 ∧ P (project o.pending f.owner) ∧ Q i g o) :
    ∃ r, ProxyJournal.route d j f = some r ∧ run j f = some (r.result d j f) ∧
      P (project (r.result d j f).pending f.owner) ∧
      WorldReady a l rt (Proxy.ticket d j f).entry (Proxy.child d j f) ∧
      (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current ∧
      state l (project (Proxy.ticket d j f).entry f.owner) = state l (project j f.owner) ∧
      ∀ o, r = .delegated o → Q (Proxy.ticket d j f).entry (Proxy.child d j f) o := by
  obtain ⟨r,route,post⟩ := routeWith (d := d.toConfig) (j := j) (f := f)
    (P := P) (Q := Q) (a := a) (l := l) (rt := rt) (v := v)
    miss h good version impl normal orig stable (by
      unfold Proxy.Config.width
      rw [ite_eq_left wide]
      exact step)
  exact ⟨r,route,Proxy.Recode.runs (d := d) proxy native miss route,post⟩

/-- The proxy may exhaust its budget before, inside, or after the delegate.
    The version and the current layout remain valid on all outcomes. -/
theorem route {d : Proxy.Config}
    (wide : ∀ e ∈ a.errors, d.wide = true) (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (h : Typed a l v (project j f.owner))
    (impl : j.ledger.code (if v then d.second else d.first) = rt)
    (normal : Calls.precompile (if v then d.second else d.first) = false)
    (orig : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus)
    (iso : Isolated a l) (stable : Durable l) (cert : Runtime a l rt) :
    ∃ r, ProxyJournal.route d j f = some r ∧
      Typed a l v (project (r.result d j f).pending f.owner) ∧
      WorldReady a l rt (Proxy.ticket d j f).entry (Proxy.child d j f) ∧
      (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current ∧
      state l (project (Proxy.ticket d j f).entry f.owner) = state l (project j f.owner) ∧
      ∀ o, r = .delegated o → Explains a l (Proxy.ticket d j f).entry (Proxy.child d j f) o := by
  refine routeWith (d := d) (j := j) (f := f) (a := a) (l := l) (rt := rt) (v := v)
    (P := Typed a l v) (Q := Explains a l)
    miss h h.1 h.2.1 impl normal orig stable ?_
  intro i g child own current
  obtain ⟨o,exec,post⟩ := cert.receipt child
  have short := (fits (d := d) iso wide (cert.explains child exec)).1
  have frame := post.preserved
  rw [own] at frame
  have good := post.ready.good
  rw [own] at good
  have after : Typed a l v (project o.pending f.owner) :=
    ⟨good, (frame _ iso.outside).trans ((congrFun current _).trans h.2.1),
     fun k ne free => (frame _ free).trans ((congrFun current _).trans (h.2.2 k ne free))⟩
  exact ⟨o,exec,short,after,cert.explains child exec⟩

theorem ordinary (proxy : j.ledger.code f.codeAt = d.runtime) (native : Calls.precompile f.codeAt = false)
    (wide : d.wide = true) (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (h : Typed a l v (project j f.owner))
    (impl : j.ledger.code (if v then d.second else d.first) = rt)
    (normal : Calls.precompile (if v then d.second else d.first) = false)
    (orig : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus)
    (iso : Isolated a l) (stable : Durable l) (cert : Runtime a l rt) :
    ∃ r, ProxyJournal.route d j f = some r ∧ run j f = some (r.result d j f) ∧
      Typed a l v (project (r.result d j f).pending f.owner) ∧
      WorldReady a l rt (Proxy.ticket d j f).entry (Proxy.child d j f) ∧
      (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current ∧
      state l (project (Proxy.ticket d j f).entry f.owner) = state l (project j f.owner) ∧
      ∀ o, r = .delegated o → Explains a l (Proxy.ticket d j f).entry (Proxy.child d j f) o := by
  obtain ⟨r,chosen,post⟩ := route (d := d.toConfig) (j := j) (f := f)
    (fun _ _ => wide) miss h impl normal orig iso stable cert
  exact ⟨r,chosen,Proxy.Recode.runs (d := d) proxy native miss chosen,post⟩

end Hence.IR.Auto.Migration

namespace Hence.IR.Auto
open EVM World World.Execution Proof.Account
namespace Migration

/-- Each implementation only runs on its own storage type. -/
def Serves (d : Proxy.Recode.Image) (v : Bool) (a : DSL.Contract) (l : Layout) (rt : EVM.Bytes) :=
  ∀ j f, WorldReady a l d.runtime j f → Typed a l v (project j f.owner) →
    j.ledger.code (if v then d.second else d.first) = rt → read 4 f.data ≠ Proxy.selector →
    ∃ r, ProxyJournal.route d j f = some r ∧ run j f = some (r.result d j f) ∧
      Typed a l v (project (r.result d j f).pending f.owner) ∧
      WorldReady a l rt (Proxy.ticket d j f).entry (Proxy.child d j f) ∧
      (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current ∧
      state l (project (Proxy.ticket d j f).entry f.owner) = state l (project j f.owner) ∧
      ∀ o, r = .delegated o → Explains a l (Proxy.ticket d j f).entry (Proxy.child d j f) o

/-- The complete partition of entered frames. Deployment of the relay and
    installation of the two verified implementation images are external. -/
structure Protocol (d : Proxy.Recode.Image) (cap : Nat) (a : DSL.Contract) (l : Layout) (rt : EVM.Bytes)
    (b : DSL.Contract) (l' : Layout) (rt' : EVM.Bytes) : Prop where
  before : Serves d false a l rt
  after : Serves d true b l' rt'
  start : ∀ s, Typed a l false s ↔ Ready a l s
  reject : ∀ j f, WorldReady a l d.runtime j f → read 4 f.data = Proxy.selector →
    ¬ (d.admin = f.sender ∧ f.value = 0) → Gate.Tariff j f 2195 true [] (project j f.owner)
  retry : ∀ j f, WorldReady b l' d.runtime j f → Typed b l' true (project j f.owner) →
    read 4 f.data = Proxy.selector → Gate.Tariff j f 2195 true [] (project j f.owner)
  activate : ∀ j f, WorldReady a l d.runtime j f → Typed a l false (project j f.owner) →
    read 4 f.data = Proxy.selector → d.admin = f.sender → f.value = 0 →
    if f.readOnly then ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
    else ∃ u, Gate.Tariff j f cap false [] u ∧ Typed b l' true u ∧
      RetainedAcross a l b l' (project j f.owner) u ∧ u.logs = j.ledger.state.logs

end Migration

theorem ProxyMigration.protocol {code admin firstAddr secondAddr cap l l' p abi behavior first second
    raw init rt raw' init' rt'}
    (cert : ProxyMigration code admin firstAddr secondAddr cap l l' p abi behavior first second
      raw init rt raw' init' rt') :
    ∃ (d : Proxy.Recode.Image) (a b : DSL.Contract),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      Version raw a l init rt first ∧ Version raw' b l' init' rt' second ∧
      Migration.Protocol d cap a l rt b l' rt' := by
  obtain ⟨d,a,b,img,cfg,⟨_,f1,f2,_⟩,exec,old,new,v,v',slots,slots',migration,_⟩ := cert
  have wide : d.wide = true := congrArg Proxy.Config.wide cfg
  refine ⟨d,a,b,img,cfg,v,v',?_,?_,fun _ => Migration.initial old,?_,?_,?_⟩
  · intro j f h t impl miss
    refine Migration.ordinary h.installed h.ordinary wide miss t impl ?_ h.original old slots.stable v.runtime
    change Calls.precompile d.first = false
    have first : d.first = firstAddr := congrArg Proxy.Config.first cfg
    rw [first]; simp [Calls.precompile, Nat.not_le_of_lt f1]
  · intro j f h t impl miss
    refine Migration.ordinary h.installed h.ordinary wide miss t impl ?_ h.original new slots'.stable v'.runtime
    change Calls.precompile d.second = false
    have second : d.second = secondAddr := congrArg Proxy.Config.second cfg
    rw [second]; simp [Calls.precompile, Nat.not_le_of_lt f2]
  · exact fun _ _ h hit denied => Migration.denied h hit fun ok => denied ⟨ok.1,ok.2.1⟩
  · exact fun _ _ h => Migration.repeated h
  · intro j f h t hit sender amount
    exact exec.world migration slots'.stable new h ((Migration.initial old).mp t).2 hit ⟨sender,amount,t.2.1⟩

end Hence.IR.Auto
