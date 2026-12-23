import Hence.IR.Auto.MigrationReader
import Hence.IR.Auto.FrameGas

/-! Compose existing gas certificates for the reader, migration proxy and
    active implementation. Only the original DSL computation is a premise
    for a successful answer. Refusals at either CALL depth are observable
    even without a prediction. Gas here is the entered reader frame budget. -/
namespace Hence.IR.Auto.Migration
open World World.Execution Proof.Account
open DSL.ViewRouter DSL.StaticForward Proof.ViewRouter
open Proof.StaticForward (selector ctx remote Requested widths)
open Proof.LibraryClient (probe setup)
namespace Reader

/-- Pay the child and retain enough for the parent even if the child
    consumes its whole forwarded budget under the 63/64 rule. -/
def reserve (fee tail : Nat) := max (tail*64) (fee+fee/63)
private theorem cut {fee tail gas : Nat} (h : reserve fee tail ≤ gas) :
    fee ≤ gas - gas/64 ∧ tail ≤ gas - (gas - gas/64) := by
  unfold reserve at h
  omega

/-- All width plans fit the slower masked selector lookup. The quote
    therefore works across both implementations and every supported mode. -/
def lookup := 46

theorem lookupBound (t : ProxyWidths.Table) : BoundedRelay.extra t ≤ lookup := by
  cases t with
  | mk mode data => cases mode <;> first | exact (show 40 ≤ 46 by decide) | exact Nat.le_refl 46

/-- Upper bounds for reader dispatch, input setup and cold access, then
    proxy preparation and DELEGATECALL. Retain 20 and 30 for both returns. -/
def requirement (count fee : Nat) := 22*count + 117 + 2602 + reserve (4841 + lookup + reserve fee 20) 30

variable {a : DSL.Contract} {l : Layout} {j : State} {f : Frame} {o : Outcome}
  {rt : EVM.Bytes} {m : DSL.Method} {fees : Fees} {n : Nat}

/-- The functional proof may have used a looser cap than the gas proof.
    Both describe the same deterministic execution at each supplied gas. -/
private theorem affordablePath {i e s cap rev data t limit}
    (h : Affordable rt i e s limit)
    (path : Finished rt i e s cap rev data t) : Finished rt i e s limit rev data t := by
  obtain ⟨cost,need,le,_,exactRun⟩ := path
  have paid : need ≤ limit := by
    apply Nat.le_of_not_lt
    intro low
    have fail := exactRun limit
    rw [ite_eq_left low] at fail
    rcases h with ⟨_,violated⟩|⟨r,ds,u,c,k,_,bound,ran⟩
    · have eq := exactRun need
      have no := violated need
      unfold EVM.Storage.run at no
      rw [ite_eq_right (Nat.lt_irrefl _),no] at eq
      cases eq
    · rw [ran,ite_eq_right (Nat.not_lt_of_ge bound)] at fail
      cases fail
  exact ⟨cost,need,le,paid,exactRun⟩

def Predict (a : DSL.Contract) (name : String) (ctx : DSL.Context) (v : Nat) :=
  ∃ p, a.attempt name ctx [] = some p ∧ p.result = .success v

def Settled (a : DSL.Contract) (l : Layout) (j : State) (f : Frame) (m : DSL.Method)
    (n : Nat) (o : Outcome) :=
  o.exit = .returned (response m n) ∧
  ∃ trace entries, a.admits m.name
      (context l (project j f.owner) (World.Execution.context j f) m (Pure.input f)) []
      ⟨.success n,trace⟩ (state l (project o.pending f.owner)) ∧
    Visible a (.success n) trace entries ∧
    o.pending.ledger.state.logs = commitLogs f.owner.val j.ledger.state.logs entries

private theorem entry (cert : Routed a l rt (Costed a l rt fees)) (ready : WorldReady a l rt j f)
    (mem : m ∈ a.methods)
    (dec : StaticABI.Decodes m (Pure.input f))
    (paid : (fees.lookup m.name).getD 0 ≤ f.gas)
    (ok : Predict a m.name (context l (project j f.owner) (World.Execution.context j f) m (Pure.input f)) n) :
    ∃ o, run j f = some o ∧ Settled a l j f m n o := by
  rcases cert (Pure.input f) (World.Execution.context j f) (project j f.owner)
      ⟨f.sender.isLt,f.owner.isLt,ready.original⟩ ready.good with
    ⟨miss,_⟩ | ⟨m',_,_,uniq,body,meter⟩
  · exact (miss m mem dec).elim
  have same := uniq m mem dec
  subst m'
  obtain ⟨r,t,trace,entries,adm,_,settle,_,visible⟩ := body
  obtain ⟨p,plan,success⟩ := ok
  obtain ⟨p',exec,out,_⟩ := (DSL.Contract.admits_iff_attempt adm.1 adm.2.1 adm.2.2.1).mp adm
  have eq := Option.some.inj (exec.symm.trans plan)
  subst p'
  have result : r = .success n := (congrArg DSL.Outcome.result out).trans success
  subst r
  obtain ⟨logs,_,_,path⟩ := settle
  obtain ⟨cost,need,_,bound,ran⟩ := (ready.tariff (affordablePath meter path)).current
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans bound paid))] at ran
  refine ⟨_,ran,rfl,trace,entries,?_,visible,logs⟩
  change a.admits _ _ _ _ (state l (project (patch j f.owner t) f.owner))
  rwa [project_patch]

set_option maxRecDepth 6000
set_option maxHeartbeats 350000
attribute [local irreducible] run eval drive

variable {d : Relay} {v : Bool} {limit : Nat} {s : Spec}
    {g : Group} {target : Address}

private theorem memory {size : Nat} (h : size ≤ 256) : EVM.memCost size ≤ 24 := by
  have words : EVM.words size ≤ 8 := by unfold EVM.words; omega
  have sq : EVM.words size ^ 2 ≤ 8^2 := Nat.pow_le_pow_left words 2
  unfold EVM.memCost
  omega

/-- Charge the bytes actually forwarded to the implementation.
    Memory is paid first for the copy, then up to the proxy return window. -/
def forwarding (size : Nat) :=
  4769 + 3*EVM.words size + EVM.memCost (max size 100)

theorem overhead (d : Proxy.Config) (j : State) (f : Frame) :
    Proxy.prepareFee j f + Proxy.fee d j f ≤ forwarding f.data.length := by
  have width : d.width ≤ 100 := by unfold Proxy.Config.width; split <;> decide
  have cost {m n : Nat} (h : EVM.words m ≤ EVM.words n) : EVM.memCost m ≤ EVM.memCost n := by
    have sq := Nat.pow_le_pow_left h 2
    unfold EVM.memCost
    omega
  have copy := cost (m := f.data.length) (n := max f.data.length 100) (by unfold EVM.words; omega)
  have room : EVM.memCost ((Proxy.message d j f).memorySize f.data) ≤ EVM.memCost (max f.data.length 100) := by
    apply cost
    have endOf (n : Nat) : Calls.endOf 0 n = n := by unfold Calls.endOf; split <;> omega
    simp only [Proxy.message,Calls.Message.memorySize,endOf,EVM.words]
    omega
  let a := (Proxy.message d j f).target
  let p := Proxy.before d j f
  change Proxy.prepareFee j f + (EVM.memCost ((Proxy.message d j f).memorySize f.data) -
    EVM.memCost f.data.length + (if p.journal.warm a then 100 else 2600) + 0) ≤ _
  unfold forwarding Proxy.prepareFee Proxy.copyFee EVM.Storage.sloadCost EVM.expand
  rw [Nat.zero_add]
  repeat' first | omega | split

private theorem expenses (d : Proxy.Config) (j : State) (f : Frame) (h : f.data.length ≤ 228) :
    Proxy.prepareFee j f + Proxy.fee d j f ≤ 4841 := by
  apply Nat.le_trans (overhead d j f)
  have words : EVM.words f.data.length ≤ 8 := by unfold EVM.words; omega
  have room : EVM.words (max f.data.length 100) ≤ 8 := by unfold EVM.words; omega
  have sq := Nat.pow_le_pow_left room 2
  unfold forwarding EVM.memCost
  omega

private theorem toll (xs : List Spec) (sig : Nat) :
    IR.Region.charge selector sig xs ≤ 22*xs.length := by
  induction xs with
  | nil => simp [IR.Region.charge]
  | cons x xs ih => rw [IR.Region.charge,List.length_cons]; split <;> omega

private theorem ingress (hit : Eligible g f s) (small : s.arity ≤ 7)
    (gas : requirement g.rows.length limit ≤ f.gas) :
    let q := charged g f
    let p := probe (widths s.arity) j q target
    let t := remote s.arity target j q
    Proof.LibraryClient.allowed (widths s.arity) (selector s) (Pure.input q) ∧
    setup (widths s.arity) ≤ q.gas ∧ StaticRead.fee p target ≤ p.env.gas ∧
    30 ≤ p.env.gas - StaticRead.fee p target - t.child.gas ∧
    4841 + lookup + reserve limit 20 ≤ t.child.gas := by
  let q := charged g f
  let p := probe (widths s.arity) j q target
  have fee : 2 ≤ StaticRead.fee p target ∧ StaticRead.fee p target ≤ 2602 := by
    unfold StaticRead.fee Balance.fee; split <;> decide
  have setupCost : setup (widths s.arity) ≤ 117 := by
    have n := Proof.StaticForward.bufferSize small
    have mem := memory (size := 0+(widths s.arity).buffer.toNat) (by omega)
    have words : EVM.words (widths s.arity).buffer.toNat ≤ 8 := by unfold EVM.words; omega
    unfold setup Proof.LibraryClient.copyCost EVM.expand
    split <;> omega
  have debit : q.gas = f.gas - (IR.Region.charge selector (IR.Region.sig (Pure.input f)) g.rows - 6) := rfl
  have paid : p.env.gas = q.gas - setup (widths s.arity) := rfl
  have route := toll g.rows (IR.Region.sig (Pure.input f))
  unfold requirement at gas
  have left := cut (gas := p.env.gas - StaticRead.fee p target)
    (fee := 4841 + lookup + reserve limit 20) (tail := 30) (by omega)
  have lookup := List.find?_some hit.1
  refine ⟨⟨hit.2,of_decide_eq_true lookup⟩,?_,?_,?_,?_⟩
  · change setup (widths s.arity) ≤ q.gas; omega
  · change StaticRead.fee p target ≤ p.env.gas; omega
  · change 30 ≤ p.env.gas - StaticRead.fee p target - StaticRead.grant p target
    unfold StaticRead.grant Balance.grant Calls.forwarded; unfold StaticRead.fee at *; omega
  · change _ ≤ StaticRead.grant p target
    unfold StaticRead.grant Balance.grant Calls.forwarded; unfold StaticRead.fee at *; omega

def expected (proxyDepth n : Nat) : Exit :=
  if proxyDepth < 1024 then .returned (EVM.write 32 n) else .reverted []

private theorem compact (d : Proxy.Config) (j : State) (f : Frame) :
    (Proxy.child d j f).owner = f.owner ∧ (Proxy.child d j f).sender = f.sender ∧
    (Proxy.child d j f).readOnly = f.readOnly ∧ Pure.input (Proxy.child d j f) = Pure.input f ∧
    (Proxy.child d j f).gas = Proxy.grant d j f := by
  unfold Proxy.child Pure.input
  simp only [and_self]

private theorem back (d : Proxy.Config) (j : State) (f : Frame) (o : Outcome) :
    (Execution.resume (Proxy.ticket d j f) o).env.gas = Proxy.budget d j f - Proxy.grant d j f + o.gasLeft ∧
    (Execution.resume (Proxy.ticket d j f) o).returnData = Calls.data o.exit := by
  unfold Execution.resume Calls.finishCall Proxy.ticket Proxy.paused
  simp only [and_self]

private theorem logsKept (d : Proxy.Config) (j : State) (f : Frame) :
    (Proxy.ticket d j f).entry.ledger.state.logs = j.ledger.state.logs := rfl

attribute [local irreducible] Proxy.child Proxy.ticket

private theorem relayed {o : Outcome} {data : EVM.Bytes} (d : Proxy.Config) (j : State) (f : Frame)
    (paid : 20 ≤ Proxy.budget d j f - Proxy.grant d j f)
    (success : o.exit = .returned data) :
    (ProxyJournal.relay d j f o).exit = .returned data ∧
      project (ProxyJournal.relay d j f o).pending f.owner = project o.pending f.owner := by
  have fuel : 20 ≤ (Execution.resume (Proxy.ticket d j f) o).env.gas := by
    rw [(back d j f o).1]
    exact Nat.le_trans paid (Nat.le_add_right _ o.gasLeft)
  simp only [ProxyJournal.relay,Exit.success,ite_true,Proxy.accepted,
    ite_eq_right (Nat.not_lt_of_ge fuel),(back d j f o).2,success,Calls.data,true_and]
  change project (o.finish (Proxy.ticket d j f).suspended.journal) f.owner = _
  rw [World.Attempt.finish,ite_eq_left (by simp [success,Exit.success])]

theorem proxy {overhead : Nat} (serves : Relay.Serves d v a l rt) (cert : Routed a l rt (Costed a l rt fees))
    (live : Live d a l rt v j f.owner) (native : Calls.precompile f.codeAt = false)
    (owner : f.codeAt = f.owner) (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (mem : m ∈ a.methods)
    (dec : StaticABI.Decodes m (Pure.input f)) (bound : let g := d.model f
      Proxy.prepareFee j g + Proxy.fee d j g ≤ overhead)
    (gas : overhead + lookup + reserve ((fees.lookup m.name).getD 0) 20 ≤ f.gas)
    (ok : j.depth < 1024 → Predict a m.name
      (context l (project j f.owner) (World.Execution.context j f) m (Pure.input f)) n) :
    ∃ o, run j f = some o ∧ Typed a l v (project o.pending f.owner) ∧
      if j.depth < 1024 then Settled a l j f m n o else o.exit = .reverted [] ∧ o.pending = j := by
  obtain ⟨r,route,ran,typed,ready,_,reads,matched,hit⟩ :=
    Relay.route (d := d) (j := j) (f := f) serves
      ⟨native,(congrArg j.ledger.code owner).trans live.proxy,live.original,live.typed.1⟩ live.typed live.impl miss
  have fuel : overhead + reserve ((fees.lookup m.name).getD 0) 20 ≤ (d.model f).gas := by
    have := lookupBound d.table
    change _ ≤ f.gas - BoundedRelay.extra d.table
    omega
  dsimp only at bound
  have pre : ¬ (d.model f).gas < Proxy.prepareFee j (d.model f) + Proxy.fee d j (d.model f) := by omega
  have enough : reserve ((fees.lookup m.name).getD 0) 20 ≤ Proxy.budget d j (d.model f) := by
    unfold Proxy.budget; omega
  have paid := cut enough
  change _ ≤ Proxy.grant d j (d.model f) ∧ 20 ≤ Proxy.budget d j (d.model f) - Proxy.grant d j (d.model f) at paid
  refine ⟨_,ran,typed,?_⟩
  rw [ProxyJournal.route,ite_eq_right hit,ite_eq_right pre] at route
  by_cases deep : 1024 ≤ j.depth
  · have fuel : 21 ≤ Proxy.budget d j (d.model f) := by unfold reserve at enough; omega
    rw [ite_eq_left deep] at route
    cases route
    rw [ite_eq_right (Nat.not_lt_of_ge deep),ProxyJournal.Route.result,
      Proxy.denied,ite_eq_right (Nat.not_lt_of_ge fuel)]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_right deep] at route
  have sem := ok (Nat.lt_of_not_ge deep)
  let k := (Proxy.ticket d j (d.model f)).entry
  let ff := Proxy.child d j (d.model f)
  obtain ⟨self,caller,static,_,grant⟩ := compact d j (d.model f)
  change _ = f.owner at self
  change _ = f.sender at caller
  change _ = f.readOnly at static
  have args : StaticABI.args m (Pure.input (Proxy.child d j (d.model f))) = StaticABI.args m (Pure.input f) := (matched m mem).2 dec
  have nativePlan : Predict a m.name (context l (project k ff.owner)
      (World.Execution.context k ff) m (Pure.input ff)) n := by
    simp only [k,ff,context,World.Execution.context,self,caller,static,args,reads]
    exact sem
  have decoded : StaticABI.Decodes m (Pure.input (Proxy.child d j (d.model f))) := (matched m mem).1.mpr dec
  have funded : (fees.lookup m.name).getD 0 ≤ (Proxy.child d j (d.model f)).gas := by rw [grant]; exact paid.1
  obtain ⟨out,exec,success,trace,entries,adm,visible,logs⟩ := entry cert ready mem decoded funded nativePlan
  rw [exec] at route
  change (if (Calls.data out.exit).length ≤ d.width then some (ProxyJournal.Route.delegated out) else none) = _ at route
  split at route
  · cases route
    rw [ProxyJournal.Route.result,ite_eq_left (Nat.lt_of_not_ge deep)]
    obtain ⟨reply,post⟩ := relayed d j (d.model f) paid.2 success
    change project (ProxyJournal.relay d j (d.model f) out).pending f.owner = project out.pending f.owner at post
    refine ⟨reply,trace,entries,?_,visible,?_⟩
    · simp only [context, World.Execution.context,self,caller,static,args,reads] at adm
      rw [post]; exact adm
    · simp only [self,logsKept] at logs
      exact (congrArg EVM.Storage.State.logs post).trans logs
  · contradiction

private theorem responseOf {j : State} {f : Frame} {target : Address} {q : Frame}
    (forward : Proof.StaticForward.Refines s target j q f)
    (sent : Requested s.arity (selector s) target j q)
    (funded : let p := probe (widths s.arity) j q target
      30 ≤ p.env.gas - StaticRead.fee p target - (remote s.arity target j q).child.gas)
    (result : ∃ o, Proof.StaticForward.body s.arity target j q = some o ∧
      o.exit = expected (j.depth+1) n) :
    ∃ o, run j f = some o ∧ o.exit = expected (j.depth+1) n := by
  obtain ⟨o,exec,reply⟩ := result
  refine ⟨_,(forward.entered sent o exec).1,?_⟩
  unfold Proof.StaticForward.afterChild
  dsimp only
  have enough := Nat.le_trans funded (Nat.le_add_right _ o.gasLeft)
  rw [Proof.OracleClient.finish,reply]
  unfold expected
  split
  · rw [ite_eq_left (by simp [Calls.data,Exit.success]),ite_eq_right (Nat.not_lt_of_ge enough)]
    simp [Calls.data]
    exact List.take_of_length_le (by simp)
  · rw [ite_eq_right (by simp [Exit.success]),Proof.LibraryClient.refuse,
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (show 29 ≤ 30 by decide) enough))]

/-- Eligible direct calls use the reader contract as the peer sender.
    The selected method is evaluated in the original DSL over the active
    layout. Its prediction is irrelevant when either call is depth-blocked. -/
def Available (r : Reader) (target : Address) (d : Relay) (v : Bool)
    (active original : DSL.Contract) (l : Layout) (rt : Bytes) (fees : Fees) :=
  ∀ (j : State) (f : Frame) (s : Spec) (n : Nat), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = r.code → Eligible (description r.source) f s →
    Live d active l rt v j target →
    requirement (description r.source).rows.length ((fees.lookup s.method).getD 0) ≤ f.gas →
    (j.depth+1 < 1024 → Predict original s.method
      {read := state l (project j target),sender := f.owner.val,static := true,args := (ctx s f).args} n) →
    ∃ o, run j f = some o ∧ o.exit = expected (j.depth+1) n

variable {r : Reader} {b : DSL.Contract}

private theorem available (client : Delivery r.source target r.init r.code r.base r.total true)
    (ordinary : Calls.precompile target = false)
    (serves : Relay.Serves d v b l rt) (cert : Routed b l rt (Costed b l rt fees))
    (ok : ∀ s ∈ (description r.source).rows, matchesPeer a s = true ∧ selector s ≠ Proxy.selector ∧
      a.method s.method = b.method s.method) :
    Available r target d v b a l rt fees := by
  intro j f s n native loaded hit live gas model
  let q := charged (description r.source) f
  let t := remote s.arity target j q
  have h := client.calls j f s native loaded hit
  have member : s ∈ (description r.source).rows := List.mem_of_find?_eq_some hit.1
  have valid := List.all_eq_true.mp client.selected s member
  simp only [declaredFor,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small := valid.1.1.1.2
  obtain ⟨hit',setupPaid,accessPaid,fuel,budget⟩ := ingress (j := j) (target := target) hit small gas
  by_cases depth : 1024 < j.depth + 1
  · refine ⟨_,(h.declined hit' setupPaid accessPaid depth).1,?_⟩
    have paid := Nat.le_trans (show 29 ≤ 30 by decide) (Nat.le_trans fuel (Nat.sub_le _ _))
    rw [expected,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt depth)),Proof.LibraryClient.refuse,
      ite_eq_right (Nat.not_lt_of_ge paid)]
  have sent : Requested s.arity (selector s) target j q :=
    ⟨hit',setupPaid,accessPaid,Nat.le_of_not_gt depth⟩
  apply responseOf h sent fuel
  obtain ⟨sub,miss,same⟩ := ok s member
  unfold matchesPeer at sub
  rw [same] at sub
  cases found : b.method s.method with
  | none => simp [found] at sub
  | some m =>
    simp [found] at sub
    obtain ⟨_,⟨⟨name,ins⟩,word⟩,_⟩ := sub
    have args : StaticABI.args m (Pure.input t.child) = (ctx s q).args := childArgs ins
    have dec : StaticABI.Decodes m (Pure.input t.child) := childDecodes name ins small sent
    have sel : EVM.read 4 t.child.data = selector s := by
      have canon : m.toSignature.canonical = s.signature.canonical := by
        simp only [DSL.Signature.canonical,name,ins,Spec.signature]
      exact dec.1.trans (congrArg EVM.methodID canon)
    have width : t.child.data.length ≤ 228 := by
      change (f.data.take (4+32*s.arity)).length ≤ 228
      rw [List.length_take]; omega
    have prediction : t.entry.depth < 1024 → Predict b m.name (context l
        (project t.entry t.child.owner) (World.Execution.context t.entry t.child) m (Pure.input t.child)) n := by
      intro shallow
      have prediction := model shallow
      simp only [Predict,DSL.Contract.attempt,same] at prediction
      simp only [Predict,DSL.Contract.attempt,context,name,args]
      exact prediction
    obtain ⟨o,ran,_,reply⟩ := proxy (j := t.entry) (f := t.child) serves cert
      ⟨live.proxy,live.impl,live.typed,live.original⟩ ordinary rfl
      (sel.symm ▸ miss) (List.mem_of_find?_eq_some found) dec (expenses d t.entry (d.model t.child)
        (by rw [Relay.model,BoundedRelay.model,ProxyWidths.Table.length]; exact Nat.le_trans (Nat.min_le_left _ _) width))
      (by rw [name]; exact budget) prediction
    refine ⟨o,ran,?_⟩
    change o.exit = expected t.entry.depth n
    unfold expected
    split
    next shallow =>
      rw [ite_eq_left shallow] at reply
      simpa [response,word] using reply.1
    next deep =>
      rw [ite_eq_right deep] at reply
      exact reply.1

variable {rt' : Bytes} {l' : Layout} {cap : Nat} {fees' : Fees}

theorem Checked.funded (client : Reader.Checked r target a b) (ordinary : Calls.precompile target = false)
    (service : Relay.Protocol d cap a l rt b l' rt')
    (first : Routed a l rt (Costed a l rt fees)) (second : Routed b l' rt' (Costed b l' rt' fees')) :
    Available r target d false a a l rt fees ∧ Available r target d true b a l' rt' fees' := by
  have ok := client.stable
  simp only [supports,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have sel := ok.2
  exact ⟨available client.client ordinary service.before first
          (fun s h => ⟨(sel s h).1.1,(sel s h).2,rfl⟩),
         available client.client ordinary service.after second
          (fun s h => ⟨(sel s h).1.1,(sel s h).2,(sel s h).1.2⟩)⟩

def quoteReader (fees fees' : Fees) (r : Reader) :=
  let rows := (description r.source).rows
  rows.map fun s => (s.method,
    requirement rows.length ((fees.lookup s.method).getD 0),
    requirement rows.length ((fees'.lookup s.method).getD 0))

end Reader
end Hence.IR.Auto.Migration

namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration Migration.Reader

/-- Bind the reader budgets to both metered implementations. The two parser
    choices are independent of the fees and the active version at call time. -/
def ReaderFunding (readers : List Reader) (fees fees' : Fees) (schedule : List (List (String × Nat × Nat)))
    (target : Address) (cap : Nat) (l l' : Layout) (u v : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  schedule = readers.map (quoteReader fees fees') ∧
  ∀ (d : Relay) (a b : DSL.Contract),
    Version raw a l init rt u → Version raw' b l' init' rt' v →
    Relay.Protocol d cap a l rt b l' rt' →
    ∀ r ∈ readers, Available r target d false a a l rt fees ∧ Available r target d true b a l' rt' fees'

theorem ReaderFunding.checked {sender nonce target firstAddr secondAddr cap
    l l' u v raw init rt raw' init' rt' a b readers fees fees' schedule}
    (seq : EVM.Create.Sequence sender nonce firstAddr secondAddr target)
    (old : Version raw a l init rt u) (new : Version raw' b l' init' rt' v)
    (first : Routed a l rt (Costed a l rt fees)) (second : Routed b l' rt' (Costed b l' rt' fees'))
    (quoted : schedule = readers.map (quoteReader fees fees'))
    (clients : ∀ r ∈ readers, Reader.Checked r target a b) :
    ReaderFunding readers fees fees' schedule target cap l l' u v raw init rt raw' init' rt' := by
  refine ⟨quoted,?_⟩
  intro d left right prior later protocol r member
  have same : left = a :=
    congrArg DSL.Source.Program.contract (Option.some.inj (prior.program.symm.trans old.program))
  have same' : right = b :=
    congrArg DSL.Source.Program.contract (Option.some.inj (later.program.symm.trans new.program))
  subst left right
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,above⟩ := seq
  exact (clients _ member).funded (by simp [Calls.precompile,Nat.not_le_of_lt above])
    protocol first second

def ProxyFunded (readers : List Reader) (fees fees' : Fees) (schedule : List (List (String × Nat × Nat)))
    (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ProxyReaders readers sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
    raw init rt raw' init' rt' ∧
  ReaderFunding readers fees fees' schedule target cap l l' false false raw init rt raw' init' rt'

theorem BoundedSequence.withFunding {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior raw init rt raw' init' rt' a b readers fees fees' schedule}
    (cert : BoundedSequence sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt')
    (old : Version raw a l init rt false) (new : Version raw' b l' init' rt' false)
    (first : Routed a l rt (Costed a l rt fees)) (second : Routed b l' rt' (Costed b l' rt' fees'))
    (quoted : schedule = readers.map (quoteReader fees fees'))
    (clients : ∀ r ∈ readers, Reader.Checked r target a b) :
    ProxyFunded readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr cap
      l l' p abi behavior raw init rt raw' init' rt' :=
  ⟨cert.withReaders old new clients,ReaderFunding.checked cert.2.1 old new first second quoted clients⟩

end Hence.IR.Auto
