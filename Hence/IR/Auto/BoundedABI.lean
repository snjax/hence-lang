import Hence.IR.Auto.BoundedRelay
import Hence.IR.Auto.MigrationCalls

/-! Certify the ordinary arm of a bounded, two-epoch Auto relay. Both
    tables come from Version, including every external getter. Creation
    entries have no selector. The administrative arm is checked separately. -/
namespace Hence.IR.Auto.BoundedABI
open World World.Execution Proof.Account BoundedRelay
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
attribute [local irreducible] run eval drive ProxyJournal.route ProxyJournal.Route.result

/-- A successful scalar reply is empty or one word. A compact relay drops
    revert data, so even a zero-argument typed error needs the wide arm. -/
def interface (d : Proxy.Config) (a : DSL.Contract) : Bool :=
  a.valid && decide (a.methods.map (fun m => EVM.methodID m.toSignature.canonical)).Nodup &&
  a.methods.all (·.output != .string) &&
  a.errors.all (fun e => d.wide && e.inputs.length ≤ 3)

def inputs (d : Proxy.Config) (t : ProxyWidths.Table) (code : Bytes) (a b : DSL.Contract) : Bool :=
  t.check a b && interface d a && interface d b &&
  decide (10 < d.admin.val ∧ 10 < d.first.val ∧ 10 < d.second.val ∧
    d.admin ≠ d.first ∧ d.admin ≠ d.second ∧ d.first ≠ d.second ∧ code.length ≤ 24576)

def check (d : Proxy.Config) (t : ProxyWidths.Table) (gated : Bool) (code : Bytes) (a b : DSL.Contract) :=
  BoundedRelay.check d t gated code && inputs d t code a b

/-- Reuse the joint ABI check for either implementation in isolation. -/
theorem widths {d t code a b} (checked : check d t false code a b = true) :
    t.check a a = true ∧ t.check b b = true := by
  simp only [check,inputs,ProxyWidths.Table.check,List.all_append,Bool.and_eq_true] at checked ⊢
  obtain ⟨_,⟨⟨⟨⟨base,h,g⟩,_⟩,_⟩,_⟩⟩ := checked
  exact ⟨⟨base,h,h⟩,⟨base,g,g⟩⟩

variable {d : Proxy.Config} {t : ProxyWidths.Table} {gated : Bool} {code rt rt' : Bytes}
  {a b x : DSL.Contract} {l l' : Layout} {v : Bool}

/-- Facts about the *actual* delegate request. Guard checks, value,
    selector and arguments are interpreted on the original input. -/
def Matches (x : DSL.Contract) (f g : Frame) :=
  ∀ m ∈ x.methods,
    (StaticABI.Decodes m (Pure.input g) ↔ StaticABI.Decodes m (Pure.input f)) ∧
    (StaticABI.Decodes m (Pure.input f) →
      StaticABI.args m (Pure.input g) = StaticABI.args m (Pure.input f))

/-- Preserve the child receipt even when the proxy fails after the
    DELEGATECALL. The checked bound covers all return and revert bytes. -/
def Relayed (d : Proxy.Config) (t : ProxyWidths.Table) (x : DSL.Contract) (l : Layout) (rt : Bytes)
    (j : State) (f : Frame) (out : Outcome) :=
  let g := model t f
  let i := (Proxy.ticket d j g).entry
  let child := Proxy.child d j g
  ∃ r, ProxyJournal.route d j g = some r ∧ out = r.result d j g ∧
    WorldReady x l rt i child ∧ (project i f.owner).current = (project j f.owner).current ∧
    state l (project i f.owner) = state l (project j f.owner) ∧ Matches x f child ∧
    ∀ o, r = .delegated o → Explains x l i child o ∧
      (Calls.data o.exit).length ≤ d.width ∧
      (o.exit.success = false → d.wide = false → Calls.data o.exit = [])

def Settled (d : Proxy.Config) (t : ProxyWidths.Table) (gated : Bool) (x : DSL.Contract) (l : Layout)
    (rt : Bytes) (j : State) (f : Frame) (o : Outcome) :=
  if gated then
    if j.ledger.state.transient f.owner 0 ≠ 0 then o = Gate.refusal j f.gas
    else if f.gas < 115 then o = ⟨j,.exception,0,[]⟩
    else Relayed d t x l rt j {f with gas := f.gas-115} o
  else Relayed d t x l rt j f o

/-- All ordinary inputs, including malformed data and insufficient gas.
    No prediction, child termination, or output size is assumed. -/
def Serves (d : Proxy.Config) (t : ProxyWidths.Table) (gated : Bool) (code : Bytes) (v : Bool)
    (x : DSL.Contract) (l : Layout) (rt : Bytes) :=
  ∀ j f, WorldReady x l code j f → Migration.Typed x l v (project j f.owner) →
    j.ledger.code (if v then d.second else d.first) = rt → EVM.read 4 f.data ≠ Proxy.selector →
    ∃ o, play d t gated j f = some o ∧ run j f = some o ∧
      Migration.Typed x l v (project o.pending f.owner) ∧ Settled d t gated x l rt j f o ∧
      ∀ m ∈ x.methods, EVM.read 4 f.data = EVM.methodID m.toSignature.canonical →
        StaticABI.size m ≤ f.data.length → ∀ ys, run j {f with data := f.data ++ ys} = some o

structure Protocol (d : Proxy.Config) (t : ProxyWidths.Table) (gated : Bool) (code : Bytes)
    (a : DSL.Contract) (l : Layout) (rt : Bytes) (b : DSL.Contract) (l' : Layout) (rt' : Bytes) : Prop where
  checked : check d t gated code a b = true
  before : Serves d t gated code false a l rt
  after : Serves d t gated code true b l' rt'

private theorem serve (relayOK : BoundedRelay.check d t gated code = true)
    (table : t.check a b = true) (member : ∀ m ∈ x.methods, m ∈ a.methods ∨ m ∈ b.methods)
    (abi : interface d x = true) (normal : Calls.precompile (if v then d.second else d.first) = false)
    (iso : Migration.Isolated x l) (stable : Durable l) (cert : Runtime x l rt) :
    Serves d t gated code v x l rt := by
  intro j f ready h impl miss
  have wide : ∀ e ∈ x.errors, d.wide = true :=
    fun e he => (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp abi).2 e he)).1
  have forward (gas : Nat) :
      let u := {f with gas}
      ∃ o, relay d t j u = some o ∧ Migration.Typed x l v (project o.pending f.owner) ∧
        Relayed d t x l rt j u o := by
    let u := {f with gas}
    have pass : EVM.read 4 (model t u).data ≠ Proxy.selector := by
      rw [model,ProxyWidths.Table.selector table]; exact miss
    obtain ⟨r,path,post,child,same,logical,out⟩ := Migration.route (d := d) (j := j)
      (f := model t u) wide pass h impl normal ready.original iso stable cert
    refine ⟨_,?_,post,r,path,rfl,child,same,logical,?_,?_⟩
    · change relay d t j u = _
      simp only [relay,pass,↓reduceIte,path,Option.map_some]
    · intro m mem
      exact ⟨ProxyWidths.Table.decodes table (member m mem) (Pure.input u),
        fun hit => ProxyWidths.Table.args table (member m mem) (Pure.input u) hit.1⟩
    · exact fun o eq => ⟨out o eq,Migration.fits iso wide (out o eq)⟩
  suffices prediction : ∃ o, play d t gated j f = some o ∧
      Migration.Typed x l v (project o.pending f.owner) ∧ Settled d t gated x l rt j f o by
    obtain ⟨o,hit,post,settled⟩ := prediction
    exact ⟨o,hit,runs relayOK ready.installed ready.ordinary table hit,post,settled,
      fun m hm tag full ys =>
        (suffix relayOK ready.installed ready.ordinary table (member m hm) tag full hit ys).2⟩
  cases gated
  · simp only [play,Settled,Bool.false_eq_true,↓reduceIte]
    exact forward f.gas
  simp only [play,Settled,↓reduceIte]
  split
  · refine ⟨_,rfl,?_,rfl⟩
    unfold Gate.refusal
    split <;> exact h
  split
  · exact ⟨_,rfl,h,rfl⟩
  exact forward (f.gas-115)

theorem certify {raw init first raw' init' second}
    (checked : check d t gated code a b = true)
    (old : Migration.Isolated a l) (new : Migration.Isolated b l')
    (left : Version raw a l init rt first) (right : Version raw' b l' init' rt' second)
    (slots : StorageMap a l) (slots' : StorageMap b l') :
    Protocol d t gated code a l rt b l' rt' := by
  refine ⟨checked,?_,?_⟩
  all_goals
    simp only [check,inputs,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨ok,⟨⟨⟨table,abi⟩,abi'⟩,_,f1,f2,_⟩⟩ := checked
  · exact serve ok table (fun _ h => .inl h) abi
      (by change Calls.precompile d.first = false; simp [Calls.precompile,Nat.not_le_of_lt f1])
      old slots.stable left.runtime
  · exact serve ok table (fun _ h => .inr h) abi'
      (by change Calls.precompile d.second = false; simp [Calls.precompile,Nat.not_le_of_lt f2])
      new slots'.stable right.runtime

end Hence.IR.Auto.BoundedABI
