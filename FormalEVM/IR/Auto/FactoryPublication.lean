import FormalEVM.Registry.SetupAdapter

/-! Carry a publication postcondition through the closed CREATE/CALL path.
    A rollback preserves every observation, including an exhausted child or
    a successful setup followed by a parent that cannot afford publication. -/
namespace FormalEVM.IR.Auto.FactoryPublication
open World World.Execution FactoryFinalize
open Registry.Setup
set_option maxRecDepth 8000

/-- One store in the caller, on top of the entire successful child journal. -/
def publish (j : State) (f : Frame) (key addr : Nat) : State :=
  patch j f.owner ((project j f.owner).store (context j f) key addr)

def seen (p : Process) (addr : Address) (args : Bytes) (cost : Nat) : Observation :=
  let g := AbiCall.grant p addr
  ⟨.call 0, AbiCall.child p addr args, if g < cost then .exception else .returned [], g - cost⟩

def Checked (j : State) (prior : List Observation) (query : Observation) (post : State)
    (addr : Address) (value : Option Outcome) : Prop :=
  ∃ o, value = some o ∧
    (o.observed = prior ∨ o.observed = prior ++ [query]) ∧
    ((o.pending = j ∧ (o.exit = .exception ∨ o.exit = .reverted [])) ∨
     (o.pending = post ∧ o.exit = .returned (EVM.write 32 addr.val) ∧ addr.val ≠ 0 ∧
      o.observed = prior ++ [query] ∧ query.exit = .returned []))

variable {j post : State} {prior : List Observation} {query : Observation} {addr : Address}

theorem Checked.total {value : Option Outcome} (h : Checked j prior query post addr value) :
    value ≠ none := by
  obtain ⟨o,rfl,_⟩ := h
  exact Option.some_ne_none o

theorem Checked.exception :
    Checked j prior query post addr (some ⟨j,.exception,0,prior⟩) :=
  ⟨_,rfl,.inl rfl,.inl ⟨rfl,.inl rfl⟩⟩

theorem Checked.reject (p : Process) (cost : Nat)
    (trace : p.observations = prior ∨ p.observations = prior ++ [query]) :
    Checked j prior query post addr (Gate.rejected j p cost) := by
  unfold Gate.rejected
  split
  · exact ⟨_,rfl,trace,.inl ⟨rfl,.inl rfl⟩⟩
  · exact ⟨_,rfl,trace,.inl ⟨rfl,.inr rfl⟩⟩

theorem refusal (j : State) (p : Process) (boot : Bytes) :
    Checked j p.observations query post addr (CreateRefusal.receipt j p boot) := by
  unfold CreateRefusal.receipt
  split
  · exact .exception
  · exact .reject _ _ (.inl rfl)

/-- Between child and return there can still be a response check, a static
    violation, a stipend failure or exhaustion in the final return block. -/
private theorem finish (code : Bytes) (pc : Nat) (p : Process) (key : Nat)
    (nz : addr.val ≠ 0) (trace : p.observations = prior ++ [query])
    (ok : query.exit = .returned []) :
    Checked j prior query (publish p.journal p.env key addr.val) addr
      (result code pc j p 1 addr.val key) := by
  unfold result
  split
  · exact .reject _ _ (.inr trace)
  split
  · exact ⟨_,rfl,.inr trace,.inl ⟨rfl,.inl rfl⟩⟩
  simp only [WriteWord.result]
  split
  · exact ⟨_,rfl,.inr trace,.inl ⟨rfl,.inl rfl⟩⟩
  · exact ⟨_,rfl,.inr trace,.inr ⟨rfl,rfl,nz,trace,ok⟩⟩

theorem closedCall (code : Bytes) (pc : Nat) (j : State) (p : Process) (addr : Address)
    (key off : Nat) (args : Bytes) (cost : Nat) (post : State) (nz : addr.val ≠ 0) :
    Checked j p.observations (seen p addr args cost)
      (publish {post with depth := p.journal.depth} p.env key addr.val) addr
      (FactoryFinalize.closedCall code pc j p addr key off args cost post) := by
  rw [FactoryFinalize.closedCall]
  split
  · exact .exception
  split
  · exact .reject _ _ (.inl rfl)
  rw [response,seen]
  split
  next low =>
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt low)]
    rw [result,ite_eq_left (.inl rfl)]
    exact .reject _ _ (.inr rfl)
  · exact finish code pc (resumed p addr key off args
      ⟨post,.returned [],AbiCall.grant p addr-cost,[]⟩) key nz rfl rfl

/-- World after installation, configuration under the factory caller, and
    registration. Storage changes depend on neither the budget nor the encoder. -/
def successAt (addr : Address) (s : State) (p : Process) (asset : Address) : State :=
  let q := {p with journal := s}
  let post := configured (AbiCall.entry q addr) (AbiCall.child q addr (payload asset)) asset
  publish {post with depth := s.depth} p.env asset.val addr.val

def successFor (image : Bytes) (p : Process) (asset : Address) : State :=
  successAt (CreateBoot.destination p) (CreateBoot.installed p image) p asset

/-- The exact CALL frame, including EIP-150 gas, for the branch entering setup.
    Earlier rejections (including depth refusal) do not record a call. -/
def observeAt (addr : Address) (s : State) (price : Nat) (cfg : DSL.AtomicFactory.Config)
    (code boot : Bytes) (p : Process) (asset : Address) : Observation :=
  let budget := p.env.gas - LocalCreate.cost boot 0 boot.length
  let q := CreateBoot.resumed p 0 boot.length [asset.val] s
    addr.val (budget - price)
  let pc := CheckCreated.after code (p.cpu.pc+1)
  let before := next q 138 ⟨pc,[addr.val,asset.val],q.cpu.memory⟩ q.journal
  let call := SetupPayload.prepared before code pc boot (FactoryRun.sig cfg) addr asset.val
  seen call addr (FactoryABI.setupData cfg asset.val) (Adapter.charge call addr)

def observeFor (image : Bytes) (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (p : Process)
    (asset : Address) : Observation :=
  observeAt (CreateBoot.destination p) (CreateBoot.installed p image)
    (CreateBoot.need image) cfg code boot p asset

private theorem branch {c : Prop} [Decidable c] {x y : Option Outcome}
    (stop : Checked j prior query post addr x)
    (go : ¬c → Checked j prior query post addr y) :
    Checked j prior query post addr (if c then x else y) := by
  split
  · exact stop
  · exact go (by assumption)

private theorem move {post' : State} {out : Option Outcome}
    (h : post = post') (ok : Checked j prior query post addr out) :
    Checked j prior query post' addr out := h ▸ ok

-- Keep encoder and installation costs abstract when rewriting the committed
-- state. Otherwise definitional equality tries to evaluate the entire image.
private theorem advance (p : Process) (cpu : EVM.Frame) (addr asset : Address) (fee : Nat) :
    successAt addr p.journal (next p fee cpu p.journal) asset =
      successAt addr p.journal p asset := by
  simp only [successAt, next, publish, configured, context, AbiCall.child, AbiCall.entry,
    StaticRead.entry, Balance.entry]

private theorem resume (p : Process) (addr asset : Address) (s : State) (n gas : Nat) :
    successAt addr s (CreateBoot.resumed p 0 n [asset.val] s addr.val gas) asset =
      successAt addr s p asset := by
  simp only [successAt, CreateBoot.resumed, publish, configured, context, AbiCall.child,
    AbiCall.entry, StaticRead.entry, Balance.entry]

private theorem callAt (cfg : DSL.AtomicFactory.Config) (code : Bytes) (pc off : Nat)
    (j : State) (p : Process) (addr asset : Address) (nz : addr.val ≠ 0) :
    Checked j p.observations (seen p addr (FactoryABI.setupData cfg asset.val) (Adapter.charge p addr))
      (successAt addr p.journal p asset) addr
      (FactoryFinalize.closedCall code pc j p addr asset.val off (FactoryABI.setupData cfg asset.val)
        (Adapter.charge p addr) (Adapter.post cfg p addr asset)) := by
  have eq : publish {Adapter.post cfg p addr asset with depth := p.journal.depth}
      p.env asset.val addr.val = successAt addr p.journal p asset := by
    simp only [successAt, Adapter.post, publish, configured, context, AbiCall.child]
  exact move eq (closedCall code pc j p addr asset.val off _ _ _ nz)

theorem setup (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat)
    (j : State) (p : Process) (addr asset : Address) (nz : addr.val ≠ 0) :
    let q := SetupPayload.prepared p code pc boot (FactoryRun.sig cfg) addr asset.val
    Checked j p.observations (seen q addr (FactoryABI.setupData cfg asset.val) (Adapter.charge q addr))
      (successAt addr p.journal p asset) addr
      (Adapter.closedSetup cfg code boot pc j p addr asset) := by
  intro q
  unfold Adapter.closedSetup
  refine branch ?_ ?_
  · exact .exception
  · intro _
    exact move (advance p (SetupPayload.frame code pc boot (FactoryRun.sig cfg) addr.val asset.val)
      addr asset (SetupPayload.fee code pc boot (FactoryRun.sig cfg)))
      (callAt cfg code (SetupPayload.after code pc (FactoryRun.sig cfg)+2)
        (SetupPayload.offset code pc) j q addr asset nz)

theorem after (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat)
    (j : State) (p : Process) (addr asset : Address) :
    let start := CheckCreated.after code pc
    let q := next p 138 ⟨start,[addr.val,asset.val],p.cpu.memory⟩ p.journal
    let call := SetupPayload.prepared q code start boot (FactoryRun.sig cfg) addr asset.val
    Checked j p.observations (seen call addr (FactoryABI.setupData cfg asset.val) (Adapter.charge call addr))
      (successAt addr p.journal p asset) addr
      (Adapter.closedAfter cfg code boot pc j p addr asset) := by
  intro start q call
  unfold Adapter.closedAfter
  refine branch ?_ ?_
  · exact .reject _ _ (.inl rfl)
  intro nz
  refine branch ?_ ?_
  · exact .reject _ _ (.inl rfl)
  intro _
  refine branch .exception ?_
  intro _
  exact move (advance p ⟨start,[addr.val,asset.val],p.cpu.memory⟩ addr asset 138)
    (setup cfg code boot start j q addr asset nz)

private theorem installed (addr : Address) (s attempted : State) (price : Nat)
    (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (j : State)
    (p : Process) (asset : Address) :
    Checked j p.observations (observeAt addr s price cfg code boot p asset) (successAt addr s p asset)
      addr (
        let cost := LocalCreate.cost boot 0 boot.length
        let budget := p.env.gas - cost
        if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
        else if budget - budget / 64 < price then
          Gate.rejected j (CreateBoot.resumed p 0 boot.length [asset.val] attempted 0 (budget/64)) 24
        else
          let q := CreateBoot.resumed p 0 boot.length [asset.val] s addr.val (budget - price)
          Adapter.closedAfter cfg code boot (p.cpu.pc+1) j q addr asset) := by
  refine branch .exception ?_
  intro _
  refine branch ?_ ?_
  · exact .reject _ _ (.inl rfl)
  intro _
  let q := CreateBoot.resumed p 0 boot.length [asset.val] s
      addr.val (p.env.gas - LocalCreate.cost boot 0 boot.length - price)
  exact move (resume p addr asset s boot.length
      (p.env.gas - LocalCreate.cost boot 0 boot.length - price))
    (after cfg code boot (p.cpu.pc+1) j q addr asset)

abbrev success := successFor Market.code
abbrev setupObservation := observeFor Market.code

theorem closedReceipt (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (j : State)
    (p : Process) (asset : Address) :
    Checked j p.observations (setupObservation cfg code boot p asset) (success p asset)
      (CreateBoot.destination p) (Adapter.closedReceipt cfg code boot j p asset) :=
  installed (CreateBoot.destination p) (CreateBoot.installed p Market.code) (CreateBoot.attempted p)
    (CreateBoot.need Market.code) cfg code boot j p asset

end FormalEVM.IR.Auto.FactoryPublication
