import FormalEVM.IR.Auto.Batch.GetterValues
import FormalEVM.Proof.Ledger.Package

/-! Connect one or more Fixed word requests to a compiled Ledger balance.
The alias comes from the peer's checked row. A selector alone cannot
distinguish a balance from a formula or a guarded read with the same ABI. -/
namespace FormalEVM.IR.Auto.Batch.LedgerPeer
open EVM DSL.Fixed FrameProof World.Execution
open DSL.Ledger (Entry Scheme)
open Token (arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 180000

def interface (name : String) : Header :=
  ⟨name,[.scalar .address],[.scalar .uint],true⟩

def row (name : String) : Entry := ⟨name,.balance,[]⟩

def supports (d : Scheme) (methods : List Header) : Bool :=
  methods.all fun h => decide (h = interface h.name ∧ row h.name ∈ d.rows ∧
    h.name ∉ d.bytes32Outputs)

variable {images : Remote.Images} {caller : World.Address} {req : Request}
    {j : State} {f : World.Frame} {hs : List Header} {d : Scheme}
    {rt client : Bytes} {table : IR.Ledger.Table} {name : String}

private theorem clean (n : Nat) (ok : (interface name).accepts [n] = true) : n < 2^160 := by
  simpa [interface,Header.accepts,Header.layout,Field.layout,DSL.Fixed.accepts,Atom.accepts] using ok

theorem decode (used : row name ∈ d.rows) (abi : req.method = interface name)
    (child : Remote.Child images caller req j f) (valid : req.method.accepts req.args = true) :
    IR.Ledger.Accepts d (World.Pure.input f) (row name) ∧
      req.args = [arg (World.Pure.input f) 4] := by
  have words := Local.childParams child valid
  rw [abi] at words valid
  change [arg (World.Pure.input f) 4] = req.args at words
  rw [←words] at valid
  refine ⟨⟨used,?_,⟨child.zero,?_⟩,?_⟩,words.symm⟩
  · simp only [Region.sig,World.Pure.input,child.abi,Remote.calldata,
      Proof.Inline.read_prefix,read_write,abi]
    rw [Nat.mod_eq_of_lt (methodID_lt _)]
    rfl
  · have length : req.args.length = 1 := by rw [←words]; rfl
    simp only [World.Pure.input,child.abi,Remote.calldata,List.length_append,
      write_length,payload_size,length]
    exact Nat.le_refl _
  · exact clean _ valid

/-- A byte-level balance read has a fixed budget threshold even without a
representation hypothesis. Only the chosen balance slot may become warm. -/
def Read (j : State) (f : World.Frame) (owner value : Nat) : Prop :=
  ∃ fee need, fee ≤ need ∧ need ≤ LP.reserve ∧ ∀ gas,
    World.Execution.run j {f with gas} = if gas < need then some ⟨j,.exception,0,[]⟩
      else some ⟨patch j f.owner ((project j f.owner).touch (LP.units owner)),
        .returned (write 32 value), gas - fee, []⟩

private theorem balance (schema : d.check = true) (checked : table.check d client = true)
    (ok : IR.Ledger.Accepts d (World.Pure.input f) (row name))
    (native : World.Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = IR.Ledger.image client) :
    let a := arg (World.Pure.input f) 4
    Read j f a ((project j f.owner).current (LP.units a)) := by
  let s := project j f.owner
  let e := context j f
  let i := World.Pure.input f
  let k := LP.units (arg i 4)
  let r := (IR.Ledger.fragment client).toShared
  have entry : Reached (IR.Ledger.image client) i e s 512 ⟨r.owner,[arg i 4],[]⟩ s :=
    IR.Ledger.Table.accept schema checked ok e s rfl
  have get := r.getBalance i e s (arg i 4)
  rw [LP.unitKey (show arg i 4 < 2^160 from ok.2.2.2)] at get
  have loaded := (entry.fixed get).load r.balanceOp (by simp)
  have sent := loaded.fixed (r.sendBalance i e (s.touch k) (s.current k))
  obtain ⟨fee,need,lower,upper,run⟩ := LP.reply r sent (.inl rfl) (by decide)
  refine ⟨fee,need,lower,upper,?_⟩
  intro gas
  have cost : localRun j {f with gas} = if gas < need then (.exception, s)
      else (.done false (write 32 (s.current k)) (gas - fee), s.touch k) := by
    rw [localRun,installed]
    exact run gas
  rw [run_storage (j := j) (f := {f with gas}) native (by rw [cost]; split <;> simp),cost]
  split
  · simp [observe,s,World.Pure.observed]
  · rfl

def Effects (hs : List Header) (d : Scheme) (rt : Bytes) : Prop :=
  ∀ h ∈ hs, h = interface h.name ∧ row h.name ∈ d.rows ∧ h.name ∉ d.bytes32Outputs ∧
    ∀ ⦃images caller req j f⦄, Remote.Child images caller req j f →
      World.Calls.precompile f.codeAt = false → images f.codeAt = rt →
      req.method = h → req.method.accepts req.args = true →
      ∃ a, req.args = [a] ∧ a < 2^160 ∧
        Read j f a ((project j f.owner).current (LP.units a)) ∧
        ∀ live s, LP.Represents live (project j f.owner) s → Read j f a (DSL.LP.balance s a)

theorem effects (schema : d.check = true) (checked : table.check d client = true)
    (bytes : rt = IR.Ledger.image client) (matchABI : supports d hs = true) :
    Effects hs d rt := by
  intro h mem
  obtain ⟨abi,used,num⟩ := of_decide_eq_true (List.all_eq_true.mp matchABI h mem)
  refine ⟨abi,used,num,?_⟩
  intro images caller req j f child native installed header valid
  obtain ⟨ok,words⟩ := decode used (header.trans abi) child valid
  have address : arg (World.Pure.input f) 4 < 2^160 := ok.2.2.2
  have got := balance schema checked ok native (j := j) (by rw [child.imagesEq,installed,bytes])
  exact ⟨_,words,address,got,fun _ _ rep => by rw [←rep.funds _ address]; exact got⟩

end FormalEVM.IR.Auto.Batch.LedgerPeer
