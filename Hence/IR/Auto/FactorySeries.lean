import Hence.IR.Auto.FactoryLink
import Hence.IR.Auto.ServiceFunds

/-! Replay successful CREATE requests on the state left by the previous
    transaction. A factory is never admitted as an ordinary trading root.
    Only a concrete successful execution can advance the deployment prefix. -/
namespace Hence.IR.Auto.FactorySeries
open World World.Execution FactoryEntry FactoryPublication FactoryLink ServiceReplay

structure Profile where
  cfg : DSL.AtomicFactory.Config
  code : Bytes
  boot : Bytes
  runtime : Bytes
  make : Site
  owner : Address

structure Issue where
  asset : Address
  pool : Address
  input : Request

def site (net : Profile) (j : State) (x : Issue) : Process :=
  childSite net.code net.boot net.make (x.input.credit j) x.input.frame x.asset.val

/-- The expected pair is a claim about both the decoded input and the actual
    CREATE destination. A sender can pay fees but must have empty code. -/
def ready (net : Profile) (j : State) (x : Issue) : Prop :=
  let i := x.input
  let f := i.frame
  let p := site net j x
  i.payable j ∧ i.keep = true ∧ f.value = 0 ∧ j.ledger.code f.sender = [] ∧
  f.owner = net.owner ∧ f.codeAt = f.owner ∧ Calls.precompile f.codeAt = false ∧
  j.ledger.code f.codeAt = net.code ∧
  route net.cfg (Pure.input f) = some (.create x.asset.val) ∧ book j f x.asset.val = 0 ∧
  CreateBoot.destination p = x.pool ∧ x.pool ≠ f.owner ∧ j.ledger.code x.pool = [] ∧
  Calls.precompile x.pool = false ∧ p.journal.ledger.state.transient x.pool 0 = 0 ∧
  x.asset.val ≠ 0 ∧ f.owner.val ≠ 0

instance (net : Profile) (j : State) (x : Issue) : Decidable (ready net j x) := by
  unfold ready
  infer_instance

/-- Check the creator's durable account after settlement. The paying EOA
    has separate nonce and balance semantics in ServiceReplay.Request. -/
def Creator (net : Profile) (j k : State) (n : Nat) : Prop :=
  k.ledger.code net.owner = j.ledger.code net.owner ∧
  k.ledger.balance net.owner = j.ledger.balance net.owner ∧
  k.ledger.nonce net.owner = j.ledger.nonce net.owner + n

instance (net : Profile) (j k : State) (n : Nat) : Decidable (Creator net j k n) := by
  unfold Creator
  infer_instance

def advance (net : Profile) (j : State) (x : Issue) : Option State :=
  if ready net j x then
    match LocalCreate.run (x.input.credit j) x.input.frame with
    | some o =>
      let k := x.input.settle j o
      if o.exit.success = true ∧ Creator net j k 1 then some k else none
    | none => none
  else none

def run (net : Profile) (j : State) (xs : List Issue) : Option State :=
  if net.runtime ≠ [] ∧ (xs.map Issue.pool).Nodup ∧ (xs.map Issue.asset).Nodup then
    xs.foldlM (advance net) j
  else none

set_option maxRecDepth 12000

variable {j k l : State} {a : Address} {net : Profile} {x : Issue} {o : Outcome}

/-- The durable account projection, excluding transaction-local warming,
    refunds, logs and transient state. -/
structure Unchanged (j k : State) (a : Address) : Prop where
  code : k.ledger.code a = j.ledger.code a
  current : k.ledger.state.current a = j.ledger.state.current a
  nonce : k.ledger.nonce a = j.ledger.nonce a
  balance : k.ledger.balance a = j.ledger.balance a

theorem Unchanged.trans (u : Unchanged j k a) (v : Unchanged k l a) : Unchanged j l a :=
  ⟨v.code.trans u.code, v.current.trans u.current, v.nonce.trans u.nonce, v.balance.trans u.balance⟩

private theorem outside {p : Process} {asset : Address} {rt : Bytes}
    (other : a ≠ p.env.owner) (old : a ≠ CreateBoot.destination p) :
    Unchanged p.journal (successFor rt p asset) a := by
  constructor <;> simp only [successFor, successAt, publish, patch, Registry.Setup.configured,
    AbiCall.entry, StaticRead.entry, Balance.entry, AbiCall.child, Calls.Journal.touch,
    CreateBoot.installed, CreateBoot.attempted, LocalCreate.install, LocalCreate.attempt,
    Calls.Ledger.transfer, ite_eq_right other, ite_eq_right old, true_or, ite_true]

private theorem enter (x : Issue) (zero : x.input.frame.value = 0)
    (other : a ≠ x.input.frame.owner) (notSender : a ≠ x.input.frame.sender) :
    Unchanged j (site net j x).journal a := by
  cases fee : x.input.fee <;> cases opening : x.input.opening <;>
    constructor <;> simp only [site, childSite, applyStorage, start, patch, Request.credit,
      Calls.Ledger.transfer, Request.before, Invocation.enter, Opening.enter, opening, fee, zero,
      ite_eq_right other, ite_eq_right notSender, true_or, ite_true]

private theorem leave {i : Request} (keep : i.keep = true) (ok : o.exit.success = true)
    (notSender : a ≠ i.frame.sender) : Unchanged o.pending (i.settle j o) a := by
  cases fee : i.fee <;> constructor <;>
    simp only [Request.settle, Attempt.finish, keep, ok, fee, ite_true, ite_eq_right notSender]

private theorem carry {factory asset : Address} {rt : Bytes} (h : initialized j a factory asset rt)
    (code : k.ledger.code a = j.ledger.code a)
    (nonce : k.ledger.nonce a = j.ledger.nonce a)
    (current : k.ledger.state.current a = j.ledger.state.current a) :
    initialized k a factory asset rt :=
  ⟨code.trans h.1, nonce.trans h.2.1, by rw [current, h.2.2.1], by rw [current, h.2.2.2.1],
    fun scope => (h.2.2.2.2 scope).same current⟩

def Existing (net : Profile) (j k : State) :=
  ∀ a, a ≠ net.owner → j.ledger.code a ≠ [] → Unchanged j k a

def catalog (net : Profile) (j : State) := j.ledger.state.current net.owner
def add (b : DSL.AtomicFactory.Registry) (x : Issue) := FactoryAgreement.register b x.asset x.pool

/-- Receipt evidence is tied to the credited execution, including the exact
    pending journal before the fee refund. -/
structure Receipt (net : Profile) (j : State) (x : Issue) (k : State) : Prop where
  checked : ready net j x
  result : ∃ o, LocalCreate.run (x.input.credit j) x.input.frame = some o ∧
    o.pending = successFor net.runtime (site net j x) x.asset ∧
    o.exit = .returned (FactoryABI.reply x.pool.val) ∧ k = x.input.settle j o ∧
    ∃ call, o.observed = [call] ∧ FactoryAgreement.Initializes net.cfg net.owner x.pool x.asset call
  separate : x.pool ≠ net.owner
  native : Calls.precompile x.pool = false
  deployed : initialized k x.pool net.owner x.asset net.runtime
  registry : catalog net k = add (catalog net j) x
  creator : Creator net j k 1
  keeps : Existing net j k

abbrev Valid (net : Profile) := Refines net.cfg net.code net.boot net.runtime net.make

theorem receipt (cert : Valid net) (ok : advance net j x = some k) : Receipt net j x k := by
  unfold advance at ok
  split at ok <;> try contradiction
  rename_i checked
  split at ok <;> try contradiction
  rename_i o ran
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i accepted
  obtain ⟨success,maker⟩ := accepted
  cases ok
  have valid := checked
  obtain ⟨_,keep,zero,sender,owner,direct,ordinary,img,op,free,dest,other,empty,native,clean,asset,nz⟩ := valid
  have env : Registry.Setup.Adapter.Environment (site net j x) x.asset :=
    ⟨dest.symm ▸ native, by rw [dest]; exact clean, asset, nz⟩
  have m := cert (x.input.credit j) x.input.frame x.asset (by rw [Request.images,img])
    ordinary direct.symm op (by rw [book,Request.slots]; exact free) (fun _ => env)
  change FactoryLink.Matches _ _ _ _ (CreateBoot.destination (site net j x)) _ _ _ at m
  rw [dest,ran] at m
  obtain ⟨_,eq,bad|good⟩ := m
  · cases eq
    rcases bad.2 with ex | ex <;> rw [ex] at success <;> contradiction
  cases eq
  obtain ⟨call,obs,setup,out,post,store,init,_⟩ := good
  refine ⟨checked, ⟨o,ran,post,out,rfl,call,obs,owner ▸ setup⟩, owner ▸ other, native, ?_, ?_, maker, ?_⟩
  · rw [← owner]
    apply carry init <;> simp only [Request.settle, keep, Attempt.finish, success, ite_true]
  · unfold catalog add
    rw [← owner,(x.input.settled j o).2]
    simp only [keep, ite_true, Attempt.finish, success]
    unfold book at store
    rw [store,Request.slots]
  · intro a apart live
    have own : a ≠ x.input.frame.owner := owner.symm ▸ apart
    have src : a ≠ x.input.frame.sender := fun eq => live (eq ▸ sender)
    have old : a ≠ CreateBoot.destination (site net j x) := by
      rw [dest]
      exact fun eq => live (eq ▸ empty)
    refine (enter (net := net) x zero own src).trans (Unchanged.trans ?_ (leave keep success src))
    rw [post]
    exact outside own old

inductive History (net : Profile) : State → List Issue → State → Prop where
  | nil {j : State} : History net j [] j
  | cons {j k l : State} {x : Issue} {xs : List Issue} :
      Receipt net j x k → History net k xs l → History net j (x :: xs) l

structure Summary (net : Profile) (j : State) (xs : List Issue) (k : State) : Prop where
  history : History net j xs k
  pools : ∀ x ∈ xs, initialized k x.pool net.owner x.asset net.runtime
  native : ∀ x ∈ xs, Calls.precompile x.pool = false
  registry : catalog net k = xs.foldl add (catalog net j)
  creator : Creator net j k xs.length
  keeps : Existing net j k

variable {xs : List Issue}

private theorem aggregate (cert : Valid net) (live : net.runtime ≠ [])
    (ok : xs.foldlM (advance net) j = some k) : Summary net j xs k := by
  induction xs generalizing j with
  | nil =>
    cases ok
    exact ⟨.nil, by simp, by simp, rfl, ⟨rfl,rfl,rfl⟩, fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  | cons y ys ih =>
    rw [List.foldlM_cons] at ok
    change (advance net j y).bind (fun u => ys.foldlM (advance net) u) = some k at ok
    rw [Option.bind_eq_some_iff] at ok
    obtain ⟨u,h,tail⟩ := ok
    have first := receipt cert h
    have rest := ih tail
    refine ⟨.cons first rest.history, ?_, List.forall_mem_cons.mpr ⟨first.native,rest.native⟩, ?_, ?_, ?_⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | old
      · have same := rest.keeps p.pool first.separate (first.deployed.1.symm ▸ live)
        exact carry first.deployed same.code same.nonce same.current
      · exact rest.pools p old
    · rw [rest.registry,first.registry,List.foldl_cons]
    · refine ⟨rest.creator.1.trans first.creator.1, rest.creator.2.1.trans first.creator.2.1, ?_⟩
      rw [rest.creator.2.2,first.creator.2.2,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    · intro a apart img
      have old := first.keeps a apart img
      exact old.trans (rest.keeps a apart (old.code.symm ▸ img))

structure Published (net : Profile) (j : State) (xs : List Issue) (k : State)
    : Prop extends Summary net j xs k where
  unique : (xs.map Issue.pool).Nodup
  distinct : (xs.map Issue.asset).Nodup

/-- Publication installs code and storage with zero endowment. Only the
    surrounding transaction may reduce the available ETH through fees. -/
theorem Published.total (h : Published net j xs k) :
    Funds.total k.ledger.balance ≤ Funds.total j.ledger.balance := by
  have history := h.history
  clear h
  induction history with
  | nil => exact Nat.le_refl _
  | @cons j u k x xs receipt _ ih =>
    obtain ⟨o,_,post,_,rfl,_⟩ := receipt.result
    apply Nat.le_trans ih
    apply Funds.settlementOfTotal receipt.checked.1
    rw [post]
    rfl

theorem Published.small (h : Published net j xs k) (bound : Funds.total j.ledger.balance < EVM.modulus) :
    Funds.total k.ledger.balance < EVM.modulus :=
  Nat.lt_of_le_of_lt h.total bound

theorem sound (cert : Valid net) (ok : run net j xs = some k) : Published net j xs k := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i valid
  exact ⟨aggregate cert valid.1 ok, valid.2.1, valid.2.2⟩

/-- Feed the settled journal to a history checker. Evaluate the prefix once,
    so there is no need to compare two function-valued ledgers. -/
def check (net : Profile) (j : State) (xs : List Issue) (next : State → Bool) : Bool :=
  match run net j xs with
  | none => false
  | some k => next k

theorem certify {next : State → Bool} (cert : Valid net) (ok : check net j xs next = true) :
    ∃ k, run net j xs = some k ∧ Published net j xs k ∧ next k = true := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i k ran
  exact ⟨k, ran, sound cert ran, ok⟩

end Hence.IR.Auto.FactorySeries
