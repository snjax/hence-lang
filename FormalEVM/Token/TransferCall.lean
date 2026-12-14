import FormalEVM.World.TransferReceipt
import FormalEVM.World.ExecutionStorage
import FormalEVM.Token.Fixed

/-! Substitute a certified runtime at an exchange CALL. A finite scope makes
    the required storage separation explicit. The caller's current address,
    including under delegation, is both the implicit sender and spender. -/
namespace FormalEVM.Token.Fixed
open World World.Execution World.Execution.Transfer
set_option maxRecDepth 16000
set_option maxHeartbeats 460000
attribute [local irreducible] EVM.keccak EVM.methodID

def transferMethod : Request → Method
  | .transfer .. => .transfer
  | .transferFrom .. => .transferFrom

def TransferScope (keys : Scope) (p : Process) : Request → Prop
  | .transfer dst _ => Move.Layout keys p.env.owner.val dst.val
  | .transferFrom src dst _ => Move.Layout keys src.val dst.val ∧
      keys (.allowance src.val p.env.owner.val) ∧ Apart keys (.allowance src.val p.env.owner.val)

def TransferWrites (p : Process) (r : Request) (k : Nat) : Prop :=
  match r with
  | .transfer dst _ => k = balanceSlot p.env.owner.val ∨ k = balanceSlot dst.val
  | .transferFrom src dst _ => k = balanceSlot src.val ∨ k = balanceSlot dst.val ∨
      k = allowanceSlot src.val p.env.owner.val

def transferInput (r : Request) : EVM.Input := {data := r.bytes,value := 0}

def transferEnv (p : Process) (token : Address) : EVM.Storage.Env :=
  {original := p.journal.ledger.state.original token, self := token.val,
   static := p.env.readOnly, caller := p.env.owner.val}

variable {p : Process} {token : Address} {r : Request} {keys : Scope} {rest : List Nat}
  {spec : DSL.Contract} {s next : DSL.State} {out : DSL.Outcome}

private theorem first (x : Address) (tail : Bytes) :
    EVM.read 32 (EVM.write 32 x.val ++ tail) = x.val :=
  Wire.read_word _ (Nat.lt_trans x.isLt (by decide)) _

theorem transferArgs (fit : r.amount < 2^256) :
    arguments (transferMethod r) (transferInput r) = r.args := by
  cases r with
  | transfer dst n =>
    change n < 256^32 at fit
    have target : arg (transferInput (.transfer dst n)) 4 = dst.val :=
      first dst (EVM.write 32 n)
    have amount : arg (transferInput (.transfer dst n)) 36 = n := by
      change EVM.read 32 (EVM.write 32 n) = _
      rw [EVM.read_write,Nat.mod_eq_of_lt fit]
    rw [transferMethod,arguments,target,amount]
    rfl
  | transferFrom src dst n =>
    change n < 256^32 at fit
    have source : arg (transferInput (.transferFrom src dst n)) 4 = src.val :=
      first src (EVM.write 32 dst.val ++ EVM.write 32 n)
    have target : arg (transferInput (.transferFrom src dst n)) 36 = dst.val :=
      first dst (EVM.write 32 n)
    have amount : arg (transferInput (.transferFrom src dst n)) 68 = n := by
      change EVM.read 32 (EVM.write 32 n) = _
      rw [EVM.read_write,Nat.mod_eq_of_lt fit]
    rw [transferMethod,arguments,source,target,amount]
    rfl

theorem transferDecoded (fit : r.amount < 2^256) :
    Decodes (transferMethod r) (transferInput r) := by
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · rw [← (binding _).2.1]
    change _ ≤ r.bytes.length
    rw [Request.bytes_length]
    cases r <;> exact Nat.le_refl _
  · have sig : (method (transferMethod r)).toSignature = r.signature := by cases r <;> rfl
    rw [sig,r.selector]
    have front (xs ys : EVM.Bytes) :
        EVM.read xs.length (xs ++ ys) = EVM.read xs.length xs := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [EVM.read,ih]
    have bound : r.id < 256^4 := by cases r <;> simp [Request.id]
    have prefixData := front (EVM.write 4 r.id) r.payload
    rw [EVM.write_length,EVM.read_write,Nat.mod_eq_of_lt bound] at prefixData
    exact prefixData
  · rw [transferArgs fit]
    cases r with
    | transfer dst n =>
      change n < 2^256 at fit
      change (DSL.Ty.address.fits dst.val && (DSL.Ty.uint.fits n && true)) = true
      simp [DSL.Ty.fits,dst.isLt,fit]
    | transferFrom src dst n =>
      change n < 2^256 at fit
      change (DSL.Ty.address.fits src.val &&
        (DSL.Ty.address.fits dst.val && (DSL.Ty.uint.fits n && true))) = true
      simp [DSL.Ty.fits,src.isLt,dst.isLt,fit]

theorem transferCovers (fit : r.amount < 2^256) (scope : TransferScope keys p r) :
    ∀ m, Decodes m (transferInput r) → Covers keys (transferInput r) (transferEnv p token) m := by
  intro m ok
  rw [unambiguous ok (transferDecoded fit)]
  have args := transferArgs fit
  cases r <;> simp only [transferMethod,arguments,Request.args,List.cons.injEq] at args
  · rw [transferMethod,Covers,args.1]
    exact scope
  · rw [transferMethod,Covers,args.1,args.2.1]
    exact scope

theorem transferWrite (fit : r.amount < 2^256) (k : Nat) :
    Writable (transferInput r) (transferEnv p token) k ↔ TransferWrites p r k := by
  have ok := transferDecoded fit
  have method (m : Method) : Decodes m (transferInput r) ↔ m = transferMethod r :=
    ⟨fun other => unambiguous other ok, fun eq => eq.symm ▸ ok⟩
  have args := transferArgs fit
  cases r <;> simp only [transferMethod,arguments,Request.args,List.cons.injEq] at args
  · simp [Writable,method,transferMethod,args.1,transferEnv,TransferWrites]
  · simp [Writable,method,transferMethod,args.1,args.2.1,transferEnv,TransferWrites]

/-- One price and result for all gas budgets. A static exception burns
    its entire grant; a revert can return both data and unspent gas. -/
structure TransferBill where
  cost : Nat
  need : Nat
  exit : Exit
  post : EVM.Storage.State

def TransferBill.answer (bill : TransferBill) (p : Process) (token : Address) (gas : Nat) :
    Outcome :=
  if gas < bill.need then ⟨Transfer.entry p token,.exception,0,[]⟩
  else ⟨patch (Transfer.entry p token) token bill.post,bill.exit,
    if bill.exit = .exception then 0 else gas-bill.cost,[]⟩

inductive TransferEffect (keys : Scope) (p : Process) (token : Address) (r : Request)
    (s : DSL.State) : DSL.Outcome → DSL.State → TransferBill → Prop where
  | commit {post : EVM.Storage.State} {trace : List DSL.Effect} {next : DSL.State}
      {cost need : Nat}
      (logs : Trace (transferEnv p token) (project p.journal token) trace post.logs)
      (rep : Represents keys post next)
      (frame : ∀ k, ¬ TransferWrites p r k → post.current k = p.journal.ledger.state.current token k)
      (priced : cost ≤ need) :
      TransferEffect keys p token r s ⟨.success 1,trace⟩ next
        ⟨cost,need,.returned (EVM.write 32 1),post⟩
  | revert {failure : DSL.Failure} {data : Bytes} {cost need : Nat}
      (wire : ErrorData failure data) (priced : cost ≤ need) :
      TransferEffect keys p token r s ⟨.failure failure,[]⟩ s
        ⟨cost,need,.reverted data,project p.journal token⟩
  | readonly (static : p.env.readOnly = true) :
      TransferEffect keys p token r s ⟨.failure .staticViolation,[]⟩ s
        ⟨0,0,.exception,project p.journal token⟩

def transferContext (p : Process) (r : Request) (s : DSL.State) : DSL.Context :=
  {args := r.args,sender := p.env.owner.val,static := p.env.readOnly,read := s}

structure TransferReport (spec : DSL.Contract) (keys : Scope) (p : Process) (token : Address)
    (r : Request) (s : DSL.State) (out : DSL.Outcome) (next : DSL.State) (bill : TransferBill) : Prop where
  rule : ∀ o t, spec.admits r.signature.name (transferContext p r s) [] o t ↔ o = out ∧ t = next
  effect : TransferEffect keys p token r s out next bill
  executes : ∀ gas, run (Transfer.entry p token) {child p token r with gas} =
    some (bill.answer p token gas)

private theorem realize (native : Calls.precompile token = false)
    (fit : r.amount < 2^256)
    (receipt : ReceiptFor (p.journal.ledger.code token) keys .bool (transferInput r)
      (transferEnv p token) (project p.journal token) s out next) :
    ∃ bill, TransferEffect keys p token r s out next bill ∧
      ∀ gas, run (Transfer.entry p token) {child p token r with gas} =
        some (bill.answer p token gas) := by
  have observed : ∀ gas result a,
      EVM.Storage.run (p.journal.ledger.code token) (transferInput r) (transferEnv p token)
        gas (project p.journal token) = result →
      observe (Transfer.entry p token) token result = some a →
      run (Transfer.entry p token) {child p token r with gas} = some a :=
    fun gas _ _ body seen => (of_storage (f := {child p token r with gas})
      (j := Transfer.entry p token) native body seen).1
  cases receipt with
  | commit encoded logs rep keeps priced exec =>
    cases encoded
    have frame := fun (k : Nat) (outside : ¬TransferWrites p r k) =>
      keeps k (fun inside => outside ((transferWrite fit k).mp inside))
    refine ⟨_,.commit logs rep frame priced,?_⟩
    intro gas
    apply observed _ _ _ (exec gas)
    rw [TransferBill.answer]
    split
    · change observe (Transfer.entry p token) token
        (.exception,project (Transfer.entry p token) token) = _
      simp [observe,Pure.observed]
    · rfl
  | revert wire priced exec =>
    refine ⟨_,.revert wire priced,?_⟩
    intro gas
    apply observed _ _ _ (exec gas)
    rw [TransferBill.answer]
    split
    · change observe (Transfer.entry p token) token
        (.exception,project (Transfer.entry p token) token) = _
      simp [observe,Pure.observed]
    · rfl
  | readonly static exec =>
    refine ⟨_,.readonly static,?_⟩
    intro gas
    exact observed _ _ _ (exec gas) rfl

/-- Bind both external method invocations to the installed image rather
    than requiring a theorem about a chosen post-state of the token. -/
theorem transferCall
    (cert : Runtime spec (p.journal.ledger.code token)) (native : Calls.precompile token = false)
    (valid : Reachable spec s) (rep : Represents keys (project p.journal token) s)
    (fit : r.amount < 2^256) (scope : TransferScope keys p r) :
    ∃ out next bill, TransferReport spec keys p token r s out next bill := by
  have ok := transferDecoded fit
  rcases cert keys (transferInput r) (transferEnv p token) _ s valid p.env.owner.isLt rep
      (transferCovers fit scope) with ⟨bad,_⟩ | ⟨m,decoded,_,out,next,rule,receipt⟩
  · exact False.elim (bad _ ok)
  obtain rfl := unambiguous ok decoded
  have eq : (method (transferMethod r)).toSignature = r.signature := by cases r <;> rfl
  rw [show (method (transferMethod r)).output = .bool by cases r <;> rfl] at receipt
  obtain ⟨bill,eff,exec⟩ := realize native fit receipt
  refine ⟨out,next,bill,?_,eff,exec⟩
  unfold Admits at rule
  rw [transferArgs fit,show (method (transferMethod r)).name = r.signature.name from
    congrArg DSL.Signature.name eq] at rule
  exact rule

end FormalEVM.Token.Fixed
