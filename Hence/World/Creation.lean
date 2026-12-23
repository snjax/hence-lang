import Hence.World.Reject
import Hence.EVM.Deployment

/-! Creation for local constructors using block context. As in EVM.Deployment,
    assume a fresh address. Supply initcode as the executing image and empty
    calldata. The certified paths never inspect this account's external code,
    enter a child, or inspect balances or other accounts. -/
namespace Hence.World.Execution.Creation
open EVM.Deployment

variable [H : EVM.Hash]

structure Request where
  now : Fin EVM.modulus
  sender : Address
  addr : Address
  value : Nat
  gas : Nat
  access : AccessList

def journal (c : Bytes) (r : Request) : State :=
  { ledger := { state := {timestamp := r.now}
                code := fun a => if r.addr = a then c else [] }
    warmSlot := fun a => (initial a.val r.access).warm }

def intrinsic (c : Bytes) (r : Request) := base c + accessFee r.access

def beginFrame (c : Bytes) (r : Request) : Process :=
  start (journal c r) ⟨r.addr,r.addr,r.sender,r.value,[],r.gas - intrinsic c r,false⟩

def settle (r : Request) : Option Outcome → Receipt
  | some ⟨j,.returned code,left,[]⟩ =>
    finish r.gas (.done false code left,project j r.addr)
  | some ⟨j,.reverted data,left,[]⟩ =>
    finish r.gas (.done true data left,project j r.addr)
  | some ⟨_,.exception,_,[]⟩ => .exception r.gas
  | _ => .unsupported

def run (c : Bytes) (r : Request) : Receipt :=
  if 49152 < c.length ∨ r.gas < intrinsic c r then .invalid
  else settle r (eval (journal c r) (beginFrame c r))

/-- No journal changes or observations are permitted before the writes. -/
def Segment (c : Bytes) (r : Request) (cost : Nat) (cpu : EVM.Frame) :=
  Gate.Linear (beginFrame c r) cost (next (beginFrame c r) cost cpu (journal c r))

variable {c rt m : Bytes} {r : Request} {k g pc need : Nat} {a b : EVM.Frame}
  {s : EVM.Storage.State} {xs : List Nat}

omit H in
theorem image_eq (c : Bytes) (r : Request) : image (beginFrame c r) = c := by
  change (if r.addr = r.addr then c else []) = c
  simp

theorem Segment.pure (r : Request) (h : EVM.Path c ⟨[],r.value⟩ {} k a) :
    Segment c r k a := by
  apply Gate.Linear.pure (p := beginFrame c r)
  rw [image_eq]
  exact h

theorem Segment.thenPure (p : Segment c r k a) (h : EVM.Path c ⟨[],r.value⟩ a g b) :
    Segment c r (k+g) b := by
  let q := next (beginFrame c r) k a (journal c r)
  have tail : EVM.Path (image q) (Pure.input q.env) q.cpu g b := by
    rw [show image q = c from image_eq c r]; exact h
  simpa only [Segment,q,next,Nat.sub_sub,journal] using Gate.Linear.trans p (Gate.Linear.pure tail)

theorem Segment.timestamp (p : Segment c r k ⟨pc,[],m⟩)
    (op : (c[pc]?.getD 0).toNat = 0x42) :
    Segment c r (k+2) ⟨pc+1,[r.now.val],m⟩ := by
  let q := next (beginFrame c r) k ⟨pc,[],m⟩ (journal c r)
  have step := step_timestamp (p := q) (by
    unfold opcode; rw [show image q = c from image_eq c r]; exact op)
  have last := Gate.Linear.step step (by decide) (by change 1 ≤ 1024; decide)
  simpa only [Segment,q,next,Nat.sub_sub,journal] using Gate.Linear.trans p last

theorem Segment.reject (path : Segment c r k ⟨pc,xs,m⟩)
    (arm : Gate.Deny c pc) (lim : xs.length ≤ 1022) (small : c.length ≤ 49152) :
    run c r = EVM.Deployment.reject r.gas (intrinsic c r) (intrinsic c r + (k+5)) [] := by
  let q := next (beginFrame c r) k ⟨pc,xs,m⟩ (journal c r)
  have deny : Gate.Deny (image q) pc := by rw [show image q = c from image_eq c r]; exact arm
  have stop := deny.linear path (s := xs) (m := m) rfl lim (journal c r)
  unfold run EVM.Deployment.reject
  simp only [Nat.not_lt_of_ge small,false_or]
  split
  · rfl
  rw [stop,Gate.rejected]
  change (settle r (if r.gas - intrinsic c r < k+5 then _ else _)) = _
  split
  · rw [ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega)]
    change Receipt.reverted [] (r.gas - (r.gas - intrinsic c r - (k+5))) = _
    congr 1
    omega

/-- Gas for SSTORE includes a minimum stipend. The code deposit may
    cover that minimum without any extra charge on successful creation. -/
theorem Segment.install (path : Segment c r k a)
    (small : c.length ≤ 49152) (valid : validCode rt = true)
    (zero : s.refund = 0) (lim : need ≤ g + deposit rt)
    (stores : EVM.Storage.Path c ⟨[],r.value⟩ {caller := r.sender.val,self := r.addr.val}
      a (initial r.addr.val r.access) g need b s)
    (ret : EVM.step c ⟨[],r.value⟩ b = .halt 0 false rt) :
    run c r = EVM.Deployment.install r.gas (intrinsic c r)
      (intrinsic c r + (k + g) + deposit rt) rt s := by
  let q := next (beginFrame c r) k a (journal c r)
  have st : EVM.Storage.Path (image q) (Pure.input q.env) (context q.journal q.env)
      q.cpu (project q.journal q.env.owner) g need b s := by
    rw [show image q = c from image_eq c r]
    exact stores
  have bound := stores.cost_le_need
  unfold run EVM.Deployment.install
  simp only [Nat.not_lt_of_ge small,false_or]
  split
  · rfl
  by_cases low : r.gas - intrinsic c r < k
  · rw [Gate.Linear.low path low,ite_eq_left (by omega)]; rfl
  rw [Gate.Linear.paid path (Nat.le_of_not_gt low)]
  by_cases short : r.gas - intrinsic c r - k < need
  · rw [storage_short st short,ite_eq_left (by omega)]; rfl
  rw [eval_storage st (Nat.le_of_not_gt short)]
  let t := applyStorage q g b s
  have endStep : EVM.step (image t) (Pure.input t.env) t.cpu = .halt 0 false rt := by
    rw [show image t = c from image_eq c r]
    exact ret
  rw [halt (halt_pure endStep (Nat.zero_le _))]
  change finish r.gas (.done false rt (r.gas - intrinsic c r - k - g - 0),
    project (patch (journal c r) r.addr s) r.addr) = _
  rw [project_patch,Nat.sub_zero,finish,valid,zero]
  split
  · rw [ite_eq_right (by omega)]
    simp [EVM.Storage.cappedRefund]
    omega
  · next missing =>
    have h : ¬deposit rt ≤ r.gas - intrinsic c r - k - g := fun ok => missing ⟨rfl,ok⟩
    rw [ite_eq_left (by omega)]

end Hence.World.Execution.Creation
