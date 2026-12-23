import Hence.EVM.Storage

/- Cancun creation transactions. Inputs assume successful signature, nonce,
   balance, fee and block validation and no address collision. The fresh
   address is supplied by the caller. We project to the new account and
   logs, not sender nonce or ETH settlement. An invalid envelope yields
   no receipt. An exceptional halt consumes the entire transaction budget.

   https://github.com/ethereum/execution-specs/blob/ab54779a204ea3929bdb62ea5f5e940dce11508b/src/ethereum/forks/cancun/transactions.py
   https://github.com/ethereum/execution-specs/blob/ab54779a204ea3929bdb62ea5f5e940dce11508b/src/ethereum/forks/cancun/vm/interpreter.py
   https://github.com/ethereum/execution-specs/blob/ab54779a204ea3929bdb62ea5f5e940dce11508b/src/ethereum/forks/cancun/vm/gas.py -/
namespace Hence.EVM.Deployment

abbrev AccessList := List (Nat × List Nat)

def base (init : Bytes) : Nat :=
  21000 + 32000 + 2 * words init.length +
    init.foldl (fun acc b => acc + if b = 0 then 4 else 16) 0

/-- Duplicates are paid for even though a key is only warmed once. -/
def accessFee (access : AccessList) : Nat :=
  access.foldl (fun cost pair => cost + 2400 + 1900 * pair.2.length) 0

def initial (addr : Nat) (access : AccessList) : Storage.State :=
  {warm := fun k => access.any (fun pair => pair.1 == addr && pair.2.contains k)}

def validCode (code : Bytes) : Bool := code.length ≤ 24576 && code.head? != some 0xef
def deposit (code : Bytes) := 200 * code.length

inductive Receipt where
  | invalid
  | exception (gasUsed : Nat)
  | reverted (data : Bytes) (gasUsed : Nat)
  | created (code : Bytes) (post : Storage.State) (gasUsed : Nat)
  | unsupported

/-- A failed deposit discards all storage writes, logs and refund credits. -/
def finish (gas : Nat) : Storage.Outcome → Receipt
  | (.done false code left,post) =>
    if validCode code ∧ deposit code ≤ left then
      let used := gas - (left - deposit code)
      .created code post (used - Storage.cappedRefund used post.refund)
    else .exception gas
  | (.done true data left,_) => .reverted data (gas-left)
  | (.exception,_) => .exception gas
  | (.unsupported,_) => .unsupported

def run [H : Hash] (init : Bytes) (sender addr value gas : Nat) (access : AccessList) : Receipt :=
  let intrinsic := base init + accessFee access
  if 49152 < init.length ∨ gas < intrinsic then .invalid
  else finish gas (Storage.run init ⟨[],value⟩ {caller := sender, self := addr}
    (gas-intrinsic) (initial addr access))

/-- Receipt predicted when the initcode itself always has a fixed successful
    path and the projected state has no positive refund credit. -/
def install (gas intrinsic total : Nat) (code : Bytes) (post : Storage.State) : Receipt :=
  if gas < intrinsic then .invalid
  else if gas < total then .exception gas
  else .created code post total

def reject (gas intrinsic total : Nat) (data : Bytes) : Receipt :=
  if gas < intrinsic then .invalid
  else if gas < total then .exception gas
  else .reverted data total

variable {init code data : Bytes} {sender addr value cost : Nat} {access : AccessList}
  [H : Hash]
         {post : Storage.State}

theorem success (small : init.length ≤ 49152) (valid : validCode code = true)
    (refund : post.refund = 0)
    (body : ∀ budget, Storage.run init ⟨[],value⟩ {caller := sender, self := addr}
      budget (initial addr access) = if budget < cost then (.exception,initial addr access)
      else (.done false code (budget-cost),post)) (gas : Nat) :
    run init sender addr value gas access = install gas (base init + accessFee access)
      (base init + accessFee access + cost + deposit code) code post := by
  unfold run install
  simp only [Nat.not_lt_of_ge small,false_or]
  split
  · rfl
  rw [body]
  split
  · rw [ite_eq_left (by omega)]; rfl
  rw [finish,valid,refund]
  split
  · rw [ite_eq_right (by omega)]
    simp [Storage.cappedRefund]
    omega
  · next missing =>
      have h : ¬deposit code ≤ gas - (base init + accessFee access) - cost := fun ok => missing ⟨rfl,ok⟩
      rw [ite_eq_left (by omega)]

theorem reversion (small : init.length ≤ 49152)
    (body : ∀ budget, Storage.run init ⟨[],value⟩ {caller := sender,self := addr}
      budget (initial addr access) = if budget < cost then (.exception,initial addr access)
      else (.done true data (budget-cost),initial addr access)) (gas : Nat) :
    run init sender addr value gas access = reject gas (base init + accessFee access)
      (base init + accessFee access + cost) data := by
  unfold run reject
  simp only [Nat.not_lt_of_ge small,false_or]
  split
  · rfl
  rw [body]
  split
  · rw [ite_eq_left (by omega)]; rfl
  rw [finish,ite_eq_right (by omega)]
  congr 1
  omega

end Hence.EVM.Deployment
