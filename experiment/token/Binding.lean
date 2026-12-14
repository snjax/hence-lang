import token.Equations

namespace Fixed.Certificate
open Protocol FixedToken
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def invalid : Answer Key := { fault := some .invalid, value := .unit }

-- This case split is eliminated by the binding proof below.
def meaning (e : Env) (b : Book) : Request → Answer Key
  | .invalid => invalid
  | .name => FixedToken.name (context e b)
  | .symbol => symbol (context e b)
  | .decimals => decimals (context e b)
  | .totalSupply => totalSupply (context e b)
  | .balanceOf a => balanceOf (context e b) ⟨a⟩
  | .allowance o s => allowance (context e b) ⟨o⟩ ⟨s⟩
  | .approve s n => approve (context e b) ⟨s⟩ n
  | .transfer d n => transfer (context e b) ⟨d⟩ n
  | .transferFrom s d n => transferFrom (context e b) ⟨s⟩ ⟨d⟩ n

def invoke (e : Env) (b : Book) (entry : ABI.Entry) :=
  match endpoints.find? (fun x => x.entry.signature == entry.signature) with
  | none => invalid
  | some ep => ep.invoke (context e b) e.input.load

def table (e : Env) (b : Book) :=
  Dispatch.erc20.plan.ms.zip (ABI.Token.functions.map fun row => invoke e b row.1)

-- Each ABI entry selects the correct generated function and every offset.
theorem binding (e : Env) (b : Book) :
    table e b = Dispatch.erc20.plan.ms.map (fun m => (m, meaning e b (parse e.input m.sel))) := by
  rfl

def dispatch (e : Env) (b : Book) : Answer Key :=
  match (table e b).find? (fun p => e.input.sig == p.1.sel) with
  | some (m,r) => if Dispatch.valid e.input m then r else invalid
  | none => invalid

theorem dispatch_eq (e : Env) (b : Book) :
    dispatch e b = meaning e b (decode e.input) := by
  unfold dispatch decode lookup
  rw [binding, List.find?_map]
  generalize Dispatch.erc20.plan.ms = ms
  change (match (ms.find? (fun m => e.input.sig == m.sel)).map
    (fun m => (m, meaning e b (parse e.input m.sel))) with
    | some (m,r) => if Dispatch.valid e.input m then r else invalid
    | none => invalid) = _
  cases ms.find? (fun m => e.input.sig == m.sel) with
  | none => rfl
  | some m => by_cases h : Dispatch.valid e.input m <;> simp [h,meaning]

-- Numeric identifiers are separately certified in token/ABI.lean.
def tag (a : ABI.Entry) : Nat :=
  if a.signature == ABI.Token.ERC20InvalidReceiver.signature then invalidReceiver else
  if a.signature == ABI.Token.ERC20InvalidSender.signature then invalidSender else
  if a.signature == ABI.Token.ERC20InvalidApprover.signature then invalidApprover else
  if a.signature == ABI.Token.ERC20InvalidSpender.signature then invalidSpender else
  if a.signature == ABI.Token.ERC20InsufficientBalance.signature then insufficientBalance else
  if a.signature == ABI.Token.ERC20InsufficientAllowance.signature then insufficientAllowance else
  if a.signature == ABI.Token.Transfer.signature then transferTopic else
  if a.signature == ABI.Token.Approval.signature then approvalTopic else
  0

def logOf (self : Nat) (r : Notice) : Log :=
  ⟨self,tag r.entry :: r.args.take 2, (r.args.drop 2).flatMap word⟩

def encode : Result → Bytes
  | .unit => runtime
  | .integer n => word n
  | .text s => stringABI s
  | .boolean v => word (if v then 1 else 0)

def report (self : Nat) (a : Answer Key) : Reply :=
  match a.fault with
  | some .invalid => .revert []
  | some .forbidden => .forbidden
  | some (.error r) => .revert (r.args.foldl (fun acc v => acc ++ word v) (selector (tag r.entry)))
  | none => .ok (encode a.value) (a.logs.map (logOf self)) []

def erase : Reply → Reply
  | .ok data logs _ => .ok data logs []
  | .revert data => .revert data
  | .forbidden => .forbidden

theorem observations (e : Env) (b : Book) (q : Request) :
    report e.self (meaning e b q) = erase (spec e b q) := by
  cases q <;> try rfl
  case' transfer d n => by_cases hn : n = 0
  case' transferFrom s d n =>
    by_cases inf : allow b s e.caller = ERC20.unlimited <;>
      by_cases hn : n = 0 <;> cases st : e.static
  all_goals
    simp only [spec,payment]
    repeat' split
    all_goals
      simp_all [meaning,approve,transfer,transferFrom,move,context,read,Rules.combine,
        Protocol.change,Protocol.emit,Protocol.guard,answer,zero,FixedToken.unlimited,ERC20.unlimited,
        ← Nat.not_lt, Option.or]
      try rfl


theorem no_fault (e : Env) (b : Book) (q : Request) :
    (meaning e b q).fault = none ↔ Enabled e b q := by
  calc
    _ ↔ (report e.self (meaning e b q)).success := by
      unfold report
      cases (meaning e b q).fault with
      | none => simp [Reply.success]
      | some f => cases f <;> simp [Reply.success]
    _ ↔ (spec e b q).success := by rw [observations]; cases spec e b q <;> rfl
    _ ↔ _ := successful e b q

#print axioms completeABI
#print axioms dispatch_eq
#print axioms observations
end Fixed.Certificate
