import FormalEVM.DSL.Conservation

/- The nine LP methods of the V1 exchange after setup. The exchange owns
   mint and burn. No LP operation can change the supply or the reserves.
   Historical name and symbol are single right-padded bytes32 words.
   The Nat model uses one word for uint256 and
   bytes32 outputs. Neither output type affects selectors. The ABI projection retains the different output names. -/
namespace FormalEVM.DSL.LP

def nameWord : Nat := 0x556e697377617020563100000000000000000000000000000000000000000000
def symbolWord : Nat := 0x554e492d56310000000000000000000000000000000000000000000000000000

def supply (s : State) := s (.scalar "shares")
def balance (s : State) (owner : Nat) := s (.field "units" owner)
def allowance (s : State) (owner spender : Nat) := s (.relation "limit" owner spender)

structure Valid (s : State) : Prop where
  issued : FieldTotal s "units" (supply s)
  fits : supply s < 2^256
  limits : ∀ owner spender, allowance s owner spender < 2^256

theorem Valid.balance {s : State} (h : Valid s) (owner : Nat) : balance s owner < 2^256 :=
  Nat.lt_of_le_of_lt (h.issued.bound owner) h.fits

def transfer (s : State) (src dst n : Nat) : State :=
  move s (.field "units" src) (.field "units" dst) n

def approve (s : State) (owner spender n : Nat) : State :=
  replace s (.relation "limit" owner spender) n

/-- No special sentinel for an unlimited approval in this version. -/
def spend (s : State) (src dst caller n : Nat) : State :=
  approve (transfer s src dst n) src caller (allowance s src caller - n)

inductive View where
  | name | symbol | decimals | totalSupply | balanceOf (owner : Nat) | allowance (owner spender : Nat)
  deriving Repr, DecidableEq

def View.method : View → String
  | .name => "name"
  | .symbol => "symbol"
  | .decimals => "decimals"
  | .totalSupply => "totalSupply"
  | .balanceOf _ => "balanceOf"
  | .allowance .. => "allowance"

def View.args : View → List Nat
  | .balanceOf owner => [owner]
  | .allowance owner spender => [owner,spender]
  | _ => []

def View.output : View → String
  | .name | .symbol => "bytes32"
  | _ => "uint256"

def View.value (s : State) : View → Nat
  | .name => nameWord
  | .symbol => symbolWord
  | .decimals => 18
  | .totalSupply => supply s
  | .balanceOf owner => balance s owner
  | .allowance owner spender => LP.allowance s owner spender

def View.Valid (v : View) : Prop := ∀ a ∈ v.args, a < 2^160

def read (name : String) (inputs : List Ty) (e : Expr) : Method :=
  {name,inputs,output := .uint,mutability := .view,result := e}

def log (name : String) (a b n : Expr) : Rule :=
  ⟨[],.emit ⟨name,[.address,.address,.uint],[a,b,n]⟩⟩

def movement (src dst n : Expr) : List Rule :=
  [⟨[],.check .sender⟩,⟨[],.check src⟩,⟨[],.check dst⟩,⟨[],.check n⟩,
   ⟨[],.require (.le n (.field "units" src)) none⟩,
   ⟨[],.write (.field "units" src) .unknown⟩,⟨[],.write (.field "units" dst) (.credit n)⟩]

def transferMethod : Method :=
  {name := "transfer", inputs := [.address,.uint], output := .bool, mutability := .nonpayable,
   body := movement .sender (.arg 0) (.arg 1) ++ [log "Transfer" .sender (.arg 0) (.arg 1)],
   result := .boolean true}

def approveMethod : Method :=
  {name := "approve", inputs := [.address,.uint], output := .bool, mutability := .nonpayable,
   body := [⟨[],.check .sender⟩,⟨[],.write (.relation "limit" .sender (.arg 0)) (.assign (.arg 1))⟩,
     log "Approval" .sender (.arg 0) (.arg 1)], result := .boolean true}

def transferFromMethod : Method :=
  let k := Expr.relation "limit" (.arg 0) .sender
  {name := "transferFrom", inputs := [.address,.address,.uint], output := .bool,
   mutability := .nonpayable, body := movement (.arg 0) (.arg 1) (.arg 2) ++
     [⟨[],.require (.le (.arg 2) k) none⟩,⟨[],.write k (.debit (.arg 2))⟩,
      log "Transfer" (.arg 0) (.arg 1) (.arg 2)], result := .boolean true}

def contract : Contract :=
  {name := "LiquidityToken", scalars := ["shares"], fields := ["units"], relations := ["limit"],
   invariants := [.sum "units" (.scalar "shares")],
   events := ["Transfer","Approval"].map fun name =>
     ⟨name,[.address,.address,.uint],[true,true,false]⟩,
   methods := [read "name" [] (.lit nameWord),read "symbol" [] (.lit symbolWord),
     read "decimals" [] (.lit 18),read "totalSupply" [] (.scalar "shares"),
     read "balanceOf" [.address] (.field "units" (.arg 0)),
     read "allowance" [.address,.address] (.relation "limit" (.arg 0) (.arg 1)),
     transferMethod,approveMethod,transferFromMethod]}

theorem valid : contract.valid = true := by decide +kernel

theorem invariant_iff {s : State} :
    contract.invariant s ↔ FieldTotal s "units" (supply s) := by
  simp [Contract.invariant,contract,Invariant.holdsAt,Expr.eval,supply]

def failed (reason : Failure) (s : State) : Outcome × State :=
  (⟨.failure reason,[]⟩,s)

def sent (src dst n : Nat) : Outcome := ⟨.success 1,[.log "Transfer" [src,dst,n]]⟩

def sendResult (s : State) (src dst n : Nat) (static : Bool) : Outcome × State :=
  if n > balance s src then failed .empty s
  else if static then failed .staticViolation s
  else (sent src dst n,transfer s src dst n)

def approveResult (s : State) (owner spender n : Nat) (static : Bool) : Outcome × State :=
  if static then failed .staticViolation s
  else (⟨.success 1,[.log "Approval" [owner,spender,n]]⟩,approve s owner spender n)

/-- The historical exchange first updates balances, then deducts the
    allowance. A static call stops at the first attempted write. -/
def spendResult (s : State) (src dst caller n : Nat) (static : Bool) : Outcome × State :=
  if n > balance s src then failed .empty s
  else if static then failed .staticViolation s
  else if n > allowance s src caller then failed .empty s
  else (sent src dst n,spend s src dst caller n)

end FormalEVM.DSL.LP
