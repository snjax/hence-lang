import FormalEVM.DSL.Check
import FormalEVM.EVM.Keccak

/-! Atomic creation and registration of a linked exchange. The template and
    the choice of a fresh address belong to the deployment proof. -/
namespace FormalEVM.DSL.AtomicFactory

structure Config where
  lookup : String
  create : String
  setup : String
  deriving Repr, DecidableEq

def Config.market : Config := ⟨"getExchange", "createExchange", "setup"⟩
abbrev market := Config.market

def Config.lookupABI (cfg : Config) : Signature := ⟨cfg.lookup, [.address], .address, .view⟩
def Config.createABI (cfg : Config) : Signature := ⟨cfg.create, [.address], .address, .nonpayable⟩
def Config.setupABI (cfg : Config) : Signature := ⟨cfg.setup, [.address], .unit, .nonpayable⟩

def selector (sig : Signature) : Nat := EVM.methodID sig.canonical

def valid (cfg : Config) : Bool :=
  let signatures := [cfg.lookupABI, cfg.createABI, cfg.setupABI]
  -- Only methods on the same contract participate in one dispatch table.
  signatures.all Signature.valid && selector cfg.lookupABI != selector cfg.createABI

inductive Operation where
  | lookup (token : Nat)
  | create (token : Nat)
  deriving Repr, DecidableEq

/-- The selector and the address must be complete. A zero address is a valid
    ABI argument even if the operation will subsequently reject it. -/
def decode (cfg : Config) (data : EVM.Bytes) (value : Nat) : Option Operation :=
  let token := EVM.read 32 (data.drop 4)
  let tag := EVM.read 4 data
  if value = 0 ∧ 36 ≤ data.length ∧ Ty.address.fits token ∧ valid cfg then
    if tag = selector cfg.lookupABI then some (.lookup token)
    else if tag = selector cfg.createABI then some (.create token)
    else none
  else none

def setupData (cfg : Config) (token : Nat) : EVM.Bytes :=
  EVM.write 4 (selector cfg.setupABI) ++ EVM.write 32 token

def reply (addr : Nat) : EVM.Bytes := EVM.write 32 addr

abbrev Registry := Nat → Nat
def initial : Registry := fun _ => 0

inductive Plan where
  | found (addr : Nat)
  | deploy (setup : EVM.Bytes)
  deriving Repr, DecidableEq

/-- Guards for a decoded operation. A missing token is represented by zero. -/
def plan (cfg : Config) (book : Registry) : Operation → Option Plan
  | .lookup token => some (.found (book token))
  | .create token =>
    if token != 0 && book token == 0 then some (.deploy (setupData cfg token)) else none

/-- A deployed address denotes a successful creation with nonempty runtime.
    A failed setup has no answer. The child proof rules out nested callbacks. -/
inductive Effect where
  | deployed (addr : Nat)
  | call (target value : Nat) (data : EVM.Bytes) (answer : Option EVM.Bytes)
  deriving Repr, DecidableEq

/-- Only these complete sequences can commit. On failure the original book
    remains in force and the deployment itself must be rolled back. -/
def commit (cfg : Config) (book : Registry) (op : Operation) (effects : List Effect) :
    Option (Registry × EVM.Bytes) := do
  match op, ← plan cfg book op, effects with
  | .lookup _, .found addr, [] => return (book, reply addr)
  | .create token, .deploy setup, [.deployed addr, .call target 0 data (some [])] =>
    guard (addr != 0 && Ty.address.fits addr && target == addr && data == setup)
    return ((fun key => if key == token then addr else book key), reply addr)
  | _, _, _ => none

/-- The complete rule for a successful request, including its ABI boundary. -/
def transition (cfg : Config) (book : Registry) (data : EVM.Bytes) (value : Nat)
    (effects : List Effect) : Option (Registry × EVM.Bytes) := do
  commit cfg book (← decode cfg data value) effects

end FormalEVM.DSL.AtomicFactory
