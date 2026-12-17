import FormalEVM.DSL.Check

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

inductive Operation where
  | lookup (token : Nat)
  | create (token : Nat)
  deriving Repr, DecidableEq

abbrev Registry := Nat → Nat
def initial : Registry := fun _ => 0

inductive Plan where
  | found (addr : Nat)
  | deploy (token : Nat)
  deriving Repr, DecidableEq

/-- Guards for a decoded operation. A missing token is represented by zero. -/
def plan (book : Registry) : Operation → Option Plan
  | .lookup token => some (.found (book token))
  | .create token =>
    if token != 0 && book token == 0 then some (.deploy token) else none

/-- Only a successful, nonpayable setup may precede publication. The ABI
    adapter validates the wire format of this interaction. -/
inductive Effect where
  | deployed (addr : Nat)
  | setup (target token : Nat)
  deriving Repr, DecidableEq

def commit (book : Registry) (op : Operation) (effects : List Effect) :
    Option (Registry × Nat) := do
  match ← plan book op, effects with
  | .found addr, [] => return (book, addr)
  | .deploy token, [.deployed addr, .setup target arg] =>
    guard (addr != 0 && Ty.address.fits addr && target == addr && arg == token)
    return ((fun key => if key == token then addr else book key), addr)
  | _, _ => none

end FormalEVM.DSL.AtomicFactory
