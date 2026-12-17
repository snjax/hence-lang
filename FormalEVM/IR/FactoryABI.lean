import FormalEVM.DSL.AtomicFactory
import FormalEVM.EVM.Keccak

/-! ABI adapter for the typed factory specification. Decoding rejects
    noncanonical addresses but permits extra trailing calldata. -/
namespace FormalEVM.IR.FactoryABI
open DSL DSL.AtomicFactory

def selector (sig : Signature) : Nat := EVM.methodID sig.canonical

def valid (cfg : Config) : Bool :=
  let signatures := [cfg.lookupABI, cfg.createABI, cfg.setupABI]
  -- Only methods on the same contract participate in one dispatch table.
  signatures.all Signature.valid && selector cfg.lookupABI != selector cfg.createABI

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

inductive WireEffect where
  | deployed (addr : Nat)
  | call (target value : Nat) (data : EVM.Bytes) (answer : Option EVM.Bytes)
  deriving Repr, DecidableEq

def unpack (cfg : Config) : WireEffect → Option Effect
  | .deployed addr => some (.deployed addr)
  | .call target 0 data (some []) => do
    let token := EVM.read 32 (data.drop 4)
    guard (Ty.address.fits token && data == setupData cfg token)
    return .setup target token
  | _ => none

def transition (cfg : Config) (book : Registry) (data : EVM.Bytes) (value : Nat)
    (effects : List WireEffect) : Option (Registry × EVM.Bytes) := do
  let (next, addr) ← commit book (← decode cfg data value) (← effects.mapM (unpack cfg))
  return (next, reply addr)

end FormalEVM.IR.FactoryABI
