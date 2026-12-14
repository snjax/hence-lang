import FormalEVM.DSL.Service.Semantics

/-! An immutable registry for two token / market pairs. A lookup of an
    unlisted token returns zero. Setup must reach the registered market
    and complete normally. The target ABI has no return values. -/
namespace FormalEVM.Registry
open DSL DSL.Service

structure Config where
  tokenA : Fin (2^160)
  tokenB : Fin (2^160)
  poolA : Fin (2^160)
  poolB : Fin (2^160)
  deriving DecidableEq

def Config.Valid (c : Config) : Prop :=
  [c.tokenA,c.tokenB,c.poolA,c.poolB].Nodup ∧
  10 < c.tokenA.val ∧ 10 < c.tokenB.val ∧ 10 < c.poolA.val ∧ 10 < c.poolB.val

instance (c : Config) : Decidable c.Valid := by unfold Config.Valid; infer_instance

def Config.lookup (c : Config) (token : Nat) : Fin (2^160) :=
  if token = c.tokenA.val then c.poolA else if token = c.tokenB.val then c.poolB else 0

/-- Both methods use the same immutable table. -/
private def route (c : Config) (found : Nat → Body) (absent : Body) : Body :=
  .branch [] (.eq (.arg 0) (.addr c.tokenA.val)) (found c.poolA.val) <|
  .branch [] (.eq (.arg 0) (.addr c.tokenB.val)) (found c.poolB.val) absent

def setupABI : Signature := ⟨"setup",[.address],.unit,.nonpayable⟩

def Config.get (c : Config) : Entry :=
  ⟨"getExchange",[.address],[.address],false,
   route c (fun pool => .finish [] [.addr pool]) (.finish [] [.addr 0])⟩

def Config.setup (c : Config) : Entry :=
  ⟨"setup",[.address],[],false,
   route c (fun pool => .finish [
     .rule {clause := .call ⟨.addr pool,setupABI,[.arg 0],.abi,.closed⟩}] [])
     (.finish [.rule {clause := .require (.boolean false) none}] [])⟩

def Config.program (c : Config) : Service.Program :=
  {base := {contract := {name := "Registry",methods := []}}, methods := [c.get,c.setup]}

end FormalEVM.Registry
