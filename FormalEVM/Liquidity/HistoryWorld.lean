import FormalEVM.Liquidity.HistoryWorld.Pool
import FormalEVM.Liquidity.Certified

namespace FormalEVM.Liquidity.HistoryWorld
open World World.Execution
set_option maxRecDepth 13000

theorem preserves : Preserves Pool := preservesOf certified

theorem certifiedHistory {k : Scopes} {j : State} {z : System} {calls : List Invocation}
    (h : Linked k j z) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step Pool k) calls j z receipts final last ∧ Linked k final last :=
  history preserves h ok

theorem surplus {k : Scopes} {j final : State} {z last : System}
    {calls : List Invocation} {rs : List Outcome}
    (run : Explains (Linked k) (Step Pool k) calls j z rs final last) :
    Vault.held 256 z.left - DSL.Examples.Liquidity.X z.pool ≤
      Vault.held 256 last.left - DSL.Examples.Liquidity.X last.pool ∧
    Vault.held 256 z.right - DSL.Examples.Liquidity.Y z.pool ≤
      Vault.held 256 last.right - DSL.Examples.Liquidity.Y last.pool := by
  have pre : Linked k j z := by cases run <;> assumption
  exact surplusOf refines pre run

end FormalEVM.Liquidity.HistoryWorld

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld
set_option maxRecDepth 13000

theorem lifetime (pool left right : Request) (k : Scopes)
    (nzA : left.creator.val ≠ 0) (nzB : right.creator.val ≠ 0)
    (sepA : Token.Apart k.left (.balance left.creator.val))
    (sepB : Token.Apart k.right (.balance right.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : left.assetPrice 30 ≤ left.gas) (fundsB : right.assetPrice 40 ≤ right.gas)
    (calls : List Invocation) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step Pool k) calls j (model left right) receipts final last ∧
      Linked k final last :=
  lifetimeOf preserves pool left right k nzA nzB sepA sepB funds fundsA fundsB calls ok

theorem checkedLifetime (pool left right : Request)
    (nzA : left.creator.val ≠ 0) (nzB : right.creator.val ≠ 0)
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : left.assetPrice 30 ≤ left.gas) (fundsB : right.assetPrice 40 ≤ right.gas)
    (calls : List Invocation) (targets : ∀ i ∈ calls, Target i.frame)
    (h : check left right calls = true) :
    let k := scopes left right calls
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step Pool k) calls j (model left right) receipts final last ∧
      Linked k final last :=
  checkedLifetimeOf preserves pool left right nzA nzB funds fundsA fundsB calls targets h

theorem preflight_sound (pool left right : Request)
    (calls : List Invocation) (ok : preflight pool left right calls = true) :
    let k := scopes left right calls
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step Pool k) calls j (model left right) receipts final last ∧
      Linked k final last :=
  preflightOf preserves pool left right calls ok

/-- Run the three actual creation images and the ensuing sequence against
    their common journal. No mathematical state or certificate is supplied. -/
def execute (pool left right : Request) (calls : List Invocation) : Option (List Outcome × State) := do
  let j ← activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40)
  series calls j

variable {pool left right : Request} {calls : List Invocation} {rs : List Outcome} {final : State}

theorem explained (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) :
    let k := scopes left right calls
    ∃ j last, Explains (Linked k) (Step Pool k) calls j (model left right) rs final last ∧
      Linked k final last := by
  obtain ⟨j,os,post,last,deployed,ran,steps,done⟩ := preflight_sound pool left right calls ok
  rw [execute,deployed] at run
  change series calls j = some (rs,final) at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans run))
  exact ⟨j,last,steps,done⟩

/-- Binary property of the concrete interpreter. The two histories may
    have different token owners, donations, failed calls and transaction
    groupings. Successful pool requests must agree. Their actual return
    bytes and every final reserve, supply and LP slot then agree. -/
theorem independent {pool' left' right' : Request} {calls' : List Invocation}
    {rs' : List Outcome} {final' : State}
    (ok : preflight pool left right calls = true)
    (ok' : preflight pool' left' right' calls' = true)
    (run : execute pool left right calls = some (rs,final))
    (run' : execute pool' left' right' calls' = some (rs',final'))
    (same : requests calls rs = requests calls' rs') :
    outputs calls rs = outputs calls' rs' ∧
      ∀ i, i < 2^160 + 2 →
        final.ledger.state.current 256 i = final'.ledger.state.current 256 i := by
  obtain ⟨j,_,a,linked⟩ := explained ok run
  obtain ⟨_,_,b,linked'⟩ := explained ok' run'
  have pre : Linked (scopes left right calls) j (model left right) := by cases a <;> assumption
  obtain ⟨answers,_,slots⟩ := independentOf (z' := model left' right') refines pre rfl a b same linked linked'
  exact ⟨answers,slots⟩

end FormalEVM.Liquidity.Creation
