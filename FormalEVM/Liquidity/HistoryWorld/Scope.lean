import FormalEVM.Liquidity.HistoryWorld.Series
import FormalEVM.Token.PoolScope

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld
set_option maxRecDepth 16000

inductive Target (f : Frame) : Prop
  | pool (loc : AtPool f)
  | tokenA (owner : f.owner = 30) (target : f.codeAt = 30) (external : f.sender.val ≠ 256)
  | tokenB (owner : f.owner = 40) (target : f.codeAt = 40) (external : f.sender.val ≠ 256)

def scopes (left right : Request) (calls : List Invocation) : Scopes :=
  ⟨Token.PoolScope.scope 256 left.creator.val 30 calls,
   Token.PoolScope.scope 256 right.creator.val 40 calls⟩

def check (left right : Request) (calls : List Invocation) : Bool :=
  Token.PoolScope.check 256 left.creator.val 30 calls &&
  Token.PoolScope.check 256 right.creator.val 40 calls

theorem supported {left right : Request} {calls : List Invocation}
    (h : check left right calls = true) {i : Invocation} (mem : i ∈ calls)
    (dest : Target i.frame) : Supported (scopes left right calls) i.frame := by
  simp only [check,Bool.and_eq_true] at h
  cases dest with
  | pool loc =>
    have fixed : i.frame.owner.val = 256 := by rw [loc.owner]; rfl
    obtain ⟨ma,aa,sa⟩ := Token.PoolScope.indirect h.1 mem fixed
    obtain ⟨mb,ab,sb⟩ := Token.PoolScope.indirect h.2 mem fixed
    exact .pool loc ⟨⟨ma,aa,sa⟩,⟨mb,ab,sb⟩⟩
  | tokenA owner target other =>
    exact .tokenA (Token.PoolScope.direct h.1 mem (by decide) owner target other)
  | tokenB owner target other =>
    exact .tokenB (Token.PoolScope.direct h.2 mem (by decide) owner target other)

/-- All method, caller and argument footprints are derived from the frames.
    Histories need no global axiom for the storage hash function. -/
theorem checkedLifetimeOf {P : PoolStep} (cert : Preserves P) (pool left right : Request)
    (nzA : left.creator.val ≠ 0) (nzB : right.creator.val ≠ 0)
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : left.assetPrice 30 ≤ left.gas) (fundsB : right.assetPrice 40 ≤ right.gas)
    (calls : List Invocation) (targets : ∀ i ∈ calls, Target i.frame)
    (h : check left right calls = true) :
    let k := scopes left right calls
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step P k) calls j (model left right) receipts final last ∧
      Linked k final last := by
  have sep := h
  simp only [check,Bool.and_eq_true] at sep
  exact lifetimeOf cert pool left right (scopes left right calls) nzA nzB
    (Token.PoolScope.minted sep.1) (Token.PoolScope.minted sep.2)
    funds fundsA fundsB calls (fun i mem => supported h mem (targets i mem))

/-- Calls to the tokens from the pool itself are proved as children of
    the pool bytecode. A direct frame must have an independent sender. -/
def targetOK (f : Frame) : Bool :=
  decide (f.owner = 256 ∧ f.codeAt = 256 ∨
          f.owner = 30 ∧ f.codeAt = 30 ∧ f.sender.val ≠ 256 ∨
          f.owner = 40 ∧ f.codeAt = 40 ∧ f.sender.val ≠ 256)

theorem targetOK_iff (f : Frame) : targetOK f = true ↔ Target f := by
  rw [targetOK,decide_eq_true_eq]
  constructor
  · rintro (⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩)
    · exact .pool ⟨a,b⟩
    · exact .tokenA a b c
    · exact .tokenB a b c
  · intro h
    cases h with
    | pool loc => exact .inl ⟨loc.owner,loc.target⟩
    | tokenA a b c => exact .inr (.inl ⟨a,b,c⟩)
    | tokenB a b c => exact .inr (.inr ⟨a,b,c⟩)

/-- One decidable precondition for the complete creation and call history.
    A failing test rules the history out of this certificate's scope.
    Runtime reverts and out-of-gas receipts remain inside its scope. -/
def preflight (pool left right : Request) (calls : List Invocation) : Bool :=
  decide (left.creator.val ≠ 0 ∧ right.creator.val ≠ 0 ∧ deployGas pool.access ≤ pool.gas ∧
    left.assetPrice 30 ≤ left.gas ∧ right.assetPrice 40 ≤ right.gas) &&
  calls.all (fun i => targetOK i.frame) && check left right calls

theorem preflightOf {P : PoolStep} (cert : Preserves P) (pool left right : Request)
    (calls : List Invocation) (ok : preflight pool left right calls = true) :
    let k := scopes left right calls
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step P k) calls j (model left right) receipts final last ∧
      Linked k final last := by
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,targetOK_iff] at ok
  obtain ⟨⟨⟨nzA,nzB,funds,fundsA,fundsB⟩,targets⟩,keys⟩ := ok
  exact checkedLifetimeOf cert pool left right nzA nzB funds fundsA fundsB calls targets keys

end FormalEVM.Liquidity.Creation
