import FormalEVM.Liquidity.HistoryWorld.Direct
import FormalEVM.Liquidity.Creation

namespace FormalEVM.Liquidity.HistoryWorld
open World World.Execution
set_option maxRecDepth 13000

/-- The pool contributes a certificate for each actual invocation.
    A token invocation has its own certificate against the ERC-20 model. -/
abbrev PoolStep := Scopes → State → System → Frame → Outcome → System → Prop

def Preserves (P : PoolStep) : Prop :=
  ∀ {k j z f}, Linked k j z → AtPool f → Tracked k f.sender.val →
    ∃ out t, run j f = some out ∧ P k j z f out t ∧ Linked k out.pending t

inductive Supported (k : Scopes) (f : Frame) : Prop
  | pool (loc : AtPool f) (scope : Tracked k f.sender.val)
  | tokenA (visit : Token.External.Visit 256 30 k.left f)
  | tokenB (visit : Token.External.Visit 256 40 k.right f)

inductive Step (P : PoolStep) (k : Scopes) (j : State) (z : System)
    (f : Frame) (out : Outcome) : System → Prop
  | pool {t} (loc : AtPool f) (proof : P k j z f out t) : Step P k j z f out t
  | tokenA {t} (visit : Token.External.Visit 256 30 k.left f)
      (proof : Token.External.Direct 256 k.left z.left t j f out) :
      Step P k j z f out {z with left := t}
  | tokenB {t} (visit : Token.External.Visit 256 40 k.right f)
      (proof : Token.External.Direct 256 k.right z.right t j f out) :
      Step P k j z f out {z with right := t}

variable {P : PoolStep} {k : Scopes} {z : System} {j : State} {f : Frame}

theorem single (pool : Preserves P) (h : Linked k j z) (call : Supported k f) :
    ∃ out t, run j f = some out ∧ Step P k j z f out t ∧ Linked k out.pending t := by
  cases call with
  | tokenA visit =>
    obtain ⟨out,t,run,proof,linked⟩ := h.visitA visit
    exact ⟨out,_,run,.tokenA visit proof,linked⟩
  | tokenB visit =>
    obtain ⟨out,t,run,proof,linked⟩ := h.visitB visit
    exact ⟨out,_,run,.tokenB visit proof,linked⟩
  | pool loc scope =>
    obtain ⟨out,t,run,proof,linked⟩ := pool h loc scope
    exact ⟨out,t,run,.pool loc proof,linked⟩

/-- A new transaction carries all three persistent representations across
    the boundary and resets storage warmth, transient state and receipts.
    Continuing the current transaction keeps the complete pending state. -/
theorem history {calls : List Invocation} (pool : Preserves P) (h : Linked k j z)
    (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step P k) calls j z receipts final last ∧ Linked k final last :=
  explainSeries Linked.opening (single pool) h ok

end FormalEVM.Liquidity.HistoryWorld

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld
set_option maxRecDepth 13000

theorem lifetimeOf {P : PoolStep} (cert : Preserves P)
    (pool left right : Request) (k : Scopes)
    (nzA : left.creator.val ≠ 0) (nzB : right.creator.val ≠ 0)
    (sepA : Token.Apart k.left (.balance left.creator.val))
    (sepB : Token.Apart k.right (.balance right.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : left.assetPrice 30 ≤ left.gas) (fundsB : right.assetPrice 40 ≤ right.gas)
    (calls : List Invocation) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ j receipts final last,
      activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
        some j ∧ series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step P k) calls j (model left right) receipts final last ∧
      Linked k final last := by
  obtain ⟨j,installed,h,_⟩ := bootstrap pool left right k nzA nzB sepA sepB funds fundsA fundsB
  obtain ⟨receipts,final,last,ran,steps,linked⟩ := history cert h ok
  exact ⟨j,receipts,final,last,installed,ran,steps,linked⟩

end FormalEVM.Liquidity.Creation
