import FormalEVM.V1.History
import FormalEVM.Token.PoolScope

namespace FormalEVM.V1.Creation
open World World.Execution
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
      Explains (Linked k) (Step k) calls j (model left right) receipts final last ∧
      Linked k final last := by
  have sep := h
  simp only [check,Bool.and_eq_true] at sep
  exact lifetime pool left right (scopes left right calls) nzA nzB
    (Token.PoolScope.minted sep.1) (Token.PoolScope.minted sep.2)
    funds fundsA fundsB calls (fun i mem => supported h mem (targets i mem))

end FormalEVM.V1.Creation
