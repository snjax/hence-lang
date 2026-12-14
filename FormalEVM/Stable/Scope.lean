import FormalEVM.Stable.History
import FormalEVM.Token.PoolScope

namespace FormalEVM.Stable.Creation
open World World.Execution
set_option maxRecDepth 16000

inductive Target (f : Frame) : Prop
  | pool (loc : AtPool f)
  | token (a : Nat) (li : listed a) (owner : f.owner = addr a)
      (target : f.codeAt = addr a) (external : f.sender.val ≠ 257)

private def issuer (one two three : Request) (a : Nat) :=
  if a = 30 then one.creator.val else if a = 40 then two.creator.val else three.creator.val

def scopes (one two three : Request) (calls : List Invocation) : Scopes :=
  fun a => Token.PoolScope.scope 257 (issuer one two three a) (addr a) calls

/-- Decide key separation independently for each ERC-20 storage owner. -/
def check (one two three : Request) (calls : List Invocation) : Bool :=
  Token.PoolScope.check 257 one.creator.val 30 calls &&
  Token.PoolScope.check 257 two.creator.val 40 calls &&
  Token.PoolScope.check 257 three.creator.val 50 calls

private theorem checks {one two three : Request} {calls : List Invocation}
    (h : check one two three calls = true) :
    ∀ a, listed a → Token.PoolScope.check 257 (issuer one two three a) (addr a) calls = true := by
  simp only [check,Bool.and_eq_true] at h
  rintro a (rfl|rfl|rfl)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem supported {one two three : Request} {calls : List Invocation}
    (h : check one two three calls = true) {i : Invocation} (mem : i ∈ calls)
    (dest : Target i.frame) : Supported (scopes one two three calls) i.frame := by
  cases dest with
  | pool loc =>
    refine .pool loc (fun a li => ?_)
    have fixed : i.frame.owner.val = 257 := by rw [loc.owner]; rfl
    obtain ⟨move,auth,apart⟩ := Token.PoolScope.indirect (checks h a li) mem fixed
    exact ⟨move,auth,apart⟩
  | token a li owner target other =>
    exact .token a li (Token.PoolScope.direct (checks h a li) mem
      (by rcases li with rfl|rfl|rfl <;> decide) owner target other)

/-- Deployment and all prefixes of a history, with one executable check
    instead of assumptions of injectivity of the storage-address function. -/
theorem checkedWith (A B C : Token.External.Issue)
    (pool one two three : Request)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : A.cost one.creator.val 30 one.access ≤ one.gas) (fundsB : B.cost two.creator.val 40 two.access ≤ two.gas)
    (fundsC : C.cost three.creator.val 50 three.access ≤ three.gas)
    (calls : List Invocation) (targets : ∀ i ∈ calls, Target i.frame)
    (h : check one two three calls = true) :
    let k := scopes one two three calls
    ∃ j receipts final last,
      activate (pool.deploy init 257) (one.deploy A.init 30)
        (two.deploy B.init 40) (three.deploy C.init 50) = some j ∧
      series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j (model one two three) receipts final last ∧
      Linked k final last :=
  lifetimeWith A B C pool one two three (scopes one two three calls) nzA nzB nzC
    (Token.PoolScope.minted (checks h 30 (by simp [listed])))
    (Token.PoolScope.minted (checks h 40 (by simp [listed])))
    (Token.PoolScope.minted (checks h 50 (by simp [listed])))
    funds fundsA fundsB fundsC calls (fun i mem => supported h mem (targets i mem))

theorem checkedLifetime (pool one two three : Request)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : one.assetPrice 30 ≤ one.gas) (fundsB : two.assetPrice 40 ≤ two.gas)
    (fundsC : three.assetPrice 50 ≤ three.gas)
    (calls : List Invocation) (targets : ∀ i ∈ calls, Target i.frame)
    (h : check one two three calls = true) :
    let k := scopes one two three calls
    ∃ j receipts final last,
      activate (pool.deploy init 257) (one.deploy Token.init 30)
        (two.deploy Token.init 40) (three.deploy Token.init 50) = some j ∧
      series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j (model one two three) receipts final last ∧
      Linked k final last :=
  checkedWith Token.External.fixed Token.External.fixed Token.External.fixed
    pool one two three nzA nzB nzC funds fundsA fundsB fundsC calls targets h

end FormalEVM.Stable.Creation
