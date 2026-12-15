import FormalEVM.IR.Auto.Batch.RoleAccounts

namespace FormalEVM.IR.Auto.Batch.Timed.TestRoleAccounts
open EVM DSL.Fixed World.Execution FrameProof

variable {σ : Type} {cols : Accounts.Columns σ} {ds : List (Endpoint σ)} {rt : Bytes}
    {j : State} {f : World.Frame} {o : Outcome} {caller wallet coin : World.Address}
    {book last : Calls.Portfolio σ} {keys : Calls.Keys} {peers : Calls.Peers}
    {images : Remote.Images} {access : World.Address → LP.Scope} {vs : List Calls.Visit}

def staticRole : List Header := [⟨"count",[],[.scalar .uint],true⟩]
def role := [TokenPeer.interface .transferFrom, TokenPeer.interface .balanceOf]

-- Matching headers do not require identical storage layouts. Classify by image.
example (proof : AccountPeer.Role role rt cols ds) (distinct : [0] ≠ rt) :
    Remote.Services (Calls.accountOrToken rt cols ds)
      [staticRole,role,role] [[0],rt,Token.code] :=
  ⟨Calls.historyGetter distinct (by decide +kernel),proof.historyService,
   Calls.historyToken (TokenPeer.effects (by decide +kernel)),trivial⟩

example : Calls.checkRoles [role] [[0]] = false := by decide +kernel

-- Only the actual owner and spender are observed by a delegated spend.
def via : Request := ⟨30,TokenPeer.interface .transferFrom,[7,8,99]⟩
def read : Request := ⟨30,TokenPeer.interface .balanceOf,[7]⟩
def grant : Request := ⟨30,TokenPeer.interface .approve,[9,99]⟩

example : Calls.Access caller ⟨via,j,f,o⟩ (WP.words (World.Pure.input f) 4) caller.val :=
  Or.inr ⟨rfl,rfl,rfl⟩

example (other : x ≠ caller.val) :
    ¬Calls.Access caller ⟨via,j,f,o⟩ (WP.words (World.Pure.input f) 4) x := by
  rintro (⟨_,h⟩ | ⟨_,_,eq⟩)
  · cases (show none = some x from h)
  · exact other eq

example : Calls.Access caller ⟨grant,j,f,o⟩ caller.val 9 := Or.inl ⟨rfl,rfl⟩
example : ¬Calls.Access caller ⟨read,j,f,o⟩ x y := fun h => (by decide : (1 : Nat) ≠ 2) h.1

-- A complete rollback restores the *same* two books, including all observed
-- permission pairs and the physical sum of balances.
example (history : Calls.StatementsBy (Calls.SupportedBooks rt cols access images peers keys caller)
      (Calls.MixedStep rt cols ds keys caller) [o] [vs] book last)
    (failed : o.exit.success = false)
    (account : peers wallet) (acctImage : images wallet = rt)
    (token : peers coin) (coinImage : images coin = Token.code) :
    last = book ∧
    Accounts.Sum ((project o.pending wallet).current 1) (Accounts.physical (project o.pending wallet)) ∧
    Accounts.Aligned cols (access wallet) (book.2 wallet) (project o.pending wallet) ∧
    Token.Represents (keys coin) (project o.pending coin) (book.1 coin) := by
  cases history with
  | cons _ post tail =>
    simp only [Calls.settle,failed,Bool.false_eq_true,↓reduceIte] at post tail
    cases tail
    have restored := (post.2 wallet account acctImage).2
    exact ⟨rfl,restored.1.1.physicalSum restored.1.2,restored.2,
      (post.1 coin ⟨token,coinImage⟩).2.2⟩

end FormalEVM.IR.Auto.Batch.Timed.TestRoleAccounts
