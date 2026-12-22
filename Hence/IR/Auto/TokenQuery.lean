import Hence.IR.Auto.TokenOrigins
import Hence.IR.Auto.ServiceQuoteGas
import Hence.Exchange.Certified

/-! Link the shared reserve query to a checked balance in the token journal.
    A caller only supplies its continuation budget. The forwarding threshold
    and the amount the token spends are different, including for cold slots. -/
namespace Hence.IR.Auto.TokenPeers
open World World.Execution Market Token.Fixed ServiceReplay
set_option maxRecDepth 24000
attribute [local irreducible] run Balance.grant Balance.fee balancePrice Token.balanceSlot

def reserve (j : State) (owner x : Address) :=
  j.ledger.state.current x (Token.balanceSlot owner.val)

def Backed (j : State) (owner x : Address) : Prop :=
  Calls.precompile x = false ∧ j.ledger.code x = Token.code ∧
    ∃ t, DSL.Examples.Token.Reachable t ∧
      (Token.Cell.balance owner.val).Matches (project j x) t

variable {owner x creator : Address} {j k : State} {ks : List Token.Cell} {qs : List RecordedCall}

theorem AccountedOn.backed (audit : AccountedOn ks x creator j qs k)
    (native : Calls.precompile x = false) (covered : Token.Cell.balance owner.val ∈ ks) :
    Backed k owner x := by
  obtain ⟨t,_,img,valid,rep⟩ := audit.2.2.2
  exact ⟨native,img,t,valid,rep _ covered⟩

theorem Backed.credit (h : Backed k owner x) (i : Request) :
    Backed (i.credit k) owner x := by
  simpa only [Backed,Token.Cell.Matches,project,i.images,i.slots] using h

/-- The cold forwarding threshold and the cost of a successful cold read
    come from Exchange.readCaps. A short continuation still needs EIP-150 room. -/
def queryGas (tail : Nat) := ServiceQuotes.queryBudget + max 4911 (4875 + tail)

theorem Backed.query {p : Process} {tail : Nat} (h : Backed p.journal p.env.owner x)
    (paid : queryGas tail ≤ p.env.gas) (n ret : Nat) (xs : List Nat) :
    let q := Query.ready p
    Query.fee p ≤ p.env.gas ∧ StaticRead.fee q x ≤ q.env.gas ∧
    ∃ a, run (Query.entry p x) (Query.child p x) = some a ∧
      a.exit = .returned (EVM.write 32 (reserve p.journal p.env.owner x)) ∧
      reserve p.journal p.env.owner x < 2^256 ∧ a.observed = [] ∧
      let b := Query.finish p x n ret xs a
      tail ≤ b.env.gas ∧ p.env.gas + tail ≤ b.env.gas + queryGas tail := by
  let q := Query.ready p
  obtain ⟨native,img,t,valid,cell⟩ := h
  have same : q.journal.ledger = p.journal.ledger := Query.readyLedger p
  have entry : (Token.Cell.balance q.env.owner.val).Matches (project q.journal x) t := by
    unfold Token.Cell.Matches
    rw [project,same]
    exact cell
  have read := (literalBalanceOf (p:=q) (token:=x) (by rw [same,img]) native valid entry).2
  have cold := ServiceQuotes.queryCold p
  have stage : q.env.gas = p.env.gas - Query.fee p := rfl
  obtain ⟨cap,cost⟩ := Exchange.readCaps q x
  unfold queryGas at paid ⊢
  obtain ⟨fee,enough⟩ := (balanceBudget_iff _ _ _).mp (Nat.le_trans cap (by omega))
  have ran := read.paid enough
  have value : reserve p.journal p.env.owner x = balance q t := cell
  rw [value]
  refine ⟨by omega,fee,_,ran,rfl,read.fits,rfl,?_⟩
  have g := Balance.exactGas ran (n::ret::xs)
  dsimp only at g
  rw [Nat.sub_sub_self enough] at g
  change tail ≤ (Balance.finish q x (n::ret::xs) _).env.gas ∧
    p.env.gas + tail ≤ (Balance.finish q x (n::ret::xs) _).env.gas + _
  rw [g]
  constructor <;> omega

end Hence.IR.Auto.TokenPeers
