import FormalEVM.Market.Liquidity.Limits

/-! Lift both writes into a world process. At this point LP storage already
    reflects the operation. A failing call still rolls back to the frame entry. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.LP (supply balance mint burn)
open FormalEVM.Token (arg)
set_option maxRecDepth 30000
set_option maxHeartbeats 340000

structure Commit (p : Process) (live : LP.Scope) (s : DSL.State) (bill : Bill)
    (cpu : EVM.Frame) (st : EVM.Storage.State) : Prop where
  image : World.Execution.image p = code
  writes : Writes (input p) (environment p) p.cpu (localState p) cpu st bill
  stored : Exchange.Represents live st s

variable {p : Process} {m : Bytes} {s : DSL.State} {live : LP.Scope}
  {eth tokens minted : Nat} {bill : Bill} {cpu : EVM.Frame} {st : EVM.Storage.State}

theorem Commit.eval (h : Commit p live s bill cpu st) (j : State) :
    World.Execution.eval j p =
      if p.env.gas < bill.required then some ⟨j,.exception,0,p.observations⟩
      else World.Execution.eval j (applyStorage p bill.used cpu st) := by
  have path := h.writes
  unfold Writes at path
  rw [← h.image] at path
  split
  · exact storage_short path (by assumption) j
  · exact eval_storage path (by omega) j

theorem Commit.rep (h : Commit p live s bill cpu st) :
    Exchange.Represents live (localState (applyStorage p bill.used cpu st)) s := by
  simp only [localState,applyStorage,project_patch]; exact h.stored

theorem Commit.img (h : Commit p live s bill cpu st) :
    World.Execution.image (applyStorage p bill.used cpu st) = code := h.image

def joining (m : Bytes) (tokens minted : Nat) (tail : List Nat) : EVM.Frame :=
  ⟨1395,tokens::1689::tokens::minted::tail,m⟩

def paying (p : Process) (m : Bytes) (eth tokens shares : Nat) : EVM.Frame :=
  ⟨1896,[0,holder p,eth,0,0,0,0,eth,tokens,shares],m⟩

theorem firstCommit (img : image p = code) (cpu : p.cpu = ⟨1575,[eth],m⟩)
    (rw : p.env.readOnly = false) (rep : Exchange.Represents live (localState p) s)
    (valid : DSL.Exchange.Valid s) (empty : supply s = 0) :
    Commit p live (mint s (holder p) eth) (firstBill (localState p) (environment p) eth)
      (joining m (arg (input p) 36) eth []) (fresh (localState p) (environment p) eth) := by
  refine ⟨img,?_,fresh_rep rep valid p.env.sender.isLt empty eth⟩
  rw [cpu]
  exact initial _ _ _ _ rw p.env.sender.isLt

theorem moreCommit (img : image p = code)
    (cpu : p.cpu = ⟨1667,[supply s+minted,tokens,minted,supply s],m⟩)
    (rw : p.env.readOnly = false) (rep : Exchange.Represents live (localState p) s)
    (valid : DSL.Exchange.Valid s) (fits : supply s + minted < EVM.modulus) :
    let total := supply s + minted
    let funds := balance s (holder p) + minted
    Commit p live (mint s (holder p) minted) (moreBill (localState p) (environment p) total funds)
      (joining m tokens minted [supply s]) (credit (localState p) (environment p) total funds) := by
  refine ⟨img,?_,credit_rep rep p.env.sender.isLt minted⟩
  rw [cpu]
  exact additional _ _ _ _ rw p.env.sender.isLt rep valid fits

theorem burnCommit (img : image p = code) (cpu : p.cpu = payableFrame p s m eth tokens)
    (rw : p.env.readOnly = false) (rep : Exchange.Represents live (localState p) s)
    (valid : DSL.Exchange.Valid s) (paid : arg (input p) 4 ≤ balance s (holder p)) :
    let amount := arg (input p) 4
    let total := supply s - amount
    let funds := balance s (holder p) - amount
    Commit p live (burn s (holder p) amount) (burnBill (localState p) (environment p) total funds)
      (paying p m eth tokens (supply s)) (debit (localState p) (environment p) total funds) := by
  refine ⟨img,?_,debit_rep rep p.env.sender.isLt _⟩
  rw [cpu]
  exact redemption (e:=environment p) _ _ _ _ rw valid paid _

end FormalEVM.Market.Liquidity
