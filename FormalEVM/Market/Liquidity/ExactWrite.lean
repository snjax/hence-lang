import FormalEVM.Market.Liquidity.ExactSettle

/-! Gas and storage expressions for the LP balance and supply writes, including
    the warm SSTORE minimum and real outcomes after execution of nested calls. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open EVM (modulus)
open FormalEVM.Token (arg)
open DSL.LP (supply balance)
set_option maxRecDepth 48000
set_option maxHeartbeats 650000

variable {o : Origin} {p : Process} {eth tokens minted found : Nat} {asset : Address} {m : Bytes}

def writeThen (j : State) (p : Process) (bill : Bill) (cpu : EVM.Frame)
    (st : EVM.Storage.State) (cont : Process → Option Outcome) : Option Outcome :=
  Exact.low j p bill.required (cont (applyStorage p bill.used cpu st))

theorem Commit.thenApply {keys : LP.Scope} {s : DSL.State} {j : State}
    {bill : Bill} {cpu : EVM.Frame} {st : EVM.Storage.State} {k : Process → Option Outcome}
    (h : Commit p keys s bill cpu st)
    (next : World.Execution.eval j (applyStorage p bill.used cpu st) = k (applyStorage p bill.used cpu st)) :
    World.Execution.eval j p = writeThen j p bill cpu st k := by
  unfold writeThen Exact.low
  rw [h.eval,next]

def issueResult (j : State) (p : Process) (asset : Address) (m : Bytes) (found : Nat) :=
  if found = p.env.owner.val then
    let t := next p 24 ⟨1575,[cash p],m⟩ p.journal
    let tokens := arg (input t) 36
    let b := firstBill (localState t) (environment t) (cash p)
    Exact.low j p 24 <| writeThen j t b (joining m tokens (cash p) [])
      (fresh (localState t) (environment t) (cash p)) fun q =>
      settleAdd j q asset tokens (cash p) []
  else Gate.rejected j p 24

theorem issueExact (h : Live o p o.source) (cpu : p.cpu = ⟨1568,[found],m⟩)
    (mem : m.length = 64) (word : cash p < modulus) (empty : supply o.source = 0)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = issueResult o.entry p asset m found := by
  unfold issueResult
  split
  next same =>
    apply Exact.adv (registryYes h.img cpu same.symm)
    have live := h.step 24 ⟨1575,[cash p],m⟩
    have writes := firstCommit (m:=m) (eth:=cash p) live.img rfl live.rw live.rep live.valid empty
    apply writes.thenApply
    have fit : supply o.source + cash p < modulus := by rw [empty,Nat.zero_add];exact word
    exact collectExact (live.commit writes (h.valid.mint _ fit)) rfl mem (EVM.read_lt 32 _)
      (.inl rfl) coin
  next bad => exact registryNo h.img cpu (Ne.symm bad) o.entry

def moreResult (j : State) (s : DSL.State) (p : Process) (asset : Address)
    (m : Bytes) (tokens minted : Nat) :=
  if (tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted) ∧ supply s + minted < modulus then
    let total := supply s + minted
    let t := next p 72 ⟨1667,[total,tokens,minted,supply s],m⟩ p.journal
    let funds := balance s (holder t) + minted
    let b := moreBill (localState t) (environment t) total funds
    Exact.low j p 72 <| writeThen j t b (joining m tokens minted [supply s])
      (credit (localState t) (environment t) total funds) fun q =>
      settleAdd j q asset tokens minted [supply s]
  else Gate.rejected j p ((if (tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted) then 72 else 41)+5)

theorem moreExact (h : Live o p o.source)
    (cpu : p.cpu = ⟨1643,[tokens,minted,supply o.source],m⟩)
    (mem : m.length = 64) (wt : tokens < modulus) (wm : minted < modulus)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = moreResult o.entry o.source p asset m tokens minted := by
  have limit := checkedAdd h.img cpu wm h.valid.lp.fits
  unfold moreResult
  split
  next ok =>
    apply Exact.adv (limit.1 ok)
    have live := h.step 72 ⟨1667,[supply o.source+minted,tokens,minted,supply o.source],m⟩
    have writes := moreCommit (m:=m) (tokens:=tokens) live.img rfl live.rw live.rep live.valid ok.2
    apply writes.thenApply
    exact collectExact (live.commit writes (h.valid.mint _ ok.2)) rfl mem wt
      (.inr ⟨_,rfl⟩) coin
  next bad => exact limit.2 bad o.entry

def debitResult (j : State) (s : DSL.State) (p : Process) (asset : Address)
    (m : Bytes) (eth tokens : Nat) :=
  let amount := arg (input p) 4
  let total := supply s - amount
  let funds := balance s (holder p) - amount
  let b := burnBill (localState p) (environment p) total funds
  writeThen j p b (paying p m eth tokens (supply s))
    (debit (localState p) (environment p) total funds) fun q =>
    settleRemove j q asset eth tokens (supply s) m

private theorem debitAfter {bill : Bill} {st : EVM.Storage.State}
    (h : Live o p o.source)
    (paid : arg (input p) 4 ≤ balance o.source (holder p))
    (writes : Commit p o.scope (DSL.LP.burn o.source (holder p) (arg (input p) 4)) bill
      (paying p m eth tokens (supply o.source)) st)
    (mem : m.length = 64) (wt : tokens < modulus)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = writeThen o.entry p bill (paying p m eth tokens (supply o.source)) st
      (fun q => settleRemove o.entry q asset eth tokens (supply o.source) m) := by
  apply writes.thenApply
  let q := applyStorage p bill.used (paying p m eth tokens (supply o.source)) st
  have live : Live o q (DSL.LP.burn o.source (holder q) (Exchange.amount q.env)) :=
    h.commit writes (h.valid.burn paid)
  exact refundExact (p:=q) (eth:=eth) (tokens:=tokens) (shares:=supply o.source) (m:=m)
    live rfl mem wt coin

theorem debitExact (h : Live o p o.source)
    (cpu : p.cpu = payableFrame p o.source m eth tokens)
    (paid : arg (input p) 4 ≤ balance o.source (holder p))
    (mem : m.length = 64) (wt : tokens < modulus)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = debitResult o.entry o.source p asset m eth tokens :=
  debitAfter h paid (burnCommit h.img cpu h.rw h.rep h.valid paid) mem wt coin

def burnResult (j : State) (s : DSL.State) (p : Process) (asset : Address)
    (m : Bytes) (eth tokens : Nat) :=
  if (arg (input p) 36 ≤ eth ∧ arg (input p) 68 ≤ tokens) ∧ arg (input p) 4 ≤ balance s (holder p) then
    let q := applyStorage p (reading p) (payableFrame p s m eth tokens) (touched p)
    Exact.low j p (reading p) (debitResult j s q asset m eth tokens)
  else Gate.rejected j p ((if (arg (input p) 36 ≤ eth ∧ arg (input p) 68 ≤ tokens) then reading p else 41)+5)

theorem burnExact (h : Live o p o.source)
    (cpu : p.cpu = ⟨1845,[eth,tokens,supply o.source],m⟩)
    (mem : m.length = 64) (wt : tokens < modulus)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = burnResult o.entry o.source p asset m eth tokens := by
  have limit := checkedRemove h.img cpu h.rep
  unfold burnResult
  split
  next ok =>
    apply Exact.adv (limit.1 ok)
    have live : Live o (applyStorage p (reading p) (payableFrame p o.source m eth tokens)
        (touched p)) o.source := by
      refine ⟨h.img,h.same,h.direct,h.rw,h.busy,h.rep.same ?_,h.valid⟩
      simp only [localState,applyStorage,project_patch]; rfl
    exact debitExact (m:=m) (eth:=eth) (tokens:=tokens) live rfl ok.2 mem wt coin
  next bad => exact limit.2 bad o.entry

end FormalEVM.Market.Liquidity
