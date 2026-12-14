import FormalEVM.Market.Liquidity.Settle

/-! From the factory and reserve answers through arithmetic, limits, storage,
    nested sends and token requests, and exact release receipts. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open EVM (modulus)
open FormalEVM.Token (arg)
open DSL.LP (supply balance)
open DSL.Exchange.Full.Liquidity (Trace stop proportion)
open Exchange.Proportion (addLiquidity removeLiquidity landing)
set_option maxHeartbeats 300000
set_option maxRecDepth 48000

def afterFactory (o : Origin) (p : Process) (found : Nat) (tr : Trace) : Model :=
  fun rs => if found = p.env.owner.val then pull o p (arg (input p) 36) (cash p) tr rs
    else stop o.source rs tr

def afterAdd (o : Origin) (p : Process) (reserve : Nat) (tr : Trace) : Model :=
  fun rs =>
    match proportion reserve (supply o.source) p.env.value (cash p - p.env.value) 1 with
    | none => stop o.source rs tr
    | some (tokens,minted) =>
      if tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted ∧ supply o.source + minted < modulus
      then pull o p tokens minted tr rs else stop o.source rs tr

def afterRemoveWith (o : Origin) (funds amount minEth minTokens owner : Nat)
    (k : Nat → Nat → Trace → Model) (reserve : Nat) (tr : Trace) : Model :=
  fun rs =>
    match proportion funds reserve amount (supply o.source) 0 with
    | none => stop o.source rs tr
    | some (eth,tokens) =>
      if minEth ≤ eth ∧ minTokens ≤ tokens ∧ amount ≤ balance o.source owner
      then k eth tokens tr rs else stop o.source rs tr

def afterRemove (o : Origin) (p : Process) : Nat → Trace → Model :=
  afterRemoveWith o (cash p) (arg (input p) 4) (arg (input p) 36) (arg (input p) 68)
    (holder p) (pay o p)

theorem bounds {x y n d bonus a b : Nat}
    (ok : proportion x y n d bonus = some (a,b)) :
    a < modulus ∧ b < modulus := by
  unfold proportion at ok; split at ok
  · rename_i h
    cases ok
    exact ⟨h.2.2.2.2,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h.2.2.2.1⟩
  contradiction

variable {o : Origin} {p : Process} {found reserve tokens minted eth : Nat}
  {m : Bytes} {tr : Trace}

theorem issueReceipt (h : Live o p o.source) (cpu : p.cpu = ⟨1568,[found],m⟩)
    (mem : m.length = 64) (word : cash p < modulus) (empty : supply o.source = 0)
    (tr : Trace) : Checks o p tr (afterFactory o p found tr) := by
  by_cases same : found = p.env.owner.val
  · unfold afterFactory; simp only [same,↓reduceIte]
    apply Checks.advance (registryYes h.img cpu same.symm) rfl
    have live := h.step 24 ⟨1575,[cash p],m⟩
    have writes := firstCommit (m:=m) (eth:=cash p) h.img (p:=next p 24 ⟨1575,[cash p],m⟩ p.journal)
      rfl h.rw h.rep h.valid empty
    apply Checks.store writes
    have fit : supply o.source + cash p < modulus := by rw [empty,Nat.zero_add]; exact word
    exact collectReceipt (live.commit writes (h.valid.mint _ fit)) rfl mem (EVM.read_lt 32 _)
      (.inl rfl) tr
  · unfold Checks
    rw [registryNo h.img cpu (Ne.symm same)]
    exact .rejected (by unfold afterFactory; simp only [same,↓reduceIte]; rfl)

theorem moreReceipt (h : Live o p o.source)
    (cpu : p.cpu = ⟨1643,[tokens,minted,supply o.source],m⟩)
    (mem : m.length = 64) (wt : tokens < modulus) (wm : minted < modulus) (tr : Trace) :
    Checks o p tr (fun rs =>
      if tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted ∧ supply o.source + minted < modulus
      then pull o p tokens minted tr rs else stop o.source rs tr) := by
  have limit := checkedAdd h.img cpu wm h.valid.lp.fits
  by_cases ok : tokens ≤ arg (input p) 36 ∧ arg (input p) 4 ≤ minted ∧
      supply o.source + minted < modulus
  · simp only [ok]
    apply Checks.advance (limit.1 ⟨⟨ok.1,ok.2.1⟩,ok.2.2⟩) rfl
    have live := h.step 72 ⟨1667,[supply o.source+minted,tokens,minted,supply o.source],m⟩
    have writes := moreCommit (m:=m) (tokens:=tokens) live.img rfl live.rw live.rep live.valid ok.2.2
    apply Checks.store writes
    exact collectReceipt (live.commit writes (h.valid.mint _ ok.2.2)) rfl mem wt
      (.inr ⟨_,rfl⟩) tr
  · unfold Checks
    rw [limit.2 (fun ⟨⟨a,b⟩,c⟩ => ok ⟨a,b,c⟩)]
    exact .rejected (by rw [ite_eq_right ok]; rfl)

private theorem paidReturn {bill : Bill} {st : EVM.Storage.State}
    (h : Live o p o.source)
    (paid : arg (input p) 4 ≤ balance o.source (holder p))
    (writes : Commit p o.scope (DSL.LP.burn o.source (holder p) (arg (input p) 4)) bill
      (paying p m eth tokens (supply o.source)) st)
    (mem : m.length = 64) (wt : tokens < modulus) (tr : Trace) :
    Checks o p tr (pay o p eth tokens tr) := by
  apply Checks.store writes
  let q := applyStorage p bill.used (paying p m eth tokens (supply o.source)) st
  have committed : Live o q (DSL.LP.burn o.source (holder q) (Exchange.amount q.env)) :=
    h.commit writes (h.valid.burn paid)
  exact refundReceipt (p:=q) (eth:=eth) (tokens:=tokens) (shares:=supply o.source) (m:=m)
    committed rfl mem wt tr

private theorem burnAfter (h : Live o p o.source)
    (cpu : p.cpu = payableFrame p o.source m eth tokens)
    (paid : arg (input p) 4 ≤ balance o.source (holder p))
    (mem : m.length = 64) (wt : tokens < modulus) (tr : Trace) :
    Checks o p tr (pay o p eth tokens tr) := by
  have writes := burnCommit h.img cpu h.rw h.rep h.valid paid
  exact paidReturn h paid writes mem wt tr

theorem burnReceipt (h : Live o p o.source)
    (cpu : p.cpu = ⟨1845,[eth,tokens,supply o.source],m⟩)
    (mem : m.length = 64) (wt : tokens < modulus) (tr : Trace) :
    Checks o p tr (fun rs =>
      if arg (input p) 36 ≤ eth ∧ arg (input p) 68 ≤ tokens ∧
          arg (input p) 4 ≤ balance o.source (holder p)
      then pay o p eth tokens tr rs else stop o.source rs tr) := by
  have limit := checkedRemove h.img cpu h.rep
  by_cases ok : arg (input p) 36 ≤ eth ∧ arg (input p) 68 ≤ tokens ∧
      arg (input p) 4 ≤ balance o.source (holder p)
  · simp only [ok]
    apply Checks.advance (limit.1 ⟨⟨ok.1,ok.2.1⟩,ok.2.2⟩) rfl
    have live : Live o (applyStorage p (reading p) (payableFrame p o.source m eth tokens)
        (touched p)) o.source := by
      refine ⟨h.img,h.same,h.direct,h.rw,h.busy,h.rep.same ?_,h.valid⟩
      simp only [localState,applyStorage,project_patch]; rfl
    exact burnAfter (m:=m) (eth:=eth) (tokens:=tokens) live rfl ok.2.2 mem wt tr
  · unfold Checks
    rw [limit.2 (fun ⟨⟨a,b⟩,c⟩ => ok ⟨a,b,c⟩)]
    exact .rejected (by rw [ite_eq_right ok]; rfl)

theorem depositReceipt (h : Live o p o.source)
    (cpu : p.cpu = ⟨1620,[supply o.source],m⟩) (mem : m.length = 64)
    (word : cash p < modulus) (paid : p.env.value ≤ cash p)
    (read : EVM.read 32 m = reserve) (tr : Trace) : Checks o p tr (afterAdd o p reserve tr) := by
  have path := quoteAdd h.img cpu (by omega) word paid read h.valid.lp.fits
  dsimp only at path
  unfold afterAdd
  cases res : proportion reserve (supply o.source) p.env.value (cash p-p.env.value) 1 with
  | none =>
    have eq : addLiquidity reserve (supply o.source) p.env.value (cash p-p.env.value) = none := res
    rw [eq,landing] at path
    unfold Checks; rw [path.declined h.img (by change 4 ≤ 1022; decide)]
    apply Handles.rejected; rfl
  | some pair =>
    obtain ⟨tokens,minted⟩ := pair
    have eq : addLiquidity reserve (supply o.source) p.env.value (cash p-p.env.value) =
        some (tokens,minted) := res
    rw [eq,landing] at path
    apply Checks.advance path rfl
    exact moreReceipt (tokens:=tokens) (minted:=minted) (m:=m) (h.step _ _) rfl mem (bounds res).1 (bounds res).2 tr

theorem withdrawReceipt (h : Live o p o.source)
    (cpu : p.cpu = ⟨1829,[supply o.source],m⟩) (mem : m.length = 64)
    (word : cash p < modulus) (read : EVM.read 32 m = reserve) (tr : Trace) :
    Checks o p tr (afterRemove o p reserve tr) := by
  have path := quoteRemove h.img cpu (by omega) word read h.valid.lp.fits
  dsimp only at path
  unfold afterRemove afterRemoveWith
  cases res : proportion (cash p) reserve (arg (input p) 4) (supply o.source) 0 with
  | none =>
    have eq : removeLiquidity (cash p) reserve (arg (input p) 4) (supply o.source) = none := res
    rw [eq,landing] at path
    unfold Checks; rw [path.declined h.img (by change 4 ≤ 1022; decide)]
    apply Handles.rejected; rfl
  | some pair =>
    obtain ⟨eth,tokens⟩ := pair
    have eq : removeLiquidity (cash p) reserve (arg (input p) 4) (supply o.source) =
        some (eth,tokens) := res
    rw [eq,landing] at path
    apply Checks.advance path rfl
    exact burnReceipt (tokens:=tokens) (eth:=eth) (m:=m) (h.step _ _) rfl mem (bounds res).2 tr

end FormalEVM.Market.Liquidity
