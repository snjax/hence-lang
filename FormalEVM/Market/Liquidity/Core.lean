import FormalEVM.Market.Liquidity.Pricing

/-! Market entry semantics from the selected ABI body. The exact gate
    contributes no external calls until a lock is successfully acquired. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open FormalEVM.Token (arg)
open DSL.Exchange.Full.Liquidity (addActive removeActive guarded add remove stop add_inactive remove_inactive)
open DSL.LP (supply)
set_option maxHeartbeats 450000
set_option maxRecDepth 48000

structure Start (o : Origin) (p : Process) : Prop where
  img : image p = code
  same : p.env.owner = o.pool
  direct : p.env.codeAt = p.env.owner
  rep : Exchange.Represents o.scope (localState p) o.source
  valid : DSL.Exchange.Valid o.source
  funds : (Exchange.ambient p.journal p.env).Valid

def addOn (o : Origin) (p : Process) :=
  addActive (Exchange.ambient p.journal p.env) o.source (arg (input p) 4)
    (arg (input p) 36) (arg (input p) 68)

def removeOn (o : Origin) (p : Process) :=
  removeActive (Exchange.ambient p.journal p.env) o.source (arg (input p) 4)
    (arg (input p) 36) (arg (input p) 68) (arg (input p) 100)

def addSpec (o : Origin) (p : Process) (lock : Bool) : Model :=
  fun rs => guarded o.source rs lock (addOn o p) p.env.readOnly
    (add (Exchange.ambient p.journal p.env) o.source (holder p) (arg (input p) 4)
      (arg (input p) 36) (arg (input p) 68) p.env.readOnly rs)

def removeSpec (o : Origin) (p : Process) (lock : Bool) : Model :=
  fun rs => guarded o.source rs lock (removeOn o p) p.env.readOnly
    (remove (Exchange.ambient p.journal p.env) o.source (holder p) (arg (input p) 4)
      (arg (input p) 36) (arg (input p) 68) (arg (input p) 100) p.env.readOnly rs)

variable {o : Origin} {p : Process} {sig : Nat}

theorem Start.mark {active : Bool} {t : Checkpoint} {hit : EVM.Frame}
    (h : Start o p) (rw : p.env.readOnly = false)
    (c : Classified t (localState p) active hit) : Live o (marked p t) o.source :=
  ⟨h.img,h.same,h.direct,rw,marked_locked p t,h.rep.same (marked_rep c),h.valid⟩

theorem onDeposit (on : addOn o p = true) (rw : p.env.readOnly = false) :
    addSpec o p false = if 0 < supply o.source then supplyCall o p (afterAdd o p)
      else factoryCall o (afterFactory o p) := by
  have conditions := of_decide_eq_true on
  obtain ⟨time,maximum,value,left⟩ := conditions
  have gate := And.intro time (And.intro maximum value)
  unfold addSpec
  funext rs
  simp only [guarded,rw,add,Bool.false_eq_true,Bool.and_false,↓reduceIte]
  rw [ite_eq_left gate]
  split
  next funded => rw [ite_eq_left funded] at left; rewrite [ite_eq_left left]; rfl
  next empty => rw [ite_eq_right empty] at left; rewrite [ite_eq_left left]; rfl

private theorem withdrawActual {a : DSL.Ambient} {caller amount minEth minTokens deadline : Nat}
    {rs : List DSL.Service.Answer}
    (gate : removeActive a o.source amount minEth minTokens deadline = true) :
    remove a o.source caller amount minEth minTokens deadline false rs =
      asked o (DSL.Exchange.token o.source) DSL.Exchange.Full.Liquidity.balanceOf [a.self]
        (afterRemoveWith o a.balance amount minEth minTokens caller (fun eth tokens tr more =>
          DSL.Exchange.Full.Liquidity.refund o.source caller amount eth tokens false more tr)) rs := by
  have ok := of_decide_eq_true gate
  unfold remove
  rewrite [ite_eq_left ok]
  unfold asked
  apply congrArg (DSL.Exchange.Full.Liquidity.ask o.source rs [] (DSL.Exchange.token o.source)
    DSL.Exchange.Full.Liquidity.balanceOf [a.self])
  funext n more tr
  unfold afterRemoveWith
  cases DSL.Exchange.Full.Liquidity.proportion a.balance n amount (supply o.source) 0 with
  | none => rfl
  | some z => cases z; rfl

theorem onWithdraw (on : removeOn o p = true) (rw : p.env.readOnly = false) :
    removeSpec o p false = supplyCall o p (afterRemove o p) := by
  unfold removeSpec
  funext rs
  simp only [guarded,rw,Bool.false_eq_true,Bool.and_false,↓reduceIte]
  rewrite [withdrawActual (o:=o) (caller:=holder p) (a:=Exchange.ambient p.journal p.env)
    (amount:=arg (input p) 4) (minEth:=arg (input p) 36)
    (minTokens:=arg (input p) 68) (deadline:=arg (input p) 100) on]
  unfold supplyCall afterRemove
  apply congrArg (fun k => asked o (DSL.Exchange.token o.source) DSL.Exchange.Full.Liquidity.balanceOf [p.env.owner.val] k rs)
  apply congrArg (afterRemoveWith o (cash p) (arg (input p) 4) (arg (input p) 36)
    (arg (input p) 68) (holder p))
  rfl

theorem addMarked {t : Checkpoint} (live : Live o (marked p t) o.source)
    (pc : (marked p t).cpu = ⟨1612,[supply o.source],[]⟩)
    (word : cash p < EVM.modulus) (paid : p.env.value ≤ cash p) :
    Handles o p.observations [] (supplyCall o p (afterAdd o p)) (eval o.entry (marked p t)) := by
  have fit : cash (marked p t) < EVM.modulus := word
  have result := addingReceipt live pc fit paid
  unfold Checks at result
  exact result

theorem openMarked {t : Checkpoint} (live : Live o (marked p t) o.source)
    (pc : (marked p t).cpu = ⟨1559,[],[]⟩)
    (word : cash p < EVM.modulus) (empty : supply o.source = 0) :
    Handles o p.observations [] (factoryCall o (afterFactory o p)) (eval o.entry (marked p t)) := by
  have fit : cash (marked p t) < EVM.modulus := word
  have result := openingReceipt live pc fit empty
  unfold Checks at result
  exact result

theorem closeMarked {t : Checkpoint} (live : Live o (marked p t) o.source)
    (pc : (marked p t).cpu = ⟨1821,[supply o.source],[]⟩)
    (word : cash p < EVM.modulus) :
    Handles o p.observations [] (supplyCall o p (afterRemove o p)) (eval o.entry (marked p t)) := by
  have fit : cash (marked p t) < EVM.modulus := word
  have result := closingReceipt live pc fit
  unfold Checks at result
  exact result

theorem adding (h : Start o p) (cpu : p.cpu = ⟨1501,[sig],[]⟩)
    (size : 100 ≤ p.env.data.length) : Checks o p [] (addSpec o p false) := by
  have cond : addReady p o.source = addOn o p := by
    have valid := decide_eq_true (show 100 ≤ (input p).data.length from size)
    exact (congrArg (fun b => b && addOn o p) valid).trans (Bool.true_and _)
  unfold Checks
  rw [depositOpen h.img cpu h.rep,cond,admit]
  cases on : addOn o p
  · rw [ite_eq_right Bool.false_ne_true]
    apply Handles.rejected
    unfold addOn at on
    unfold addSpec addOn; rewrite [add_inactive on,on];rfl
  simp only [↓reduceIte]
  split
  · exact .fault
  next ok =>
    have rw : p.env.readOnly = false := Bool.eq_false_iff.mpr (fun y => ok (.inl y))
    have cl := depositClass h.rep
    have live := h.mark rw cl
    have pc := marked_cpu cl (cond.trans on)
    rw [onDeposit on rw]
    split
    next pos =>
      rw [depositHit,ite_eq_right (Nat.ne_of_gt pos)] at pc
      exact addMarked live pc h.funds.balance h.funds.payment
    next neg =>
      have empty := Nat.eq_zero_of_not_pos neg
      rw [depositHit,ite_eq_left empty] at pc
      exact openMarked live pc h.funds.balance empty

theorem removing (h : Start o p) (cpu : p.cpu = ⟨1774,[sig],[]⟩)
    (size : 132 ≤ p.env.data.length) : Checks o p [] (removeSpec o p false) := by
  have cond : removeReady p o.source = removeOn o p := by
    have valid := decide_eq_true (show 132 ≤ (input p).data.length from size)
    exact (congrArg (fun b => b && removeOn o p) valid).trans (Bool.true_and _)
  unfold Checks
  rw [withdrawOpen h.img cpu h.rep,cond,admit]
  cases on : removeOn o p
  · rw [ite_eq_right Bool.false_ne_true]
    apply Handles.rejected
    unfold removeOn at on
    unfold removeSpec removeOn; rewrite [remove_inactive on,on];rfl
  simp only [↓reduceIte]
  split
  · exact .fault
  next ok =>
    have rw : p.env.readOnly = false := Bool.eq_false_iff.mpr (fun y => ok (.inl y))
    have cl := withdrawClass h.rep
    have live := h.mark rw cl
    have pc := marked_cpu cl (cond.trans on)
    rw [onWithdraw on rw]
    exact closeMarked live pc h.funds.balance

end FormalEVM.Market.Liquidity
