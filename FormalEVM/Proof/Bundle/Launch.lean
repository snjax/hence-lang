import FormalEVM.Proof.Activate
import FormalEVM.EVM.CreateAddress

/-! Consecutive CREATE transactions with one EOA. Each row is checked
against the actual initcode. A receipt may be proved by reduction for
small constructors, or supplied by an existing symbolic constructor proof.
The outer envelope is the one in EVM.Deployment.run. -/
namespace FormalEVM.Proof.Bundle
open World World.Execution EVM.Deployment
open Account (publish launch vacant)

abbrev Ledger := Calls.Ledger Accounts

structure Item where
  target : Address
  init : Bytes
  image : Bytes
  limit : Nat
  paid : Nat
  post : EVM.Storage.State := {}
  access : AccessList := []

def Item.Receipt (d : Item) (sender : Address) : Prop :=
  EVM.Deployment.run d.init sender.val d.target.val 0 d.limit d.access =
    .created d.image d.post d.paid

def cost (ds : List Item) : Nat := (ds.map Item.paid).sum

def sites (ds : List Item) := ds.map Item.target

def Free (l : Ledger) (ds : List Item) := ∀ a ∈ sites ds, vacant l a

/-- Address checks are independent of initcode and can be checked once
    before the constructor proofs are available. -/
def Placed (sender : Address) (nonce : Nat) (ds : List Item) :=
  10 < sender.val ∧ nonce + ds.length ≤ 2^64 - 1 ∧
  (sites ds).Nodup ∧ sender ∉ sites ds ∧
  (sites ds).all (fun a => 10 < a.val) = true ∧
  (List.range ds.length).map (fun i => EVM.Create.address sender (nonce+i)) = sites ds

def Valid (sender : Address) (nonce : Nat) (ds : List Item) : Prop :=
  Placed sender nonce ds ∧ ∀ d ∈ ds, d.Receipt sender

def Item.commit (d : Item) (l : Ledger) := publish l d.target d.image d.post

/-- The empty plan leaves the persistent ledger untouched. -/
def result (l : Ledger) (ds : List Item) : State :=
  ds.foldl (fun j d => d.commit j.ledger) {ledger := l}

inductive Creates (sender : Address) : Ledger → List Item → State → Prop
  | nil (l : Ledger) : Creates sender l [] {ledger := l}
  | cons {l : Ledger} {head : Item} {tail : List Item} {middle final : State}
      (receipt : head.Receipt sender)
      (ran : launch head.init l sender head.target head.limit head.access = some middle)
      (rest : Creates sender middle.ledger tail final) : Creates sender l (head::tail) final

def Installed (ds : List Item) (j : State) :=
  ∀ d ∈ ds, j.ledger.code d.target = d.image

structure Deployed (sender : Address) (l : Ledger) (ds : List Item) (j : State) : Prop where
  ran : Creates sender l ds j
  installed : Installed ds j
  state : ∀ d ∈ ds, j.ledger.nonce d.target = 1 ∧ j.ledger.state.current d.target = d.post.current
  outside : ∀ a, a ∉ sites ds → j.ledger.code a = l.code a ∧
    j.ledger.nonce a = l.nonce a ∧ j.ledger.state.current a = l.state.current a
  balances : j.ledger.balance = l.balance
  fresh : ds ≠ [] → j.ledger.state.original = j.ledger.state.current ∧
    j.ledger.state.transient = (fun _ _ => 0) ∧ j.ledger.state.logs = [] ∧
    j.ledger.state.refund = 0 ∧ j.warm = (fun _ => false) ∧
    j.warmSlot = (fun _ _ => false) ∧ j.depth = 0

variable {sender : Address} {nonce : Nat} {l : Ledger} {d : Item} {ds : List Item}

theorem result_cons (l : Ledger) (d : Item) (ds : List Item) :
    result l (d::ds) = result (d.commit l).ledger ds := by
  cases ds <;> rfl

theorem Item.Receipt.priced {spec : DSL.Contract} {init image : Bytes} {intrinsic total gas : Nat}
    (price : Deployment.Price spec init image intrinsic total)
    (sender target : Address) (access : AccessList)
    (funded : max intrinsic total + accessFee access ≤ gas) :
    Item.Receipt ⟨target,init,image,gas,total + accessFee access,initial target.val access,access⟩ sender := by
  change EVM.Deployment.run init sender.val target.val 0 gas access = _
  rw [price.receipt,ite_eq_left rfl,install,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem Item.Receipt.launch (cert : d.Receipt sender) (free : vacant l d.target) :
    Account.launch d.init l sender d.target d.limit d.access = some (d.commit l) := by
  unfold Item.Receipt at cert
  rw [Account.launch,ite_eq_left free,cert]
  rfl

private theorem deployCore (unique : (sites ds).Nodup) (free : Free l ds)
    (cert : ∀ d ∈ ds, d.Receipt sender) :
    Deployed sender l ds (result l ds) := by
  induction ds generalizing l with
  | nil =>
    exact ⟨.nil _,by intro _ h; contradiction,by intro _ h; contradiction,
      fun _ _ => ⟨rfl,rfl,rfl⟩,rfl,fun h => False.elim (h rfl)⟩
  | cons d ds ih =>
    rw [result_cons]
    have sep := List.nodup_cons.mp unique
    have head := cert d List.mem_cons_self
    have step := head.launch (free d.target List.mem_cons_self)
    have rest : Free (d.commit l).ledger ds := by
      intro a ha
      have apart : a ≠ d.target := fun eq => sep.1 (eq ▸ ha)
      simpa only [Item.commit,vacant,publish,apart,↓reduceIte] using
        free a (List.mem_cons_of_mem _ ha)
    have h := ih sep.2 rest (fun x hx => cert x (List.mem_cons_of_mem _ hx))
    have kept := h.outside _ sep.1
    refine ⟨.cons head step h.ran,?_,?_,?_,h.balances,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · simpa only [Item.commit,publish,ite_true] using kept.1
      exact h.installed x mem
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · simpa only [Item.commit,publish,ite_true] using kept.2
      exact h.state x mem
    · intro a outside
      have dis := not_or.mp (mt List.mem_cons.mpr outside)
      simpa only [Item.commit,publish,dis.1,↓reduceIte] using h.outside a dis.2
    · intro _
      by_cases empty : ds = []
      · subst ds
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact h.fresh empty

theorem Valid.deploy (h : Valid sender nonce ds) (free : Free l ds) :
    Deployed sender l ds (result l ds) :=
  deployCore h.1.2.2.1 free h.2

theorem Valid.native (h : Valid sender nonce ds) (mem : d ∈ ds) :
    Calls.precompile d.target = false := by
  have high : 10 < d.target.val := of_decide_eq_true
    ((List.all_eq_true.mp h.1.2.2.2.2.1) _ (List.mem_map_of_mem mem))
  simp [Calls.precompile,Nat.not_le.mpr high]

end FormalEVM.Proof.Bundle
