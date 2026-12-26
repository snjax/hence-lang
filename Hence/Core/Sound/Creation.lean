import Hence.Core.Sound.Package

/-! A symbolic run of the initcode certifies the creation.

The same executor explores constructors. Its code is the fixed initcode, and
the arguments follow it as unknown bytes. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

theorem Order.entry_state (o : Order) (c : Bytes) :
    (o.entry c).ledger.state = o.world.ledger.state := by
  change (o.world.ledger.transfer _ _ _).state = _
  unfold World.Calls.Ledger.transfer
  split <;> rfl

theorem Abi.create_holds {p : Core.Spec} {c : Spec.Ctx} (ok : p.keyed = true) (real : c.Real) (data : Bytes) :
    (Abi.create p c data).Holds (Spec.Proper p) := by
  unfold Abi.create
  dsimp only
  split
  · trivial
  · exact Spec.create_holds ok real _

/-- What a constructor can rely on. -/
theorem Order.Lawful.real {o : Order} {c : Bytes} (ok : o.Lawful) : (ctx (o.entry c) (o.frame c)).Real where
  sender := o.sender.isLt
  self := o.me.isLt
  value := Nat.lt_of_le_of_lt (Nat.le_trans ok.funds (le_supply _ _)) ok.ether
  balance := Nat.lt_of_le_of_lt (le_supply _ _) (supply_transfer _ ok.funds ▸ ok.ether)
  time := (o.entry c).ledger.state.timestamp.isLt
  funds := transfer_held _ ok.funds

theorem Order.Lawful.wf [Hash] {o : Order} {c : Bytes} {asked : List Bytes} (ok : o.Lawful)
    (small : c.length < modulus) : (Exec.entryVal asked (o.entry c) (o.frame c)).WF := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) ok.gas,
    Nat.lt_of_le_of_lt (Nat.le_trans ok.funds (le_supply _ _)) ok.ether,transfer_held _ ok.funds,fun b => ?_,Nat.two_pow_pos 64,
    fun _ => Nat.two_pow_pos 64,fun _ => Nat.two_pow_pos 256,fun _ k _ => ?_,fun _ k _ => ?_,
    fun _ => Nat.lt_of_le_of_lt (le_supply _ _) (supply_transfer _ ok.funds ▸ ok.ether)⟩
  · cases b with
    | data => exact Nat.two_pow_pos 256
    | code =>
      change (if o.me = o.me then c else _).length < _
      rw [ite_eq_left rfl]; exact small
    | reply => exact Nat.two_pow_pos 256
  · change (o.entry c).ledger.state.current o.me k < _
    rw [o.entry_state,ok.storage]; exact Nat.two_pow_pos 256
  · change (o.entry c).ledger.state.transient o.me k < _
    rw [o.entry_state,ok.transient]; exact Nat.two_pow_pos 256

namespace Exec

/-- What remains to be shown about one leaf of the initcode. `σ` ranges over
    all worlds, senders, values and bytes behind the initcode, and over all hashes without a
    collision in the history. -/
def Leaf.Begins (P : Package) [Hash] (l : Leaf) (σ : Val) (o : Order) : Prop :=
  let flow := Abi.create P.spec (ctx σ.base σ.frame) o.data
  match l.kind with
  | .fault => False
  | .reverted => ∃ why, flow.Fails why ∧ .reverted (l.data.den σ) = Abi.exit P.spec why
  | .returned => P.Image (l.data.den σ) ∧ ∃ r, flow = .done r ∧ Spec.Valid P.spec r.state ∧ P.Fixed (l.data.den σ) r.state ∧
      P.spec.Backs r.state (σ.base.ledger.balance σ.frame.owner) ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Represents P.layout σ.asked (l.state.writes.over σ fun _ => 0) (P.cells r.state)

structure Leaf.Presumes (P : Package) (init : Bytes) [H : Hash] (l : Leaf) (σ : Val) (o : Order) :
    Prop where
  wf : σ.WF
  path : l.state.holds σ
  base : σ.base = o.entry (P.initcode init o)
  frame : σ.frame = o.frame (P.initcode init o)
  lawful : o.Lawful
  asks : ∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked
  safe : ¬ Collides H P.layout.risk σ.asked
  tick : P.Ticks (blockTime σ.base)
  bare : σ.left = fun _ => 0

def Leaf.Builds (P : Package) (init : Bytes) (l : Leaf) : Prop :=
  ∀ [Hash] (σ : Val) (o : Order), l.Presumes P init σ o → l.Begins P σ o

end Exec

/-- The computed part of a creation certificate and its proof obligations.
    `need` covers every path and the deposit of the code. -/
structure Package.Built (P : Package) (init : Bytes) (need : Nat) : Prop where
  /-- Every table has a place in the storage, or an invariant determines it. -/
  complete : P.housed = true
  /-- No two entries of the storage have the same slot, if their hashes do not collide. -/
  formed : P.layout.WellFormed
  /-- A longer initcode is never valid. The arguments count as well. -/
  size : init.length + Abi.size P.spec.creation.inputs ≤ 49152
  deposit : EVM.Deployment.validCode P.runtime = true
  /-- The first byte of the code is known. -/
  clear : P.holes.all (0 < ·.start) = true
  usual : P.Usual
  explored : ∃ n ls, Exec.exec (Exec.Code.ofBytes init) n (Exec.birthRoute init.length).start = .ok ls ∧
    ∀ l ∈ ls, l.plain = true ∧ l.state.need ≤ need ∧
      l.state.cost + EVM.Deployment.deposit P.runtime ≤ need ∧ l.Builds P init

/-- Whether the machine takes the code does not depend on the holes, and neither does what it costs. -/
theorem Package.Image.taken {P : Package} {code : Bytes} (h : P.Image code) (ok : EVM.Deployment.validCode P.runtime = true)
    (clear : P.holes.all (0 < ·.start) = true) :
    EVM.Deployment.validCode code = true ∧ EVM.Deployment.deposit code = EVM.Deployment.deposit P.runtime := by
  unfold EVM.Deployment.validCode EVM.Deployment.deposit at *
  have front : code.head? = P.runtime.head? := by
    rw [List.head?_eq_getElem?,List.head?_eq_getElem?]
    exact h.2 0 fun x m => .inl (of_decide_eq_true (List.all_eq_true.mp clear x m))
  rw [h.1,front]; exact ⟨ok,rfl⟩

theorem Package.Built.constructor {P : Package} {init : Bytes} {need : Nat}
    (built : P.Built init need) : P.Constructor init need where
  usual := built.usual
  counts := fun owes => ⟨owes,fun ef => by
    have ok := built.deposit
    unfold EVM.Deployment.validCode at ok
    rw [ef] at ok; simp at ok,fun x m => of_decide_eq_true (List.all_eq_true.mp built.clear x m)⟩
  creates := by
    intro H asked o ok tick known safe
    obtain ⟨n,ls,run_,good⟩ := built.explored
    unfold birth
    unfold birthGame at known
    split
    next bad =>
      exact ⟨_,rfl,bad.elim .long .invalid⟩
    next fits =>
    rw [ite_eq_right fits,Game.asked_bind,Game.asked,List.append_nil] at known
    let c := P.initcode init o
    let j := o.entry c
    let f := o.frame c
    have small : c.length ≤ 49152 := by
      change (P.initcode init o).length ≤ _; omega
    have paid : o.intrinsic c ≤ o.gas := by
      change o.intrinsic (P.initcode init o) ≤ _; omega
    have spare : f.gas = o.gas - o.intrinsic c := rfl
    have image_ : Execution.image (start j f) = c := ite_eq_left rfl
    have accounts : j.ledger.state = o.world.ledger.state := o.entry_state c
    have blank : j.ledger.state.current o.me = fun _ => 0 := by rw [accounts]; exact ok.storage
    have clear : j.ledger.state.transient o.me = fun _ => 0 := by rw [accounts]; exact ok.transient
    have wf : (Exec.entryVal asked j f).WF := ok.wf (Nat.lt_of_le_of_lt small (by decide))
    obtain ⟨σ,ag,wf',l,mem,holds,ends⟩ := Exec.exec_sound rfl rfl run_ wf (Exec.birthRoute_holds (fun k => congrFun (blank : j.ledger.state.current f.owner = _) k) image_ small)
      (Nat.succ_pos 0) (by rw [image_]; exact Exec.Code.ofBytes_for init _) (Exec.entry_rep _) j known
    have frame : σ.frame = f := ag.frame
    have base : σ.base = j := ag.base
    have asks : σ.asked = asked := ag.asked
    obtain ⟨plain,cap,price,builds⟩ := good l mem
    simp only [Exec.Leaf.plain,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at plain
    obtain ⟨⟨ep,out⟩,tw⟩ := plain
    have low {k : Nat} (h : f.gas < k) (le : k ≤ need) :
        o.gas < o.intrinsic (P.initcode init o) + need := by
      change o.gas < o.intrinsic c + need
      omega
    have leaf (links : ∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) : l.Begins P σ o :=
      builds σ o ⟨wf',holds,base,frame,ok,links,by rw [asks]; exact safe,by
        rw [base]; change P.Ticks j.ledger.state.timestamp.val; rw [accounts]; exact tick,ag.left⟩
    change ∃ b, Birth.settle o.me (eval j (start j f)) = some b ∧ _
    cases ends with
    | short stop less =>
      rw [stop]
      exact ⟨_,rfl,.short (low (frame ▸ less) cap)⟩
    | fault _ at_ kind =>
      have := leaf at_.links.asks
      simp only [Exec.Leaf.Begins,kind] at this
    | done q left at_ seen kind stop spent _ _ =>
      have links := at_.links
      have g := leaf links.asks
      rw [stop]
      cases k : l.kind with
      | fault => exact absurd k kind
      | reverted =>
        simp only [Exec.Leaf.Begins,k,frame,base] at g
        obtain ⟨why,flow,data⟩ := g
        refine ⟨.failed (l.data.den σ),rfl,?_⟩
        have rest : o.left (P.initcode init o) = left := by
          unfold Order.left
          rw [show eval (o.entry (P.initcode init o)) (start _ (o.frame (P.initcode init o))) = _ from stop,k]
          rfl
        obtain ⟨real,data⟩ := Abi.exit_reverted.mp data
        rw [data]
        refine .failed why real ⟨0,_,Exec.after_nil _,flow⟩ ?_
        rw [rest]
        change o.gas ≤ left + (o.intrinsic c + need)
        rw [frame] at spent
        omega
      | returned =>
        simp only [Exec.Leaf.Begins,k,frame,base,asks] at g
        obtain ⟨data,r,flow,valid,fixed,backs,logs,rep⟩ := g
        have ⟨takes,price_⟩ := data.taken built.deposit built.clear
        change ∃ b, (if EVM.Deployment.validCode (l.data.den σ) = true ∧
          EVM.Deployment.deposit (l.data.den σ) ≤ left then
            some (Birth.created (deposited o.me (l.data.den σ) q.journal)) else some .exhausted) =
          some b ∧ _
        rw [price_]
        by_cases enough : EVM.Deployment.deposit P.runtime ≤ left
        · rw [ite_eq_left ⟨takes,enough⟩]
          have cur : q.journal.ledger.state.current o.me = l.state.writes.over σ fun _ => 0 := by
            have := links.store
            rw [ep,frame] at this
            refine this.trans ?_
            change l.state.writes.over σ ((σ.world 0).ledger.state.current σ.frame.owner) = _
            rw [show σ.world 0 = j from base,frame]
            exact congrArg _ blank
          have tran : q.journal.ledger.state.transient o.me = fun _ => 0 := by
            have := links.tstore
            rw [ep,frame,tw] at this
            refine this.trans ?_
            change (σ.world 0).ledger.state.transient σ.frame.owner = _
            rw [show σ.world 0 = j from base,frame]
            exact clear
          have rest : o.left (P.initcode init o) = left - EVM.Deployment.deposit P.runtime := by
            unfold Order.left
            rw [show eval (o.entry (P.initcode init o)) (start _ (o.frame (P.initcode init o))) = _ from stop,k]
            exact congrArg (left - ·) price_
          refine ⟨_,rfl,.done _ r ⟨_,Exec.after_nil _,flow⟩ ?_ ⟨?_,fun _ e => ?_,?_,?_,fun x _ => congrFun tran x,fun _ e => ?_,⟨?_,?_,valid⟩,fun _ e => ?_⟩ ?_ ?_⟩
          · refine links.logs.trans ?_
            rw [out,show σ.world 0 = j from base,accounts,logs]
            rfl
          · change P.Image (if o.me = o.me then _ else _)
            rw [ite_eq_left rfl]; exact data
          · cases e
            change P.Fixed (if o.me = o.me then _ else _) _
            rw [ite_eq_left rfl]; exact fixed
          · intro x _
            change q.journal.ledger.state.current o.me x < _
            rw [cur]
            have : ∀ ws : Exec.Writes, ws.over σ (fun _ => 0) x < modulus := by
              intro ws
              induction ws with
              | nil => exact Nat.two_pow_pos 256
              | cons w ws ih =>
                change (if x = w.1.den σ then w.2.den σ else _) < _
                split
                · exact Exec.W.den_lt wf' _
                · exact ih
            exact this _
          · intro x _
            change q.journal.ledger.state.transient o.me x < _
            rw [tran]; exact Nat.two_pow_pos 256
          · cases e
            have := Abi.create_holds (Package.housed_keyed built.complete) ok.real o.data (c := ctx j f)
            rw [flow] at this
            exact this.2
          · unfold Package.lock
            split
            · rfl
            · change q.journal.ledger.state.transient o.me _ = 0
              rw [tran]
          · change Represents _ _ (q.journal.ledger.state.current o.me) _ _
            rw [cur]; exact rep
          · cases e
            change P.spec.Backs r.state (q.journal.ledger.balance o.me)
            rw [links.balance,show σ.world l.state.outer = j by rw [out]; exact base]
            exact backs
          · have ⟨state,codes,nonces⟩ := transfer_apart o.world.ledger o.sender o.me o.value
            have start : σ.world l.state.outer = j := by rw [out]; exact base
            refine ⟨links.balance.trans (by rw [start]; rfl),links.nonce.trans ?_,fun a other => ?_,links.time.trans ?_,fun a other => ?_⟩
            · rw [start]
              change (fun a => if a = o.me then 1 else (o.world.ledger.transfer o.sender o.me o.value).nonce a) = _
              rw [nonces]
            · change (if a = o.me then _ else q.journal.ledger.code a) = _
              rw [ite_eq_right other,links.code,start]
              change (if a = o.me then _ else (o.world.ledger.transfer o.sender o.me o.value).code a) = _
              rw [ite_eq_right other,codes]
            · rw [base,accounts]
            · have := links.others a (by rw [frame]; exact other)
              rw [start,accounts] at this
              exact this
          · rw [rest]
            change o.gas ≤ left - EVM.Deployment.deposit P.runtime + (o.intrinsic c + need)
            rw [frame] at spent
            omega
        · rw [ite_eq_right (fun h => enough h.2)]
          rw [frame] at spent
          exact ⟨_,rfl,.short (low (k := l.state.cost + EVM.Deployment.deposit P.runtime)
            (by omega) price)⟩

end Hence.Core
