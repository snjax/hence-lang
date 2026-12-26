import Hence.Core.Sound.Local
import Hence.Core.Sound.Vacant

/-! Contracts created by other contracts.

The certificate of a package speaks about a creation transaction. Here the same
certificate covers CREATE in any outer frame, whoever executes it, and the
whole history of the new contract afterwards. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

namespace Talk

/-- What the constructor can learn. -/
def birth (v : Talk) (value : Nat) : Spec.Ctx where
  sender := v.parent.env.owner.val
  self := v.fresh.val
  value := value
  balance := v.parent.journal.ledger.balance v.fresh + value
  time := v.parent.journal.ledger.state.timestamp.val

/-- The machine creates nothing: the depth limit, not enough ether, the last
    nonce, or somebody is at the address already. -/
def Barred (v : Talk) (value : Nat) : Prop :=
  let l := v.parent.journal.ledger
  v.parent.journal.depth + 1 > 1024 ∨ l.balance v.parent.env.owner < value ∨
    l.nonce v.parent.env.owner ≥ 2^64 - 1 ∨ l.nonce v.fresh ≠ 0 ∨ l.code v.fresh ≠ []

/-- The new address is zero or belongs to a precompiled contract. Nobody knows
    a creator with such an address. -/
def Odd (v : Talk) : Prop := v.fresh.val = 0 ∨ precompile v.fresh = true

end Talk

/-- The only ways a CREATE can go with the initcode of a package and the bytes `data` behind it,
    and what the creator is told. If the constructor fails, that is its reason. A constructor that returns or reverts has used at most `need`, the deposit of the code
    included (`paid`). The bound of the creator does not contain this gas, see `Acts.paid`. -/
inductive Package.Raised (C : Package) [Hash] (asked : List Bytes) (need : Nat) (data : Bytes)
    (value : Nat) (v : Talk) : Spec.Reply → Prop
  | barred (h : v.Barred value) : Raised C asked need data value v (.failed [])
  | short (low : v.given < need) : Raised C asked need data value v (.failed [])
  | failed (why : Spec.Failure)
      (flow : (Abi.create C.spec (v.birth value) data).Permits [] (.failure why)) (paid : v.used ≤ need) :
      Raised C asked need data value v (.failed (Abi.failure C.spec why))
  | done (r : Spec.Outcome) (flow : (Abi.create C.spec (v.birth value) data).Permits [] (.success r))
      (ready : C.At asked (account v.fresh v.after) (.idle r.state))
      (logs : v.after.ledger.state.logs =
        v.parent.journal.ledger.state.logs ++ r.logs.map (Abi.log C.spec v.fresh.val)) (paid : v.used ≤ need) :
      Raised C asked need data value v (.returned [v.fresh.val])

section
variable {C : Package} {init : Bytes} {need : Nat} {me : Address} {p q : Process}

/-- The creation transaction that does the same as a CREATE at the address. -/
private def order (p : Process) (me : Address) (value gas : Nat) (c extra : Bytes) : Order :=
  let j := LocalCreate.attempt p.journal p.env.owner me
  let a := j.ledger.state
  { world := {j with ledger := {j.ledger with state := {a with
      current := fun b => if b = me then fun _ => 0 else a.current b
      original := fun b => if b = me then fun _ => 0 else a.original b}}}
    sender := p.env.owner, me, value, gas := gas + EVM.Deployment.base c, data := extra }

variable {value gas : Nat} {c extra : Bytes}

/-- The storage a constructor starts with. -/
private abbrev virgin (p : Process) (me : Address) : EVM.Storage.State where
  warm := p.journal.warmSlot me
  logs := p.journal.ledger.state.logs
  refund := p.journal.ledger.state.refund

private theorem order_parts :
    let o := order p me value gas c extra
    Execution.image (start (o.entry c) (o.frame c)) = c ∧ (o.frame c).gas = gas ∧
    context (o.entry c) (o.frame c) = {caller := p.env.owner.val, self := me.val} ∧
    project (o.entry c) me = (virgin p me) := by
  intro o
  have state := o.entry_state c
  refine ⟨ite_eq_left rfl,?_,?_,?_⟩
  · change gas + EVM.Deployment.base c - (EVM.Deployment.base c + 0) = gas
    omega
  · unfold context
    rw [state]
    change EVM.Storage.Env.mk (if me = me then _ else _) _ _ _ = _
    rw [ite_eq_left rfl]
    rfl
  · unfold project
    rw [state]
    change EVM.Storage.State.mk (if me = me then _ else _) _ _ _ = _
    rw [ite_eq_left rfl]
    rfl

private theorem order_run [H : Hash] :
    let o := order p me value gas c extra
    localRun (o.entry c) (o.frame c) =
      EVM.Storage.run c ⟨[],value⟩ {caller := p.env.owner.val, self := me.val} gas
        (virgin p me) := by
  intro o
  obtain ⟨code,spent,env,state⟩ := order_parts (p := p) (me := me) (value := value) (gas := gas)
    (c := c) (extra := extra)
  unfold localRun
  change EVM.Storage.run (Execution.image (start (o.entry c) (o.frame c))) _ _ _
    (project (o.entry c) me) = _
  rw [code,spent,env,state]
  rfl

private theorem order_asks [H : Hash] {asked : List Bytes}
    (runs : (localRun ((order p me value gas c extra).entry c)
      ((order p me value gas c extra).frame c)).1 ≠ .unsupported)
    (known : ∀ b ∈ (construct c ⟨[],value⟩ {caller := p.env.owner.val, self := me.val}
      (virgin p me) (gas+1) gas {}
      (virgin p me)).asked H, b ∈ asked) :
    ∀ b ∈ (birthGame (order p me value gas c extra) c).asked H, b ∈ asked := by
  let o := order p me value gas c extra
  obtain ⟨code,spent,env,state⟩ := order_parts (p := p) (me := me) (value := value) (gas := gas)
    (c := c) (extra := extra)
  intro b hb
  unfold birthGame at hb
  split at hb
  · cases hb
  rw [Game.asked_bind,Game.asked,List.append_nil] at hb
  have := construct_covers (p := start (o.entry c) (o.frame c)) (project (o.entry c) me) (o.entry c)
    (Nat.lt_succ_self _) runs b hb
  rw [code] at this
  change b ∈ (construct c _ (context (o.entry c) (o.frame c)) _ ((o.frame c).gas+1) (o.frame c).gas _
    (project (o.entry c) me)).asked H at this
  rw [spent,env,state] at this
  exact known b this

private theorem order_ctx (apart : p.env.owner ≠ me) :
    let o := order p me value gas c extra
    ctx (o.entry c) (o.frame c) = ⟨p.env.owner.val,me.val,value,p.journal.ledger.balance me + value,
      p.journal.ledger.state.timestamp.val⟩ := by
  intro o
  unfold ctx
  rw [o.entry_state c]
  have : (o.entry c).ledger.balance (o.frame c).owner = p.journal.ledger.balance me + value := by
    change (Ledger.transfer _ p.env.owner me value).balance me = _
    unfold Ledger.transfer
    split
    next h => rw [h.resolve_right apart]; rfl
    · dsimp only
      rw [ite_eq_right (Ne.symm apart),ite_eq_left rfl]
      rfl
  rw [this]
  rfl

private theorem order_lawful (apart : p.env.owner ≠ me) (code : p.journal.ledger.code me = [])
    (nonce : p.journal.ledger.nonce me = 0) (clean : p.journal.ledger.state.transient me = fun _ => 0)
    (native : precompile me = false) (funds : value ≤ p.journal.ledger.balance p.env.owner)
    (ether : supply p.journal.ledger.balance < modulus) (fit : gas + EVM.Deployment.base c < 2^64) :
    (order p me value gas c extra).Lawful where
  code := code
  nonce := by
    change (if me = p.env.owner then _ else _) = 0
    rw [ite_eq_right (Ne.symm apart)]; exact nonce
  storage := ite_eq_left rfl
  transient := clean
  native := native
  funds := funds
  ether := ether
  gas := fit

private theorem spare_gas {fee size : Nat} {g : Nat} (small : size ≤ 49152)
    (len : c.length = size) (le : g + fee ≤ 2^64) (dear : 32000 ≤ fee) :
    g - g/64 + EVM.Deployment.base c < 2^64 := by
  have price := base_le c
  have words : EVM.words c.length ≤ 1536 := by unfold EVM.words; omega
  rw [len] at price words
  have big : modulus = 2^256 := rfl
  omega

private theorem at_same [H : Hash] {asked : List Bytes} {x y : Account} {φ : Phase}
    (h : C.At asked x φ) (code : y.code = x.code) (storage : y.storage = x.storage)
    (transient : y.transient = x.transient) (ether : x.balance ≤ y.balance) : C.At asked y φ := by
  obtain ⟨xc,xs,xt,_,_,_⟩ := x
  obtain ⟨yc,ys,yt,_,_,_⟩ := y
  cases code
  cases storage
  cases transient
  exact ⟨h.code,h.fixed,h.words,h.brief,h.quiet,h.keyed,h.phase,fun s e => (h.covered s e).more ether⟩

private theorem transfer_state {S : Type} (l : Ledger S) (a b : Address) (v : Nat) :
    (l.transfer a b v).state = l.state := by
  unfold Ledger.transfer; split <;> rfl

/-- `LocalCreate.finish` and `Birth.settle` draw the same conclusions. -/
private theorem finish_raised [H : Hash] {asked : List Bytes} {paused : Process} {out : EVM.Storage.Outcome}
    {v : Talk} (apart : p.env.owner ≠ me) (at_ : v.fresh = me) (after : v.after = q.journal)
    (from_ : v.parent = p) (owner : paused.env.owner = p.env.owner)
    (given : v.given = gas) (used : v.used = paused.env.gas + gas - q.env.gas) (known : out.1 ≠ .unsupported)
    (ran : localRun ((order p me value gas c extra).entry c) ((order p me value gas c extra).frame c) = out)
    (native : precompile me = false)
    (begins : ∃ b, birth (order p me value gas c extra) c = some b ∧
      C.Begins init asked need (order p me value gas c extra) b)
    (same : C.initcode init (order p me value gas c extra) = c) (paid : c.length ≤ 49152)
    (h : LocalCreate.finish paused (LocalCreate.attempt p.journal p.env.owner me) me value out = .next q) :
    C.Raised asked need extra value v (match q.cpu.stack with | [] | 0 :: _ => .failed q.returnData | a :: _ => .returned [a])
      ∨ me.val = 0 := by
  let o := order p me value gas c extra
  have run_ : eval (o.entry c) (start (o.entry c) (o.frame c)) = observe (o.entry c) me out := by
    have := Execution.run_storage (j := o.entry c) (f := o.frame c) native (by rw [ran]; exact known)
    rw [Execution.run,ran] at this
    refine Eq.trans (Eq.symm ?_) this
    exact ite_eq_right (show ¬ precompile me = true by rw [native]; nofun)
  obtain ⟨b,made,begins⟩ := begins
  have enough : ¬ (49152 < c.length ∨ o.gas < o.intrinsic c) := by
    change ¬ (_ ∨ gas + EVM.Deployment.base c < EVM.Deployment.base c + 0)
    omega
  unfold birth at made
  rw [ite_eq_right enough,run_] at made
  have low (h : o.gas < o.intrinsic (C.initcode init o) + need) : v.given < need := by
    rw [same] at h
    change gas + EVM.Deployment.base c < EVM.Deployment.base c + 0 + need at h
    omega
  have about : ctx (o.entry c) (o.frame c) = v.birth value := by
    rw [order_ctx apart]
    subst from_ at_
    rfl
  -- The gas that the constructor leaves goes back to the creator.
  have thrifty {left : Nat} (rest : o.left c = left) (gave : q.env.gas = paused.env.gas + left)
      (bound : o.gas ≤ o.left (C.initcode init o) + (o.intrinsic (C.initcode init o) + need)) : v.used ≤ need := by
    rw [same,rest] at bound
    change gas + EVM.Deployment.base c ≤ left + (EVM.Deployment.base c + 0 + need) at bound
    omega
  have spent (e : b = .exhausted) : v.given < need := by
    subst e
    cases begins with
    | short h => exact low h
  obtain ⟨res,post⟩ := out
  cases res with
  | unsupported => exact absurd rfl known
  | exception =>
    cases h
    exact .inl (.short (spent (Option.some.inj made).symm))
  | done rev data left =>
    cases rev with
    | true =>
      cases h
      have made : b = .failed data := (Option.some.inj made).symm
      subst made
      cases begins with
      | failed why _ flow paid =>
        rw [same,about] at flow
        exact .inl (.failed why flow (thrifty (by unfold Order.left; rw [run_]; rfl) rfl paid))
    | false =>
      change (if _ then _ else _) = some b at made
      unfold LocalCreate.finish at h
      dsimp only at h
      by_cases ok : EVM.Deployment.validCode data ∧ EVM.Deployment.deposit data ≤ left
      · rw [ite_eq_left ok] at made h
        have made := (Option.some.inj made).symm
        subst made
        cases h
        cases zero : me.val with
        | zero => exact .inr rfl
        | succ n =>
        left
        cases begins with
        | done j r flow logs ready _ paid =>
          have cheap := thrifty (by unfold Order.left; rw [run_]; rfl) rfl paid
          rw [same,about] at flow
          change C.Raised asked need extra value v (.returned [_])
          rw [← zero,← at_]
          refine .done r flow ?_ ?_ cheap
          · rw [after,at_]
            refine at_same ready ?_ ?_ ?_ ?_
            · exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
            · exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
            · change (Ledger.transfer (LocalCreate.attempt p.journal p.env.owner me).ledger
                paused.env.owner me value).state.transient me = (o.entry c).ledger.state.transient me
              rw [transfer_state,o.entry_state]
              rfl
            · change (o.entry c).ledger.balance me ≤ (Ledger.transfer (LocalCreate.attempt p.journal p.env.owner me).ledger
                paused.env.owner me value).balance me
              rw [owner]
              refine Nat.le_of_eq ?_
              change (Ledger.transfer (order p me value gas c extra).world.ledger p.env.owner me value).balance me = _
              unfold Ledger.transfer
              split <;> rfl
          · rw [after,at_,from_]
            exact logs
      · rw [ite_eq_right ok] at made h
        cases h
        exact .inl (.short (spent (Option.some.inj made).symm))

/-- The world of such a transaction. Only the creator and the new address differ from the world of the CREATE. -/
def Talk.site (v : Talk) : State :=
  let j := LocalCreate.attempt v.parent.journal v.parent.env.owner v.fresh
  let a := j.ledger.state
  {j with ledger := {j.ledger with state := {a with
    current := fun b => if b = v.fresh then fun _ => 0 else a.current b
    original := fun b => if b = v.fresh then fun _ => 0 else a.original b}}}

/-- Both ways to create a contract leave the same world. -/
private theorem install_deposited {code : Bytes} {post : EVM.Storage.State} :
    LocalCreate.install (LocalCreate.attempt p.journal p.env.owner me) p.env.owner me value code post =
      deposited me code (patch ((order p me value gas c extra).entry c) me post) := by
  unfold LocalCreate.install deposited patch Order.entry order Ledger.transfer
  dsimp only
  by_cases pays : value = 0 ∨ p.env.owner = me
  · simp only [ite_eq_left pays]
    congr 1
    congr 1
    · congr 1 <;> funext b <;> split <;> simp_all
    · funext b; split <;> simp_all
  · simp only [ite_eq_right pays]
    congr 1
    congr 1
    · congr 1 <;> funext b <;> split <;> simp_all
    · funext b; split <;> simp_all

/-- If the CREATE makes a contract, then so does the transaction. -/
private theorem finish_born [H : Hash] {paused : Process} {out : EVM.Storage.Outcome}
    (owner : paused.env.owner = p.env.owner) (known : out.1 ≠ .unsupported)
    (ran : localRun ((order p me value gas c extra).entry c) ((order p me value gas c extra).frame c) = out)
    (native : precompile me = false) (paid : c.length ≤ 49152)
    (h : LocalCreate.finish paused (LocalCreate.attempt p.journal p.env.owner me) me value out = .next q)
    (made : ¬ (match q.cpu.stack with | [] | 0 :: _ => Spec.Reply.failed q.returnData | a :: _ => .returned [a]).Fails) :
    birth (order p me value gas c extra) c = some (.created q.journal) := by
  let o := order p me value gas c extra
  have run_ : eval (o.entry c) (start (o.entry c) (o.frame c)) = observe (o.entry c) me out := by
    have := Execution.run_storage (j := o.entry c) (f := o.frame c) native (by rw [ran]; exact known)
    rw [Execution.run,ran] at this
    refine Eq.trans (Eq.symm ?_) this
    exact ite_eq_right (show ¬ precompile me = true by rw [native]; nofun)
  have enough : ¬ (49152 < c.length ∨ o.gas < o.intrinsic c) := by
    change ¬ (_ ∨ gas + EVM.Deployment.base c < EVM.Deployment.base c + 0)
    omega
  unfold birth
  rw [ite_eq_right enough,run_]
  obtain ⟨res,post⟩ := out
  cases res with
  | unsupported => exact absurd rfl known
  | exception => cases h; exact absurd trivial made
  | done rev data left =>
    cases rev with
    | true => cases h; exact absurd trivial made
    | false =>
      unfold LocalCreate.finish at h
      dsimp only at h
      split at h
      next ok =>
        cases h
        change (if _ then _ else _) = _
        rw [ite_eq_left ok]
        refine congrArg (some ∘ Birth.created) (Eq.symm ?_)
        exact (by rw [owner] : _ = LocalCreate.install _ p.env.owner me value data post).trans install_deposited
      · cases h; exact absurd trivial made

/-- A creator runs code of its own account. -/
theorem creator_alive (creates : Creates p) (routed : p.env.codeAt = p.env.owner) :
    p.journal.ledger.code p.env.owner ≠ [] := by
  intro empty
  unfold Creates Execution.image at creates
  rw [routed,empty] at creates
  rw [List.getElem?_nil] at creates
  exact absurd creates (by decide)

/-- CREATE has an answer only if the initcode stayed on the interpreter of CREATE. -/
private theorem finish_known {paused : Process} {j : State} {out : EVM.Storage.Outcome}
    (h : LocalCreate.finish paused j me value out = .next q) : out.1 ≠ .unsupported := by
  obtain ⟨res,post⟩ := out
  intro e
  cases e
  cases h

/-- One CREATE with the initcode of a certified package, by any code. If it makes a contract, the
    transaction `o` makes the same one. -/
theorem Package.Constructor.raises [H : Hash] {asked : List Bytes} (cert : C.Constructor init need)
    (safe : ¬ Collides H C.layout.risk asked) (fit : Fit p)
    (alive : p.journal.ledger.code p.env.owner ≠ []) {v : Talk} (here : v = ⟨p,.created q⟩)
    (clean : Vacant (account v.fresh p.journal))
    (odd : ¬ v.Odd) (creates : Creates p) (go : LocalCreate.step p = .next q)
    (sent : v.makes = some (value,init ++ extra)) (tick : C.Ticks (blockTime p.journal))
    (known : ∀ b ∈ (moveCreate p).asked H, b ∈ asked) :
    let answer := v.reply (.create "" [] [] 0)
    C.Raised asked need extra value v answer ∧ (¬ answer.Fails → p.env.owner ≠ v.fresh) ∧
      (¬ answer.Fails → p.env.readOnly = false ∧ ∃ o : Order, o.world = v.site ∧ o.me = v.fresh ∧ o.data = extra ∧
        o.sender = p.env.owner ∧ o.Lawful ∧ (∀ b ∈ (birthGame o (C.initcode init o)).asked H, b ∈ asked) ∧
        birth o (C.initcode init o) = some (.created q.journal)) := by
  subst here
  have native : precompile (Talk.mk p (.created q)).fresh = false :=
    Bool.eq_false_iff.mpr fun h => odd (.inr h)
  unfold LocalCreate.step at go
  unfold moveCreate at known
  have op : (Execution.image p)[p.cpu.pc]?.getD 0 = 0xf0 := creates
  rw [ite_eq_left op] at go known
  unfold Talk.makes at sent
  dsimp only at sent
  generalize stk : p.cpu.stack = stack at go known sent
  match stack with
  | [] | [_] | [_,_] => contradiction
  | value' :: off :: size :: rest =>
  dsimp only at go known sent
  have ⟨e,code⟩ := Prod.mk.inj (Option.some.inj sent)
  subst e
  unfold LocalCreate.create at go
  unfold createStep at known
  dsimp only at go known
  split at go
  · contradiction
  next stop =>
  rw [ite_eq_right stop] at known
  split at go
  next busy =>
    cases go
    refine ⟨.barred ?_,fun h => absurd trivial h,fun h => absurd trivial h⟩
    rcases busy with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  next busy =>
  rw [ite_eq_right busy] at known
  split at go
  next taken =>
    cases go
    exact ⟨.barred (.inr (.inr (.inr taken))),fun h => absurd trivial h,fun h => absurd trivial h⟩
  next free =>
  rw [ite_eq_right free,Game.asked_bind] at known
  have free' : p.journal.ledger.nonce (Talk.mk p (.created q)).fresh = 0 ∧
      p.journal.ledger.code (Talk.mk p (.created q)).fresh = [] :=
    ⟨Decidable.not_not.mp fun h => free (.inl h),Decidable.not_not.mp fun h => free (.inr h)⟩
  have clean := clean free'.2 free'.1
  generalize at_ : (Talk.mk p (.created q)).fresh = me at free' clean native
  have at' : EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner) = me := at_
  rw [at'] at go known
  have apart : p.env.owner ≠ me := fun e => alive (e ▸ free'.2)
  have size_ : (EVM.slice p.cpu.memory off size).length = size := slice_length ..
  have fee : 32000 ≤ LocalCreate.cost p.cpu.memory off size := by unfold LocalCreate.cost; omega
  have given : (Talk.mk p (.created q)).given = p.env.gas - LocalCreate.cost p.cpu.memory off size -
      (p.env.gas - LocalCreate.cost p.cpu.memory off size) / 64 := by
    unfold Talk.given Talk.budget
    dsimp only
    rw [stk]
  have used : (Talk.mk p (.created q)).used = p.env.gas - LocalCreate.cost p.cpu.memory off size -
      (p.env.gas - LocalCreate.cost p.cpu.memory off size - (p.env.gas - LocalCreate.cost p.cpu.memory off size) / 64) +
      (p.env.gas - LocalCreate.cost p.cpu.memory off size - (p.env.gas - LocalCreate.cost p.cpu.memory off size) / 64) -
      q.env.gas := by
    unfold Talk.used Talk.budget
    dsimp only
    rw [stk]
    dsimp only
    omega
  have room : p.env.gas - LocalCreate.cost p.cpu.memory off size + LocalCreate.cost p.cpu.memory off size
      ≤ 2^64 := by have := fit.gas; omega
  have low := spare_gas (c := EVM.slice p.cpu.memory off size) (by omega) size_ room fee
  have lawful : (order p me value' _ _ extra).Lawful :=
    order_lawful apart free'.2 free'.1 clean native (by omega) fit.ether low
  have same : C.initcode init (order p me value' (p.env.gas - LocalCreate.cost p.cpu.memory off size -
      (p.env.gas - LocalCreate.cost p.cpu.memory off size) / 64) (EVM.slice p.cpu.memory off size) extra) =
      EVM.slice p.cpu.memory off size := code.symm
  have runs := finish_known go
  rw [← order_run (extra := extra)] at runs
  have asks := order_asks runs fun b m => known b (List.mem_append_left _ m)
  have begins := cert.creates lawful (by exact tick) (by rw [same]; exact asks) safe
  rw [same] at begins
  have := finish_raised (v := ⟨p,.created q⟩) apart at_ rfl rfl (by exact rfl) given used
    (by rw [← order_run]; exact runs) order_run native begins same (by rw [size_]; omega) (h := go)
  rcases this with done | zero
  · refine ⟨done,fun _ => apart,fun made => ⟨Bool.eq_false_iff.mpr fun h => stop (.inl h),_,?_,rfl,rfl,rfl,lawful,?_,?_⟩⟩
    · unfold Talk.site; rw [at_]; rfl
    · rw [same]; exact asks
    · rw [same]
      exact finish_born (by exact rfl) (by rw [← order_run]; exact runs) order_run native (by rw [size_]; omega) go made
  · exact absurd (.inl (by rw [at_]; exact zero)) odd

end

/-! ### The history of a created contract -/

/-- Facts of every transaction. It executes the code of the account it is sent
    to, and transient storage is empty when it starts. -/
structure Transaction.Proper (i : Transaction) : Prop where
  sane : Sane i.world i.frame
  plain : i.frame.codeAt = i.frame.owner
  empty : ∀ a, i.world.ledger.state.transient a = fun _ => 0
  /-- Precompiled contracts are not modelled. -/
  native : World.Calls.precompile i.frame.codeAt = false

/-- From its creation on, a contract follows its specification. `later` are the
    calls and creations of the same outer frame after it, and `rest` are the
    transactions after this one. A failed transaction leaves no contract. -/
structure Package.Lives (C : Package) [Hash] (asked : List Bytes) (i : Transaction) (v : Talk)
    (later : List Talk) (rest : List Transaction) (s : Spec.State) : Prop where
  calls : ∀ u ∈ later, ∀ t b, u.result = .called t b → C.Observed asked v.fresh t.entry t.child b
  after : ∀ o, LocalCreate.run i.world i.frame = some o → o.exit.success = true →
    ∃ t, C.Moves v.fresh i.time none s t ∧ C.At asked (account v.fresh o.pending) (.idle t) ∧
      (Lawful C.CountsEther v.fresh rest o.pending → C.Timed rest → C.Explains asked v.fresh rest t)

/-- Whatever a history creates from this initcode is an instance of the
    package. The outer frames of the transactions may do so, whoever they
    belong to. -/
def Package.Grows (C : Package) (init : Bytes) (need : Nat) [Hash] (asked : List Bytes) :
    List Transaction → Prop
  | [] => True
  | i :: rest => (i.Proper → C.Ticks i.time → ∀ before v later,
      talks (i.frame.gas+1) (start i.world i.frame) = before ++ v :: later →
      ∀ value data, v.makes = some (value,init ++ data) → ¬ v.Odd →
        let answer := v.reply (.create "" [] [] 0)
        C.Raised asked need data value v answer ∧
          (¬ answer.Fails → ∀ s, C.At asked (account v.fresh v.after) (.idle s) →
            C.Lives asked i v later rest s)) ∧
      ∀ o, LocalCreate.run i.world i.frame = some o → Grows C init need asked rest

section
variable {C : Package} {init : Bytes} {need : Nat} [H : Hash] {asked : List Bytes}

/-- The certificate of a package covers the contracts that others create. -/
theorem Package.Certificate.grows (cert : C.Certificate init need)
    (safe : ¬ Collides H C.layout.risk asked) (txs : List Transaction) (j : State)
    (known : ∀ b ∈ hashedRuns Transaction.turn txs j, b ∈ asked) : C.Grows init need asked txs := by
  induction txs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    rw [hashedRuns] at known
    refine ⟨fun proper tick before v later split_ value data sent odd => ?_,?_⟩
    · obtain ⟨x,res⟩ := v
      obtain ⟨q,rfl⟩ : ∃ q, res = .created q := by
        unfold Talk.makes at sent
        cases res with
        | created q => exact ⟨q,rfl⟩
        | refused | called | answered => contradiction
      have native : ¬ World.Calls.precompile i.frame.codeAt = true := by rw [proper.native]; nofun
      have asks : ∀ b ∈ (followCreate i.world (i.frame.gas+1) (start i.world i.frame)).asked H,
          b ∈ asked := fun b m => known b (List.mem_append_left _ (by
        rw [Transaction.turn,factoryGame,ite_eq_right native]; exact m))
      have point := talks_point (p := start i.world i.frame) proper.plain proper.sane.start asks split_
      have plain := point.stays.plain proper.plain
      have here : blockTime x.journal = i.time := point.time
      have same : blockTime q.journal = i.time := (top_time point.step).trans here
      have ⟨raised,apart,_⟩ := cert.creation.raises safe point.fit (creator_alive point.creates plain) rfl
        (point.vacant _ fun me _ _ => proper.empty me) odd point.creates point.step sent
        (by rw [here]; exact tick) point.asks
      refine ⟨raised,fun real s ready => ?_⟩
      have apart := apart real
      obtain ⟨m,rfl,tail,ends⟩ := point.rest
      have native' : World.Calls.precompile (Talk.mk x (.created q)).fresh = false :=
        Bool.eq_false_iff.mpr fun h => odd (.inr h)
      have D := cert.runtime.disciplined native' safe
      have tick' : C.Ticks (blockTime q.journal) := by rw [same]; exact tick
      have fit := top_fit point.fit point.step
      have foreign : q.env.owner ≠ (Talk.mk x (.created q)).fresh := by
        rw [(top_stays point.step).1]; exact apart
      have tail' : ∀ b ∈ (followCreate q.journal m q).asked H, b ∈ asked := by
        rw [follow_entry (k := i.world)]; exact tail
      have ⟨head,close_⟩ := top_walk D (fun _ ⟨_,_,h⟩ => h.code.solid cert.code) fit foreign
        (entry := q.journal) ⟨tick',_,ready⟩ ⟨tick',_,ready⟩ (D.refl _) tail'
      refine ⟨fun u mem t b e => ?_,fun o ran good => ?_⟩
      · have ⟨sane,ran,mine⟩ := talks_known fit tail' u mem t b e
        have ⟨routed,inv,_⟩ := head u mem t b e
        have kept := D.call routed sane inv mine ran
        exact ⟨kept.meets,kept.nested⟩
      · have drive : LocalCreate.drive i.world (i.frame.gas+1) (start i.world i.frame) = some o := by
          rw [LocalCreate.run,ite_eq_right native] at ran; exact ran
        have ⟨_,rel⟩ := close_ o (drive_entry (ends o drive) good)
        obtain ⟨ψ,after,later,_⟩ := rel.2.2.2 _ ready
        rw [show (account _ q.journal).time = i.time from same] at later
        cases later with
        | idle moves =>
        refine ⟨_,moves,after,fun lawful timed => ?_⟩
        refine cert.runtime.explains native' cert.code cert.creation.counts safe rest after lawful timed fun b m =>
          known b (List.mem_append_right _ ?_)
        rw [Transaction.turn,factoryGame_eval,ran]; exact m
    · intro o ran
      refine ih o.pending fun b m => known b (List.mem_append_right _ ?_)
      rw [Transaction.turn,factoryGame_eval,ran]; exact m

end
end Hence.Core
