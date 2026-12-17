import FormalEVM.IR.Auto.ServiceCollector
import FormalEVM.IR.Auto.ServiceFind
import FormalEVM.IR.Auto.ServiceLiquidityPath
import FormalEVM.Market.Liquidity.Seed
import FormalEVM.Market.Request
import FormalEVM.World.ReadPath.Ops

/-! First issuance. Check the actual registry response before the two writes.
    The caller of the proof supplies the token and factory slots, never a
    promise about the behavior of the factory. -/
namespace FormalEVM.IR.Auto.ServiceSeed
open EVM World.Execution
open World hiding Bytes
open Market
open Market.Liquidity (firstBill fresh)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

structure Site where
  first : Nat
  find : Nat
  gas : Nat
  registry : Nat
  collect : Nat
  issued : Nat

def fee (t : Storage.State) := 5 + Storage.sloadCost (t.warm 0) + 11

def Start (code : Bytes) (s : Site) : Prop :=
  ∀ i e t, Storage.Plain code i e ⟨s.first+4,[],[]⟩ t (fee t)
    ⟨s.find,[t.current 0,s.registry],[]⟩ (t.touch 0)

def amount (i : Input) := read 32 (i.data.drop 36)

def landing (s : Site) (tokens cash : Nat) (m : Bytes) : EVM.Frame :=
  ⟨s.collect,[tokens,s.issued,tokens,cash],m⟩

/-- The two writes have distinct fee and gas requirements, even for a
    no-op or a dirty slot. The headroom check belongs at each SSTORE. -/
def Writes (code : Bytes) (s : Site) : Prop :=
  ∀ i (e : Storage.Env) t cash m, e.static = false → e.caller < 2^160 →
    let b := firstBill t e cash
    Storage.Path code i e ⟨s.registry+7,[cash],m⟩ t b.used b.required
      (landing s (amount i) cash m) (fresh t e cash)

def confirm (code : Bytes) (bad pc : Nat) :=
  Region.sees code pc [.op 0x5b,.op 0x30,.op 0x18,.lit 1 bad,.op 0x57,.op 0x47]

structure Certificate (code : Bytes) (bad : Nat) (s : Site) : Prop where
  acquire : Gate.Acquire code s.first
  lookup : ∃ a b, ServiceFind.Certificate code bad s.find s.gas a b
  resume : s.registry ∈ jumpdests code
  valid : s.issued ∈ jumpdests code
  start : Start code s
  check : confirm code bad s.registry = true
  writes : Writes code s

variable {code : Bytes} {bad : Nat} {s : Site} {p : Process}
  {asset target : Address} {m : Bytes} {x : Nat}

theorem Certificate.guard (h : Certificate code bad s) (d : Snapshot) (x : Nat) (m : Bytes) :
    ReadPath code d ⟨s.registry,[x],m⟩ 19
      ⟨if d.owner = x then s.registry+6 else bad,[],m⟩ ∧
    ReadPath code d ⟨s.registry+6,[],m⟩ 5 ⟨s.registry+7,[d.balance],m⟩ := by
  obtain ⟨_,_,lookup⟩ := h.lookup
  have ok := h.check
  simp only [confirm,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨dest,addr,diff,⟨lit,n⟩,branch,self,_⟩ := ok
  refine ⟨?_,ReadPath.selfbalance self (by decide)⟩
  refine ReadPath.first (ReadPath.dest dest (by simp)) (by decide) ?_
  refine ReadPath.first (ReadPath.address addr (by simp)) (by decide) ?_
  refine ReadPath.first (g:=3) (b:=⟨s.registry+3,[d.owner ^^^ x],m⟩)
    (ReadPath.one (by simp only [EVM.step,diff]) (by simp)) (by decide) ?_
  refine ReadPath.first (ReadPath.push1 _ lit n (by simp)) (by decide) ?_
  simpa only [Proof.xor_zero] using
    ReadPath.branch (m:=m) (xs:=[]) (d:=d) (cond:=d.owner ^^^ x) branch lookup.gate.gate.valid (by decide)

def book (p : Process) := project p.journal p.env.owner

def finding (p : Process) (s : Site) : Process :=
  let q := Gate.acquire p
  applyStorage q (fee (book q)) ⟨s.find,[(book q).current 0,s.registry],[]⟩ ((book q).touch 0)

def registryCall (p : Process) (s : Site) (asset : Address) :=
  Find.readyAt s.gas (finding p s) asset s.registry []

def minting (p : Process) (s : Site) :=
  next p 24 ⟨s.registry+7,[(snapshot p).balance],p.cpu.memory⟩ p.journal

def bill (p : Process) :=
  firstBill (book p) (context p.journal p.env) (snapshot p).balance

def collecting (p : Process) (s : Site) :=
  applyStorage p (bill p).used (landing s (amount (Pure.input p.env)) (snapshot p).balance p.cpu.memory)
    (fresh (book p) (context p.journal p.env) (snapshot p).balance)

def low (j : State) (p : Process) (cost : Nat) (k : Option Outcome) :=
  if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩ else k

def reply (j : State) (p : Process) (s : Site) (x : Nat)
    (k : Process → Option Outcome := eval j) :=
  let q := minting p s
  if p.env.owner.val = x then low j p 24 <| low j q (bill q).required <| k (collecting q s)
  else Gate.rejected j p 24

theorem Certificate.reply (h : Certificate code bad s) (img : image p = code)
    (cpu : p.cpu = ⟨s.registry,[x],p.cpu.memory⟩) (rw : p.env.readOnly = false) (j : State) :
    eval j p = reply j p s x := by
  obtain ⟨test,bal⟩ := h.guard (snapshot p) x p.cpu.memory
  change ReadPath code (snapshot p) _ _ ⟨if p.env.owner.val = x then _ else _,_,_⟩ at test
  unfold ServiceSeed.reply low
  dsimp only
  split
  next yes =>
    rw [ite_eq_left yes] at test
    have path : Gate.Linear p 24 (minting p s) := (test.trans bal) p img rfl cpu
    split
    · exact path.low (by assumption) j
    next enough =>
      rw [path.paid (Nat.le_of_not_lt enough) j]
      let q := minting p s
      have save := h.writes (Pure.input q.env) (context q.journal q.env) (book q)
        (snapshot q).balance q.cpu.memory rw p.env.sender.isLt
      rw [← show image q = code from img] at save
      split
      · exact storage_short (p:=q) save (by assumption) j
      next paid => exact eval_storage (p:=q) save (Nat.le_of_not_lt paid) j
  next no =>
    rw [ite_eq_right no] at test
    obtain ⟨_,_,lookup⟩ := h.lookup
    refine Gate.Deny.linear (d:=bad) ?_ (test p img rfl cpu) rfl (by decide) j
    change Gate.Deny (image p) bad
    rw [img]
    exact lookup.gate.deny

/-- Execute the actual child. A missing result stays missing. Failed calls,
    short outputs and dirty addresses never reach the minting continuation. -/
def invoke (j : State) (q : Process) (target asset : Address) (s : Site)
    (k : Process → Option Outcome := eval j) : Option Outcome :=
  if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then Gate.rejected j (StaticRead.declined q target [s.registry]) 32
  else (run (StaticRead.entry q target) (StaticRead.child q target (Exchange.Factory.query asset))).bind
    fun a =>
      let t := StaticRead.finish q target (Exchange.Factory.query asset) [s.registry] a
      match StaticRead.answer a.exit with
      | none => Gate.rejected j t (StaticRead.addressCost a.exit)
      | some n => low j t 65 (reply j (Gate.back t s.registry [n] 65) s n k)

theorem Certificate.invoke (h : Certificate code bad s) (img : image p = code)
    (rw : p.env.readOnly = false) (target asset : Address) (j : State) :
    Find.invoke j p target asset s.registry [] = ServiceSeed.invoke j p target asset s := by
  unfold Find.invoke ServiceSeed.invoke
  split
  · rfl
  split
  · rfl
  cases ran : run (StaticRead.entry p target) (StaticRead.child p target (Exchange.Factory.query asset)) with
  | none => rfl
  | some a =>
    simp only [Option.bind,Find.settle]
    cases ok : StaticRead.answer a.exit with
    | none => rfl
    | some n =>
      let t := StaticRead.finish p target (Exchange.Factory.query asset) [s.registry] a
      exact congrArg (low j t 65) (h.reply (p:=Gate.back t s.registry [n] 65)
        ((StaticRead.image_eq ran [s.registry]).trans img) rfl rw j)

def outcome (j : State) (p : Process) (s : Site) (target asset : Address)
    (k : Process → Option Outcome := eval j) :=
  if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
  else low j p (105 + fee (book (Gate.acquire p))) <|
    low j (finding p s) (Find.fee (finding p s)) <|
      invoke j (registryCall p s asset) target asset s k

theorem Certificate.eval (h : Certificate code bad s) (img : image p = code)
    (cpu : p.cpu = ⟨s.first,[],[]⟩)
    (coin : (book p).current 0 = asset.val) (factory : (book p).current Find.slot = target.val)
    (j : State) : eval j p = outcome j p s target asset := by
  have lock : Gate.Acquire (image p) p.cpu.pc := by rw [img,cpu];exact h.acquire
  have room : p.cpu.stack.length ≤ 1022 := by rw [cpu];simp
  unfold outcome low
  split
  · exact lock.static room (by assumption) j
  next no =>
    have rw := Bool.eq_false_iff.mpr no
    let q := Gate.acquire p
    have path : Gate.Linear p (105+fee (book q)) (finding p s) := by
      refine (lock.path_rw room rw).trans (more:=fee (book q)) ?_
      apply Gate.Linear.storage
      have here : q.cpu = ⟨s.first+4,[],[]⟩ := by
        change {p.cpu with pc:=p.cpu.pc+4} = _
        rw [cpu]
      rw [show image q = code from img, here]
      exact h.start _ _ _
    split
    · exact path.low (by assumption) j
    next paid =>
      let t := finding p s
      have stack : t.cpu.stack = [asset.val,s.registry] := by
        change [(book p).current 0,s.registry] = _
        rw [coin]
      have slot : (project t.journal t.env.owner).current Find.slot = target.val := by
        change (project (patch q.journal q.env.owner ((book q).touch 0)) q.env.owner).current Find.slot = _
        rw [project_patch]
        exact factory
      obtain ⟨_,_,lookup⟩ := h.lookup
      rw [path.paid (Nat.le_of_not_lt paid) j,
        lookup.checked (p:=finding p s) (asset:=asset) (target:=target) img rfl stack slot
          (by decide) h.resume j,
        h.invoke (p:=Find.readyAt s.gas (finding p s) asset s.registry []) img rw target asset j]
      rfl

theorem request (p : Process) (s : Site) (target asset : Address) :
    let q := registryCall p s asset
    Request.Binds q (Exchange.Factory.request target asset)
      (StaticRead.child q target (Exchange.Factory.query asset)) :=
  Request.factory _ _ _

theorem Certificate.blocked (h : Certificate code bad s) (img : image p = code)
    (owner : p.env.codeAt = p.env.owner) {a : Outcome}
    (ran : let q := registryCall p s asset
      run (StaticRead.entry q target) (StaticRead.child q target (Exchange.Factory.query asset)) = some a) :
    let q := registryCall p s asset
    Gate.Covered p.env.owner (StaticRead.entry q target)
      (StaticRead.child q target (Exchange.Factory.query asset)) a := by
  obtain ⟨_,_,lookup⟩ := h.lookup
  exact lookup.blocked (p:=finding p s) (asset:=asset) (target:=target)
    (ret:=s.registry) (xs:=[]) img owner (Gate.acquired p) ran

theorem tokenKept (u : Process) (s : Site) :
    (book (collecting u s)).current 0 = (book u).current 0 := by
  change (project (patch u.journal u.env.owner
    (fresh (book u) (context u.journal u.env) (snapshot u).balance)) u.env.owner).current 0 = _
  rw [project_patch,fresh,Storage.State.store_other _ _ (by unfold LP.units;omega),
    Market.Liquidity.issued,Storage.State.store_other _ _ (by decide)]

private theorem readsKept (p : Process) (s : Site) (asset : Address) :
    (book (registryCall p s asset)).current = (book p).current := by
  let v := finding p s
  change (project (patch v.journal v.env.owner ((book v).touch Find.slot)) v.env.owner).current = _
  rw [project_patch]
  let f := Gate.acquire p
  change (project (patch f.journal f.env.owner ((book f).touch 0)) f.env.owner).current = _
  rw [project_patch]
  rfl

private theorem unchanged {q t : Process} (owner : t.env.owner = q.env.owner)
    (same : t.journal.ledger = q.journal.ledger) (held : Gate.locked q.journal q.env.owner) :
    (book t).current = (book q).current ∧ (snapshot t).balance = (snapshot q).balance ∧
      Gate.locked t.journal t.env.owner := by
  simpa [book,project,same,owner,snapshot,Gate.locked] using held

/-- The registry cannot modify the values needed for collection. This holds
    for any reply, even one which will fail the address check. -/
theorem response (s : Site) {a : Outcome} (n : Nat)
    (ran : let q := registryCall p s asset
      run (StaticRead.entry q target) (StaticRead.child q target (Exchange.Factory.query asset)) = some a) :
    let q := registryCall p s asset
    let t := Gate.back (StaticRead.finish q target (Exchange.Factory.query asset) [s.registry] a)
      s.registry [n] 65
    image t = image p ∧ (book t).current = (book p).current ∧
      (snapshot t).balance = (snapshot p).balance ∧ Gate.locked t.journal t.env.owner ∧
      t.cpu.memory.length = 64 := by
  intro q t
  have same : t.journal.ledger = q.journal.ledger := StaticRead.ledger ran [s.registry]
  obtain ⟨kept,cash,locked⟩ := unchanged (q:=q) (t:=t) rfl same (Gate.acquired p)
  refine ⟨StaticRead.image_eq ran [s.registry],kept.trans (readsKept p s asset),cash,locked,?_⟩
  have len : q.cpu.memory.length = 36 := by
    change (Find.payload asset []).length = 36
    simp [Find.payload,Exchange.Factory.query]
  change (StaticRead.memory q a.exit).length = 64
  rw [StaticRead.memory_length (by omega),len]
  decide

/-- Boundary with the shared token collector after both writes. -/
theorem Certificate.charge (h : Certificate code bad s) {perform gas : Nat}
    (charge : ServiceCharge.Certificate code bad s.collect perform gas)
    (img : image p = code) (coin : (book p).current 0 = asset.val)
    (held : Gate.locked p.journal p.env.owner) (room : p.cpu.memory.length = 64) (j : State) :
    let b := collecting (minting p s) s
    let sold := amount (Pure.input p.env)
    Gate.locked b.journal b.env.owner ∧
      World.Execution.eval j b = ServiceCharge.outcome j b perform gas s.issued sold asset
        [sold,(snapshot p).balance] (World.Execution.eval j) := by
  intro b sold
  have saved := (tokenKept (minting p s) s).trans coin
  exact ⟨held,charge.checked (p:=b) (sold:=sold) (tail:=[sold,(snapshot p).balance])
    img rfl room (read_lt 32 ((Pure.input p.env).data.drop 36)) saved (by simp) h.valid j⟩

end FormalEVM.IR.Auto.ServiceSeed
