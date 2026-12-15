import FormalEVM.IR.Auto.ServiceReserve
import FormalEVM.Exchange.Trade

/-! The reserve reader restores the original stack. Check the next call
    against its actual saved return address and replay both price kernels
    for any tail. No header names or fixed program counters occur here. -/
namespace FormalEVM.IR.Auto.ServicePriceInputs
open EVM World.Execution DSL.Exchange
open Exchange.Trade (reserves)
set_option maxRecDepth 12000
set_option maxHeartbeats 250000

structure Site where
  entry : Nat
  resume : Nat

abbrev Sites := Direction → Exact → Site

def fromValue : Direction → Exact → Bool
  | .ethToToken, .input => true
  | _, _ => false

/-- Also covers receive, where calldata is empty and the saved limit is 1. -/
def amount (d : Snapshot) (dir : Direction) (e : Exact) :=
  if fromValue dir e then d.input.value else read 32 (d.input.data.drop 4)

def prepOps (value : Bool) : List Region.Insn :=
  if value then [.op 0x34] else [.lit 1 4,.op 0x35]

def offset (value : Bool) := if value then 5 else 7
def prepFee (value : Bool) := if value then 6 else 10

def order (reject : Nat) : Direction → List Region.Insn
  | .ethToToken => [.op 0x5f,.op 0x51,.op 0x34,.op 0x47,.op 0x81,.op 0x81,.op 0x10,
      .lit 1 reject,.op 0x57,.op 3]
  | .tokenToEth => [.op 0x47,.op 0x5f,.op 0x51]

def after (dir : Direction) (e : Exact) (pc : Nat) :=
  pc + offset (fromValue dir e) + (if dir == .ethToToken then 15 else 7)

def fee (dir : Direction) (e : Exact) :=
  prepFee (fromValue dir e) + (if dir == .ethToToken then 48 else 21)

def prelude (code : Bytes) (pc reject : Nat) (dir : Direction) (e : Exact) (s : Site) : Bool :=
  let v := fromValue dir e
  Region.sees code pc ([.op 0x5b,.lit 2 s.resume] ++ prepOps v) &&
  Region.sees code (pc + offset v) (order reject dir ++ [.lit 2 s.entry,.op 0x56]) &&
  decide (s.resume = after dir e pc ∧ s.resume ∈ jumpdests code)

def check (code : Bytes) (pc reject exit : Nat) (dir : Direction) (e : Exact) (s : Site) : Bool :=
  prelude code pc reject dir e s && Exchange.Price.check code s.entry reject exit e

def checks (code : Bytes) (reject exit : Nat) (locks : ServiceReserve.Sites) (sites : Sites) : Bool :=
  let atSite := fun dir e => check code (locks dir e).reserve reject exit dir e (sites dir e)
  Region.sees code exit [.op 0x5b,.op 0x90,.op 0x56] &&
  atSite .ethToToken .input && atSite .ethToToken .output &&
  atSite .tokenToEth .input && atSite .tokenToEth .output &&
  decide ((sites .ethToToken .input).entry = (sites .tokenToEth .input).entry ∧
    (sites .ethToToken .output).entry = (sites .tokenToEth .output).entry)

structure Checked (code : Bytes) (pc reject exit : Nat) (dir : Direction) (e : Exact)
    (s : Site) : Prop where
  checked : check code pc reject exit dir e s = true
  leave : Region.sees code exit [.op 0x5b,.op 0x90,.op 0x56] = true

structure Certificate (code : Bytes) (queryAt reject exit : Nat)
    (locks : ServiceReserve.Sites) (sites : Sites) : Prop where
  reader : ServiceReserve.Certificate code queryAt reject locks
  site : ∀ dir e, Checked code (locks dir e).reserve reject exit dir e (sites dir e)
  shared : ∀ e, (sites .ethToToken e).entry = (sites .tokenToEth e).entry

variable {code : Bytes} {pc reject exit : Nat} {dir : Direction} {e : Exact} {s : Site}
  {d : Snapshot} {xs : List Nat} {m : Bytes} {r : Nat}

theorem certify {queryAt locks sites} (reader : ServiceReserve.Certificate code queryAt reject locks)
    (ok : checks code reject exit locks sites = true) :
    Certificate code queryAt reject exit locks sites := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨out,ei⟩,eo⟩,ti⟩,to'⟩,si,so⟩ := ok
  refine ⟨reader,fun dir e => ⟨?_,out⟩,?_⟩
  · cases dir <;> cases e
    · exact ei
    · exact eo
    · exact ti
    · exact to'
  · intro e
    cases e
    · exact si
    · exact so

theorem Checked.kernel (h : Checked code pc reject exit dir e s) :
    Exchange.Price.check code s.entry reject exit e = true :=
  (Bool.and_eq_true_iff.mp h.checked).2

theorem Checked.resume (h : Checked code pc reject exit dir e s) :
    s.resume = after dir e pc ∧ s.resume ∈ jumpdests code :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.checked).1).2

scoped macro "walk_inputs " ops:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $ops (by first | decide | split <;> decide) ?_]*))

private theorem start (h : Checked code pc reject exit dir e s) (d : Snapshot)
    (width : xs.length ≤ 1017) (m : Bytes) :
    ReadPath code d ⟨pc,xs,m⟩ (prepFee (fromValue dir e))
      ⟨pc + offset (fromValue dir e),amount d dir e::s.resume::xs,m⟩ := by
  have bytes := h.checked
  unfold amount
  cases v : fromValue dir e <;>
    simp only [check,prelude,v,prepOps,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append,
      Region.sees, Bool.and_eq_true, decide_eq_true_eq] at bytes
  · obtain ⟨⟨⟨⟨dest,⟨push,rv⟩,⟨lit,four⟩,load,_⟩,_⟩,_⟩,_⟩ := bytes
    walk_inputs ReadPath.dest dest (by omega), ReadPath.push2 _ push rv (by omega),
      ReadPath.push1 _ lit four (by simp; omega), ReadPath.arg load (by simp; omega)
    exact .refl _
  · obtain ⟨⟨⟨⟨dest,⟨push,rv⟩,val,_⟩,_⟩,_⟩,_⟩ := bytes
    walk_inputs ReadPath.dest dest (by omega), ReadPath.push2 _ push rv (by omega),
      ReadPath.value val (by simp; omega)
    exact .refl _

/-- In the payable direction the guard rejects a frame with an
    inconsistent credited balance before attempting the subtraction. -/
private theorem ether (h : Checked code pc reject exit .ethToToken e s)
    (width : xs.length ≤ 1017) (fits : 0+32 ≤ m.length) (word : read 32 m = r)
    (bound : d.balance < modulus) :
    let a := amount d .ethToToken e
    let paid := d.input.value ≤ d.balance
    ReadPath code d ⟨pc,xs,m⟩ (prepFee (fromValue .ethToToken e) + (if paid then 48 else 34))
      (if paid then ⟨s.entry,(d.balance-d.input.value)::r::a::s.resume::xs,m⟩
        else ⟨reject,d.balance::d.input.value::r::a::s.resume::xs,m⟩) := by
  have bytes := h.checked
  have kernel := h.kernel
  simp only [Exchange.Price.check,Bool.and_eq_true,decide_eq_true_eq] at kernel
  obtain ⟨⟨⟨⟨⟨entry,denied,_⟩,_⟩,_⟩,_⟩,_⟩ := kernel
  simp only [check,prelude,order,List.cons_append,List.nil_append,Region.sees,
    Bool.and_eq_true,decide_eq_true_eq] at bytes
  obtain ⟨⟨⟨_,z,load,val,self,a,b,lt,⟨push,j⟩,br,sub,⟨go,v⟩,jump,_⟩,_⟩,_⟩ := bytes
  refine (start h d width m).trans ?_
  walk_inputs ReadPath.zero z (by simp; omega), ReadPath.load load fits word (by simp; omega),
    ReadPath.value val (by simp; omega), ReadPath.selfbalance self (by simp; omega),
    ReadPath.dup2 a (by simp; omega), ReadPath.dup2 b (by simp; omega),
    ReadPath.lt lt (by simp; omega), ReadPath.push1 _ push j (by simp; omega),
    ReadPath.branch br denied (by simp; omega)
  by_cases safe : d.input.value ≤ d.balance
  · simp only [Proof.flag_zero,Nat.not_lt,ite_eq_left safe]
    walk_inputs ReadPath.sub sub (by simp; omega), ReadPath.push2 _ go v (by simp; omega),
      ReadPath.jump jump entry (by simp; omega)
    rw [show d.balance+modulus-d.input.value = d.balance-d.input.value+modulus by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact .refl _
  · simp only [Proof.flag_zero,Nat.not_lt,ite_eq_right safe]
    exact .refl _

theorem Checked.unpaid (h : Checked code pc reject exit .ethToToken e s)
    (width : xs.length ≤ 1017) (fits : 0+32 ≤ m.length) (word : read 32 m = r)
    (bound : d.balance < modulus) (bad : ¬ d.input.value ≤ d.balance) :
    ReadPath code d ⟨pc,xs,m⟩ (prepFee (fromValue .ethToToken e) + 34)
      ⟨reject,d.balance::d.input.value::r::amount d .ethToToken e::s.resume::xs,m⟩ := by
  simpa only [ite_eq_right bad] using ether h width fits word bound

theorem Checked.tokenPath (h : Checked code pc reject exit .tokenToEth e s)
    (width : xs.length ≤ 1017) (fits : 0+32 ≤ m.length) (word : read 32 m = r) :
    ReadPath code d ⟨pc,xs,m⟩ (fee .tokenToEth e)
      ⟨s.entry,r::d.balance::amount d .tokenToEth e::s.resume::xs,m⟩ := by
  have bytes := h.checked
  have kernel := h.kernel
  simp only [Exchange.Price.check,Bool.and_eq_true,decide_eq_true_eq] at kernel
  obtain ⟨⟨⟨⟨⟨entry,_⟩,_⟩,_⟩,_⟩,_⟩ := kernel
  simp only [check,prelude,order,List.cons_append,List.nil_append,Region.sees,
    Bool.and_eq_true,decide_eq_true_eq] at bytes
  obtain ⟨⟨⟨_,self,z,load,⟨push,v⟩,jump,_⟩,_⟩,_⟩ := bytes
  refine (start h d width m).trans (h:=21) ?_
  walk_inputs ReadPath.selfbalance self (by simp; omega), ReadPath.zero z (by simp; omega),
    ReadPath.load load fits word (by simp; omega), ReadPath.push2 _ push v (by simp; omega)
  exact ReadPath.jump jump entry (by simp; omega)

/-- Enter the common price routine with the pre-payment ETH balance and
    the actual response word ordered according to the trade direction. -/
theorem Checked.path (h : Checked code pc reject exit dir e s)
    (width : xs.length ≤ 1017) (fits : 0+32 ≤ m.length) (word : read 32 m = r)
    (bound : d.balance < modulus) (paid : d.input.value ≤ d.balance)
    (free : dir = .tokenToEth → d.input.value = 0) :
    let pair := reserves dir (d.balance-d.input.value) r
    ReadPath code d ⟨pc,xs,m⟩ (fee dir e)
      ⟨s.entry,pair.1::pair.2::amount d dir e::s.resume::xs,m⟩ := by
  cases dir with
  | ethToToken =>
    have run := ether h width fits word bound
    simp only [ite_eq_left paid] at run
    exact run
  | tokenToEth =>
    simp only [free rfl,Nat.sub_zero]
    exact h.tokenPath width fits word

/-- The no-calldata entry shares this exact path with the payable swap.
    Its limit and recipient must survive below the return address. -/
theorem Checked.receive (h : Checked code pc reject exit .ethToToken .input s)
    (fits : 0+32 ≤ m.length) (word : read 32 m = r) (bound : d.balance < modulus)
    (paid : d.input.value ≤ d.balance) :
    ReadPath code d ⟨pc,[1,d.caller],m⟩ (fee .ethToToken .input)
      ⟨s.entry,[d.balance-d.input.value,r,d.input.value,s.resume,1,d.caller],m⟩ :=
  h.path (xs:=[1,d.caller]) (by simp) fits word bound paid (by simp)

def withPrice (gas reject exit : Nat) (e : Exact) (result : DSL.Result) :=
  gas + Exchange.Price.fee reject exit e result +
    match result with
    | .success _ => 12
    | .failure _ => 0

def charge (reject exit : Nat) (dir : Direction) (e : Exact) (result : DSL.Result) :=
  withPrice (fee dir e) reject exit e result

def landing (reject resume : Nat) (m : Bytes) (xs : List Nat)
    (q : Exchange.Price.Operands) : DSL.Result → EVM.Frame
  | .failure _ => ⟨reject,q.a::q.b::resume::xs,m⟩
  | .success n => ⟨resume,n::xs,m⟩

/-- Reuse both verified price kernels through their shared exit. The saved
    continuation is executed only on success. Failure lands at the gate. -/
theorem execute {entry resume gas x y n : Nat} {source : EVM.Frame}
    (enter : ReadPath code d source gas ⟨entry,x::y::n::resume::xs,m⟩)
    (kernel : Exchange.Price.check code entry reject exit e = true)
    (leave : Region.sees code exit [.op 0x5b,.op 0x90,.op 0x56] = true)
    (valid : resume ∈ jumpdests code) (width : xs.length ≤ 1017)
    (wx : x < modulus) (wy : y < modulus) (wn : n < modulus)
    (pos : 0 < n ∨ e = .output ∧ 0 < x) :
    ReadPath code d source (withPrice gas reject exit e (price e x y n))
      (landing reject resume m xs (Exchange.Price.evaluate e x y n) (price e x y n)) := by
  have line := enter.trans
    (ReadPath.pure (Exchange.Price.runTail kernel d.input m (resume::xs)
      (by simp; omega) x y n wx wy wn pos))
  cases hr : price e x y n with
  | failure _ => rw [hr] at line; exact line
  | success v =>
    rw [hr] at line
    have ok := leave
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨dest,swap,jump,_⟩ := ok
    refine line.trans (h:=12) ?_
    walk_inputs ReadPath.dest dest (by simp [Exchange.Price.landing]; omega),
      ReadPath.swap swap (by simp; omega)
    exact ReadPath.jump jump valid (by simp; omega)

theorem Checked.quoted (h : Checked code pc reject exit dir e s)
    (width : xs.length ≤ 1017) (fits : 0+32 ≤ m.length) (word : read 32 m = r)
    (bound : d.balance < modulus) (paid : d.input.value ≤ d.balance)
    (free : dir = .tokenToEth → d.input.value = 0) (pos : 0 < amount d dir e) :
    let pair := reserves dir (d.balance-d.input.value) r
    let result := ordered dir e (d.balance-d.input.value) r (amount d dir e)
    ReadPath code d ⟨pc,xs,m⟩ (charge reject exit dir e result)
      (landing reject s.resume m xs
        (Exchange.Price.evaluate e pair.1 pair.2 (amount d dir e)) result) := by
  have eth := Nat.lt_of_le_of_lt (Nat.sub_le d.balance d.input.value) bound
  have tokens : r < modulus := word ▸ EVM.read_lt 32 m
  have a : amount d dir e < modulus := by
    unfold amount
    split
    · exact Nat.lt_of_le_of_lt paid bound
    · exact EVM.read_lt 32 _
  let pair := reserves dir (d.balance-d.input.value) r
  have sides : pair.1 < modulus ∧ pair.2 < modulus := by
    unfold pair
    cases dir
    · exact ⟨eth,tokens⟩
    · exact ⟨tokens,eth⟩
  simp only [Exchange.Trade.same,←show pair = reserves dir (d.balance-d.input.value) r from rfl]
  exact execute (h.path width fits word bound paid free) h.kernel h.leave h.resume.2
    width sides.1 sides.2 a (.inl pos)

open Market
open World hiding Bytes

private theorem preservedSnapshot {p b : Process} {token : Address} {x : Nat} {a : Outcome}
    (h : Query.Preserved p b token x pc xs a r) : snapshot b = snapshot p := by
  unfold snapshot
  rw [h.ledger,h.frame]
  rfl

/-- Specialize the symbolic path at the actual continuation of a supported
    reserve call. Gas is charged from the post-call frame. The caller, ETH
    reserve and input used by the price formula are those at acquisition. -/
theorem Certificate.fromAnswer {queryAt locks sites}
    (h : Certificate code queryAt reject exit locks sites)
    (dir : Direction) (e : Exact) {p : Process} {token : Address} {x : Nat} {a : Outcome}
    (img : image p = code) (width : xs.length ≤ 1016)
    (bound : (snapshot p).balance < modulus)
    (paid : (snapshot p).input.value ≤ (snapshot p).balance)
    (free : dir = .tokenToEth → (snapshot p).input.value = 0)
    (pos : 0 < amount (snapshot p) dir e)
    (ran : run (Query.entry (ServiceReserve.atQuery p queryAt (locks dir e) x xs) token)
      (Query.child (ServiceReserve.atQuery p queryAt (locks dir e) x xs) token) = some a)
    (ok : PeerCall.result a.exit = some r) :
    let q := ServiceReserve.atQuery p queryAt (locks dir e) x xs
    let b := Query.back q token x (locks dir e).reserve xs a
    let d := snapshot p
    let pair := reserves dir (d.balance-d.input.value) r
    let result := ordered dir e (d.balance-d.input.value) r (amount d dir e)
    let gas := charge reject exit dir e result
    let cpu := landing reject (sites dir e).resume b.cpu.memory (x::xs)
      (Exchange.Price.evaluate e pair.1 pair.2 (amount d dir e)) result
    Gate.locked b.journal p.env.owner ∧ Gate.Linear b gas (next b gas cpu b.journal) := by
  let q := ServiceReserve.atQuery p queryAt (locks dir e) x xs
  let b := Query.back q token x (locks dir e).reserve xs a
  obtain ⟨back,size,locked⟩ := ServiceReserve.response ran ok
  have snap : snapshot b = snapshot p := preservedSnapshot (p := q) back
  have fits : 0+32 ≤ b.cpu.memory.length := by
    calc
      _ ≤ 64 := by decide
      _ = _ := size.symm
  have path := (h.site dir e).quoted (xs := x::xs) (m := b.cpu.memory) (by simp; omega)
    fits back.mload bound paid free pos
  exact ⟨locked,path b (back.image.trans img) snap rfl⟩

end FormalEVM.IR.Auto.ServicePriceInputs
