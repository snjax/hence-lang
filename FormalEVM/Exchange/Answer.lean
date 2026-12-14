import FormalEVM.Exchange.Prices
import FormalEVM.Exchange.Query
import FormalEVM.DSL.Exchange.Quote
import FormalEVM.World.Balance
import FormalEVM.World.Boundary
import FormalEVM.World.Straight
import FormalEVM.Proof.MemOps

/-! A quote after the balanceOf STATICCALL. The child can be arbitrary.
    The remaining gas is measured from the first instruction after the call.
    A failed call, an empty return and a short return all bypass arithmetic. -/
namespace FormalEVM.Exchange.Answer
open World World.Execution World.Calls
open DSL.Exchange (Direction Exact price ordered)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000

def answer (d : Direction) (e : Exact) (eth n : Nat) (ex : Exit) : Option DSL.Result :=
  match (Wire.decode .uint ex).reply with
  | .returned r => some (ordered d e eth r n)
  | _ => none

def result (r : Option DSL.Result) := r.getD (.failure .empty)

def fee (e : Exact) : Option DSL.Result → Nat
  | none => 32
  | some (.failure _) => 166
  | some (.success _) => match e with | .input => 188 | .output => 194

def discharge : Option DSL.Result → Exit
  | some (.success v) => .returned (EVM.write 32 v)
  | _ => .reverted []

def settle (j : State) (p : Process) (e : Exact) (r : Option DSL.Result) : Outcome :=
  if p.env.gas < fee e r then ⟨j,.exception,0,p.observations⟩
  else close j p (discharge r) (p.env.gas - fee e r)

theorem fee_bound (e : Exact) (r : Option DSL.Result) : fee e r ≤ 194 := by
  rcases r with _ | (_|_) <;> cases e <;> simp [fee]

theorem paid {j : State} {p : Process} {e : Exact} {r : Option DSL.Result}
    (enough : fee e r ≤ p.env.gas) :
    settle j p e r =
    match result r with
    | .success n => ⟨p.journal,.returned (EVM.write 32 n),p.env.gas - fee e r,p.observations⟩
    | .failure _ => ⟨j,.reverted [],p.env.gas - fee e r,p.observations⟩ := by
  rw [settle,ite_eq_right (Nat.not_lt_of_ge enough)]
  rcases r with _ | (_|_) <;> rfl

theorem response (s : DSL.State) (d : Direction) (e : Exact) (n : Nat) (ex : Exit) :
    DSL.Exchange.response s d e n (Wire.decode .uint ex).reply =
    result (answer d e (s (.scalar "$balance")) n ex) := by
  unfold answer
  cases h : (Wire.decode .uint ex).reply with
  | returned r =>
    have word : r < 2^256 := of_decide_eq_true (Wire.reply_fits h)
    simp [DSL.Exchange.response,word,result]
  | _ => rfl

/-- One replay witness for every type of child exit and every return size.
    This is the protocol result before settling any parent gas shortage. -/
theorem admits {s : DSL.State} {caller n : Nat} (pre : DSL.Exchange.Valid s)
    (sender : caller < 2^160) (word : n < EVM.modulus) (pos : 0 < n)
    (d : Direction) (e : Exact) (static : Bool) (ex : Exit) :
    let r := (Wire.decode .uint ex).reply
    DSL.Exchange.contract.admits (DSL.Exchange.quoteName d e)
      {sender := caller,args := [n],read := s,static} [r]
      ⟨result (answer d e (s (.scalar "$balance")) n ex),[DSL.Exchange.effect s r]⟩ s := by
  apply (DSL.Exchange.quote_iff pre sender word d e _).mpr
  simp [DSL.Exchange.quoteResult,Nat.ne_of_gt pos,response]

/-- A full return supplies a word even when the view appends extra bytes. -/
theorem answer_eq (d : Direction) (e : Exact) (eth n : Nat) (ex : Exit) :
    answer d e eth n ex =
    if ex.success = true ∧ 32 ≤ (data ex).length then
      some (ordered d e eth (EVM.read 32 (data ex)) n)
    else none := by
  cases ex with
  | returned bs =>
    by_cases full : 32 ≤ bs.length
    · simp [answer,Balance.decode full,Wire.Decoded.reply,Exit.success,data,full]
    · have short : bs.length < 32 := Nat.lt_of_not_le full
      simp [answer,Wire.decode,Exit.success,data,full,short]
      by_cases z : bs = [] <;> simp [z,Wire.Decoded.reply]
  | _ => rfl

variable {p : Process} {x y n k g h : Nat} {b c : EVM.Frame} {m : Bytes}

private def after (p : Process) (g : Nat) (b : EVM.Frame) := next p g b p.journal

private def Leg (p : Process) (g : Nat) (b : EVM.Frame) := Straight p g (after p g b)

private theorem Leg.more (fst : Leg p g b) (snd : Leg (after p g b) h c) :
    Leg p (g+h) c := by
  have joined := Straight.trans fst snd
  change Straight p (g+h) (after (after p g b) h c) at joined
  simpa only [Leg,after,next,Nat.sub_sub] using joined

private theorem plain (img : image p = code) (frame : p.cpu = b)
    (path : EVM.Path code (Pure.input p.env) b g c) : Leg p g c := by
  rw [←img,←frame] at path
  exact Straight.plain path

private theorem jump {i : EVM.Input} {pc dest : Nat} {stk : List Nat}
    (op : (code[pc]?.getD 0).toNat = 0x56) (dst : dest ∈ EVM.jumpdests code) :
    EVM.step code i ⟨pc,dest::stk,m⟩ = .next 8 ⟨dest,stk,m⟩ := by
  simp only [EVM.step,op,ite_eq_left dst]

private theorem gatePath (i : EVM.Input) (ok : Bool) (len n ret : Nat) (m : Bytes) :
    EVM.Path code i ⟨945,[len,32,EVM.flag ((if ok then 1 else 0) = 0),n,ret],m⟩ 19
      ⟨if ok = true ∧ 32 ≤ len then 950 else 48,[n,ret],m⟩ := by
  let f := EVM.flag ((if ok then 1 else 0) = 0)
  let bad := EVM.flag (len < 32) ||| f
  have eq : (if bad = 0 then 950 else 48) = (if ok = true ∧ 32 ≤ len then 950 else 48) := by
    simp only [bad,f,Nat.or_eq_zero_iff,Proof.flag_zero]
    cases ok <;> simp
  rw [←eq]
  refine EVM.Path.first (g:=3) (b:=⟨946,[EVM.flag (len < 32),f,n,ret],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g:=3) (b:=⟨947,[bad,n,ret],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g:=3) (b:=⟨949,[48,bad,n,ret],m⟩) rfl (by simp) ?_
  exact EVM.Path.first (Proof.Steps.conditional rfl (by rw [destinations]; decide)) (by simp) (.refl _)

private theorem gate (img : image p = code) (ok : Bool) (len : p.returnData.length = k)
    (cpu : p.cpu = ⟨941,[if ok then 1 else 0,n,h],m⟩) :
    Leg p 27 ⟨if ok = true ∧ 32 ≤ k then 950 else 48,[n,h],m⟩ := by
  let f := EVM.flag ((if ok then 1 else 0) = 0)
  let b : EVM.Frame := ⟨944,[32,f,n,h],m⟩
  have first : Leg p 6 b := by
    apply plain img cpu
    refine EVM.Path.first (g:=3) (b:=⟨942,[f,n,h],m⟩) rfl (by simp) ?_
    exact EVM.Path.first (g:=3) rfl (by simp) (.refl _)
  let q := after p 6 b
  have nextOp : opcode q = 0x3d := by rw [opcode,show image q = code from img]; rfl
  have readSize : Leg q 2 ⟨945,[k,32,f,n,h],m⟩ := by
    have act := step_returndatasize nextOp
    rw [show q.returnData.length = k from len] at act
    exact Straight.single act (by decide) (by exact (show 5 ≤ 1024 by decide))
  exact first.more (readSize.more (plain (by exact img) rfl (gatePath _ ok k n h m)))

private def pricePC : Exact → Nat | .input => 952 | .output => 994

private def pair : Direction → Nat → Nat → Nat → List Nat
  | .ethToToken,eth,r,n => [eth,r,n]
  | .tokenToEth,eth,r,n => [r,eth,n]

private theorem toLanding (d : Direction) (e : Exact) (i : EVM.Input) (m : Bytes) (n : Nat) :
    EVM.Path code i ⟨950,[n,landing d e],m⟩ 11 ⟨landing d e,[n],m⟩ := by
  refine EVM.Path.first (g:=3) (b:=⟨951,[landing d e,n],m⟩) rfl (by simp) ?_
  exact EVM.Path.first (jump rfl (by rw [destinations]; cases d <;> cases e <;> decide))
    (by simp) (.refl _)

private theorem priceJump (e : Exact) (i : EVM.Input) (pc : Nat) (stk : List Nat)
    (push : (code[pc]?.getD 0).toNat = 0x61)
    (lit : EVM.read 2 (code.drop (pc+1)) = pricePC e)
    (op : (code[pc+3]?.getD 0).toNat = 0x56) (m : Bytes) (width : stk.length ≤ 3) :
    EVM.Path code i ⟨pc,stk,m⟩ 11 ⟨pricePC e,stk,m⟩ := by
  refine EVM.Path.first (IR.Region.push2 push lit) (by simp; omega) ?_
  exact EVM.Path.first (jump op (by rw [destinations]; cases e <;> decide))
    (by simp; omega) (.refl _)

private theorem inputETH (e : Exact) (i : EVM.Input) (fits : 0+32 ≤ m.length)
    (r n : Nat) (read : EVM.read 32 m = r) :
    EVM.Path code i ⟨landing .ethToToken e,[n],m⟩ 6
      ⟨landing .ethToToken e+3,[r,n],m⟩ := by
  let pc := landing .ethToToken e
  refine EVM.Path.first (g:=1) (b:=⟨pc+1,[n],m⟩) (by cases e <;> rfl) (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨pc+2,[0,n],m⟩) (by cases e <;> rfl) (by simp) ?_
  exact EVM.Path.first (EVM.loadPaid (by cases e <;> rfl) fits read) (by simp) (.refl _)

private theorem outputETH (e : Exact) (i : EVM.Input) (fits : 0+32 ≤ m.length)
    (r eth n : Nat) (read : EVM.read 32 m = r) :
    EVM.Path code i ⟨landing .tokenToEth e+2,[eth,n],m⟩ 16
      ⟨pricePC e,[r,eth,n],m⟩ := by
  let pc := landing .tokenToEth e
  refine EVM.Path.first (g:=2) (b:=⟨pc+3,[0,eth,n],m⟩) (by cases e <;> rfl) (by simp) ?_
  refine EVM.Path.first (EVM.loadPaid (by cases e <;> rfl) fits read) (by simp) ?_
  exact priceJump e i (pc+4) _ (by cases e <;> rfl) (by cases e <;> rfl)
    (by cases e <;> rfl) _ (by simp)

private theorem self (img : image p = code) {xs : List Nat}
    (cpu : p.cpu = ⟨k,xs,m⟩) (op : (code[k]?.getD 0).toNat = 0x47) (width : xs.length ≤ 2) :
    Leg p 5 ⟨k+1,p.journal.ledger.balance p.env.owner::xs,m⟩ := by
  have h := step_selfbalance (p:=p) (by rw [opcode,img,cpu]; exact op)
  rw [cpu] at h
  exact Straight.single h (by decide) (by simp; omega)

private theorem prepare (d : Direction) (e : Exact) (img : image p = code)
    (cpu : p.cpu = ⟨950,[n,landing d e],m⟩)
    (fits : 0+32 ≤ m.length) (r : Nat) (read : EVM.read 32 m = r) :
    Leg p 33 ⟨pricePC e,pair d (p.journal.ledger.balance p.env.owner) r n,m⟩ := by
  have go := plain img cpu (toLanding d e _ _ _)
  cases d with
  | ethToToken =>
    have a := go.more (plain (by exact img) rfl (inputETH e _ fits r n read))
    have b := a.more (self (by exact img) rfl (by cases e <;> rfl) (by simp))
    exact b.more (plain (by exact img) rfl (priceJump e _ (landing .ethToToken e+4) _
      (by cases e <;> rfl) (by cases e <;> rfl) (by cases e <;> rfl) _ (by simp)))
  | tokenToEth =>
    have dest : EVM.Path code (Pure.input p.env) ⟨landing .tokenToEth e,[n],m⟩ 1
        ⟨landing .tokenToEth e+1,[n],m⟩ := by
      exact EVM.Path.first (g:=1) (by cases e <;> rfl) (by simp) (.refl _)
    have a := go.more (plain (by exact img) rfl dest)
    have b := a.more (self (by exact img) rfl (by cases e <;> rfl) (by simp))
    exact b.more (plain (by exact img) rfl (outputETH e _ fits r _ n read))

private def Ends (p : Process) (g : Nat) (ex : Exit) : Prop :=
  ∃ b rev raw, Leg p g b ∧ (∀ i, EVM.step code i b = .halt 0 rev raw) ∧
    ex = if rev then .reverted raw else .returned raw

private theorem Leg.done {ex : Exit} (fst : Leg p g b) (snd : Ends (after p g b) h ex) :
    Ends p (g+h) ex := by
  obtain ⟨cpu,rev,raw,path,r⟩ := snd
  exact ⟨cpu,rev,raw,fst.more path,r⟩

private theorem Ends.close {e : Exact} {ans : Option DSL.Result} (j : State)
    (img : image p = code) (ran : Ends p (fee e ans) (discharge ans)) :
    eval j p = some (settle j p e ans) := by
  obtain ⟨cpu,rev,raw,path,last,out⟩ := ran
  unfold Leg at path
  unfold settle
  split
  next low => exact path.low low j
  next enough =>
    let q := after p (fee e ans) cpu
    have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 rev raw := by
      rw [show image q = code from img]
      exact last _
    rw [out]
    exact path.path (Nat.le_of_not_lt enough) j _ (Execution.halt (halt_pure stop (Nat.zero_le _)) j)

private theorem refusal (img : image p = code) (cpu : p.cpu = ⟨48,[x,y],m⟩) :
    Ends p 5 (.reverted []) := by
  refine ⟨⟨51,[0,0,x,y],m⟩,true,[],plain img cpu ?_,fun _ => rfl,rfl⟩
  refine EVM.Path.first (g:=1) (b:=⟨49,[x,y],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨50,[0,x,y],m⟩) rfl (by simp) ?_
  exact EVM.Path.first (g:=2) rfl (by simp) (.refl _)

private theorem reply (img : image p = code) (cpu : p.cpu = ⟨299,[x],m⟩)
    (fits : 0+32 ≤ m.length) : Ends p 11 (.returned (EVM.write 32 x)) := by
  let buf := EVM.put m 0 (EVM.write 32 x)
  refine ⟨⟨305,[0,32],buf⟩,false,EVM.write 32 x,plain img cpu ?_,?_,rfl⟩
  · refine EVM.Path.first (g:=1) (b:=⟨300,[x],m⟩) rfl (by simp) ?_
    refine EVM.Path.first (g:=2) (b:=⟨301,[0,x],m⟩) rfl (by simp) ?_
    refine EVM.Path.first (b:=⟨302,[],buf⟩) (EVM.storePaid rfl fits rfl) (by simp) ?_
    refine EVM.Path.first (g:=3) (b:=⟨304,[32],buf⟩) rfl (by simp) ?_
    exact EVM.Path.first (g:=2) rfl (by simp) (.refl _)
  · intro i
    change EVM.Action.halt (EVM.expand buf 0 32) false (EVM.slice buf 0 32) = _
    have shape : buf = EVM.write 32 x ++ m.drop 32 := by
      have ne : EVM.write 32 x ≠ [] := by
        intro h
        have len := EVM.write_length 32 x
        rw [h] at len
        contradiction
      simp [buf,EVM.put,EVM.slice,ne]
    have len : 0+32 ≤ buf.length := by simp [shape]
    rw [EVM.paidMemory len,EVM.sliceTaken len,List.drop_zero,shape]
    have take := List.take_left (l₁ := EVM.write 32 x) (l₂ := m.drop 32)
    rw [EVM.write_length] at take
    rw [take]

private def tailFee : DSL.Result → Nat
  | .success _ => 11
  | .failure _ => 5

private theorem finalPrice (img : image p = code) (fits : 0+32 ≤ m.length)
    (q : Price.Operands) (r : DSL.Result) (cpu : p.cpu = Price.landing 48 299 m q r) :
    Ends p (tailFee r) (discharge (some r)) := by
  cases r with
  | success v => exact reply (x:=v) img cpu fits
  | failure _ => exact refusal (x:=q.a) (y:=q.b) (m:=m) img cpu

private theorem priced (e : Exact) (img : image p = code) (fits : 0+32 ≤ m.length)
    (cpu : p.cpu = ⟨pricePC e,[x,y,n],m⟩) (wx : x < EVM.modulus) (wy : y < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n) :
    Ends p (Price.fee 48 299 e (price e x y n) + tailFee (price e x y n))
      (discharge (some (price e x y n))) := by
  have checked : Price.check code (pricePC e) 48 299 e = true := by
    cases e
    · exact priceInputChecked
    · exact priceOutputChecked
  have path := plain img cpu (Price.run checked _ m x y n wx wy word pos)
  exact path.done (finalPrice (by exact img) fits (Price.evaluate e x y n) _ rfl)

private theorem cost (e : Exact) (r : DSL.Result) :
    fee e (some r) = 27 + (33 + (Price.fee 48 299 e r + tailFee r)) := by
  cases e <;> cases r <;> rfl

private theorem replyEnd (d : Direction) (e : Exact) (img : image p = code)
    (cpu : p.cpu = ⟨950,[n,landing d e],m⟩) (fits : 0+32 ≤ m.length)
    (r : Nat) (read : EVM.read 32 m = r) (eth : p.journal.ledger.balance p.env.owner < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n) :
    let out := ordered d e (p.journal.ledger.balance p.env.owner) r n
    Ends p (33 + (Price.fee 48 299 e out + tailFee out)) (discharge (some out)) := by
  have rw : r < EVM.modulus := read ▸ EVM.read_lt 32 m
  have route := prepare d e img cpu fits r read
  cases d with
  | ethToToken => exact route.done (priced e (by exact img) fits rfl eth rw word pos)
  | tokenToEth => exact route.done (priced e (by exact img) fits rfl rw eth word pos)

/-- First instruction after STATICCALL. The memory and return-data premises
    express exactly the bytes copied at the call boundary. -/
theorem run (j : State) (d : Direction) (e : Exact) (n : Nat) (ex : Exit)
    (img : image p = code) (m : Bytes)
    (cpu : p.cpu = ⟨941,[if ex.success then 1 else 0,n,landing d e],m⟩)
    (buf : p.returnData = data ex)
    (ok : ex.success = true → 32 ≤ (data ex).length →
      0+32 ≤ m.length ∧ EVM.read 32 m = EVM.read 32 (data ex) ∧
      p.journal.ledger.balance p.env.owner < EVM.modulus ∧ n < EVM.modulus ∧ 0 < n) :
    eval j p = some (settle j p e (answer d e (p.journal.ledger.balance p.env.owner) n ex)) := by
  have start := gate img ex.success (congrArg List.length buf) cpu
  rw [answer_eq]
  apply Ends.close j img
  split
  next full =>
    rw [ite_eq_left full] at start
    obtain ⟨fits,read,eth,word,pos⟩ := ok full.1 full.2
    rw [cost]
    exact start.done (replyEnd d e (by exact img) rfl fits _ read eth word pos)
  next fail =>
    rw [ite_eq_right fail] at start
    exact start.done (refusal (by exact img) rfl)

/-- Any supported child, including one with nested observations. The read-only
    call theorem preserves the code and ETH balance used by the quote. -/
theorem finish {token : Address} {a : Outcome} (j : State) (d : Direction) (e : Exact) (n : Nat)
    (img : image p = code) (pc : p.cpu.pc = 939)
    (eth : p.journal.ledger.balance p.env.owner < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n)
    (ran : Execution.run (Balance.entry p token) (Balance.child p token) = some a) :
    eval j (Balance.finish p token [n,landing d e] a) =
      some (settle j (Balance.finish p token [n,landing d e] a) e
        (answer d e (p.journal.ledger.balance p.env.owner) n a.exit)) := by
  rw [←Balance.selfbalance ran [n,landing d e]]
  refine run j d e n a.exit ((Balance.image_eq ran _).trans img) (Balance.memory p a.exit)
    (by rw [Balance.shape,pc]) rfl ?_
  intro _ full
  rw [Balance.selfbalance ran]
  exact ⟨by rw [Balance.memory_length]; decide,Balance.copied p a.exit full,eth,word,pos⟩

/-- Depth refusal creates no new observation and must always take the reject path. -/
theorem declined {token : Address} (j : State) (d : Direction) (e : Exact) (n : Nat)
    (img : image p = code) (pc : p.cpu.pc = 939) :
    eval j (Balance.declined p token [n,landing d e]) =
      some (settle j (Balance.declined p token [n,landing d e]) e none) := by
  let q := Balance.declined p token [n,landing d e]
  have same : image q = code := by
    unfold q image
    rw [Balance.declined_journal]
    exact img
  refine run (p:=q) j d e n .refused same (Balance.buffer p.env.owner) ?_ rfl ?_
  · unfold q
    rw [Balance.declined_cpu,pc]
    rfl
  · intro bad
    contradiction

end FormalEVM.Exchange.Answer
