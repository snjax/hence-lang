import FormalEVM.Market.QuoteStart
import FormalEVM.Market.Price
import FormalEVM.Market.Reply
import FormalEVM.Exchange.Answer

namespace FormalEVM.Market.Quote
open World World.Execution
open DSL.Exchange (Direction Exact price ordered)
open Exchange.Answer (discharge)
set_option maxRecDepth 48000
set_option maxHeartbeats 1000000

variable {p : Process} {x y n k g h : Nat} {b c : EVM.Frame} {m : Bytes}

private def after (p : Process) (g : Nat) (b : EVM.Frame) := next p g b p.journal

private def Leg (p : Process) (g : Nat) (b : EVM.Frame) := Gate.Linear p g (after p g b)

private theorem Leg.more (fst : Leg p g b) (snd : Leg (after p g b) h c) :
    Leg p (g+h) c := by
  have joined := Gate.Linear.trans fst snd
  change Gate.Linear p (g+h) (after (after p g b) h c) at joined
  simpa only [Leg,after,next,Nat.sub_sub] using joined

private theorem plain (img : image p = code) (frame : p.cpu = b)
    (path : EVM.Path code (Pure.input p.env) b g c) : Leg p g c := by
  rw [←img,←frame] at path
  exact Gate.Linear.pure path

private theorem jump {i : EVM.Input} {pc dest : Nat} {stk : List Nat}
    (op : (code[pc]?.getD 0).toNat = 0x56) (dst : dest ∈ EVM.jumpdests code) :
    EVM.step code i ⟨pc,dest::stk,m⟩ = .next 8 ⟨dest,stk,m⟩ := by
  simp only [EVM.step,op,ite_eq_left dst]

private def pair : Direction → Nat → Nat → Nat → List Nat
  | .ethToToken,eth,r,n => [eth,r,n,Layout.reply]
  | .tokenToEth,eth,r,n => [r,eth,n,Layout.reply]

private theorem priceJump (e : Exact) (i : EVM.Input) (pc : Nat) (stk : List Nat)
    (push : (code[pc]?.getD 0).toNat = 0x61)
    (lit : EVM.read 2 (code.drop (pc+1)) = Price.entry e)
    (op : (code[pc+3]?.getD 0).toNat = 0x56) (m : Bytes) (width : stk.length ≤ 4) :
    EVM.Path code i ⟨pc,stk,m⟩ 11 ⟨Price.entry e,stk,m⟩ := by
  refine EVM.Path.first (IR.Region.push2 push lit) (by simp; omega) ?_
  exact EVM.Path.first (jump op (by rw [destinations]; cases e <;> decide))
    (by simp; omega) (.refl _)

private theorem inputETH (e : Exact) (i : EVM.Input) (fits : 0+32 ≤ m.length)
    (r n : Nat) (read : EVM.read 32 m = r) :
    EVM.Path code i ⟨landing .ethToToken e,[n,Layout.reply],m⟩ 6
      ⟨landing .ethToToken e+3,[r,n,Layout.reply],m⟩ := by
  let pc := landing .ethToToken e
  refine EVM.Path.first (g:=1) (b:=⟨pc+1,[n,Layout.reply],m⟩) (by cases e <;> rfl) (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨pc+2,[0,n,Layout.reply],m⟩) (by cases e <;> rfl) (by simp) ?_
  exact EVM.Path.first (EVM.loadPaid (by cases e <;> rfl) fits read) (by simp) (.refl _)

private theorem outputETH (e : Exact) (i : EVM.Input) (fits : 0+32 ≤ m.length)
    (r eth n : Nat) (read : EVM.read 32 m = r) :
    EVM.Path code i ⟨landing .tokenToEth e+2,[eth,n,Layout.reply],m⟩ 16
      ⟨Price.entry e,[r,eth,n,Layout.reply],m⟩ := by
  let pc := landing .tokenToEth e
  refine EVM.Path.first (g:=2) (b:=⟨pc+3,[0,eth,n,Layout.reply],m⟩) (by cases e <;> rfl) (by simp) ?_
  refine EVM.Path.first (EVM.loadPaid (by cases e <;> rfl) fits read) (by simp) ?_
  exact priceJump e i (pc+4) _ (by cases e <;> rfl) (by cases e <;> rfl)
    (by cases e <;> rfl) _ (by simp)

private theorem self (img : image p = code) {xs : List Nat}
    (cpu : p.cpu = ⟨k,xs,m⟩) (op : (code[k]?.getD 0).toNat = 0x47) (width : xs.length ≤ 3) :
    Leg p 5 ⟨k+1,p.journal.ledger.balance p.env.owner::xs,m⟩ := by
  have h := step_selfbalance (p:=p) (by rw [opcode,img,cpu]; exact op)
  rw [cpu] at h
  exact Gate.Linear.step h (by decide) (by simp; omega)

private theorem prepare (d : Direction) (e : Exact) (img : image p = code)
    (cpu : p.cpu = ⟨landing d e,[n,Layout.reply],m⟩)
    (fits : 0+32 ≤ m.length) (r : Nat) (read : EVM.read 32 m = r) :
    Leg p 22 ⟨Price.entry e,pair d (p.journal.ledger.balance p.env.owner) r n,m⟩ := by
  cases d with
  | ethToToken =>
    have a := plain img cpu (inputETH e _ fits r n read)
    have b := a.more (self (by exact img) rfl (by cases e <;> rfl) (by simp))
    exact b.more (plain (by exact img) rfl (priceJump e _ (landing .ethToToken e+4) _
      (by cases e <;> rfl) (by cases e <;> rfl) (by cases e <;> rfl) _ (by simp)))
  | tokenToEth =>
    have dest : EVM.Path code (Pure.input p.env) ⟨landing .tokenToEth e,[n,Layout.reply],m⟩ 1
        ⟨landing .tokenToEth e+1,[n,Layout.reply],m⟩ := by
      exact EVM.Path.first (g:=1) (by cases e <;> rfl) (by simp) (.refl _)
    have a := plain img cpu dest
    have b := a.more (self (by exact img) rfl (by cases e <;> rfl) (by simp))
    exact b.more (plain (by exact img) rfl (outputETH e _ fits r _ n read))


def endFee : DSL.Result → Nat
  | .success _ => 11
  | .failure _ => 5

private theorem finalPrice (img : image p = code) (fits : 0+32 ≤ m.length)
    (q : Exchange.Price.Operands) (r : DSL.Result) (cpu : p.cpu = Price.landingAt m Layout.reply [] q r)
    (j : State) :
    eval j p = Gate.finalResult j p (endFee r) p.journal (discharge (some r)) := by
  cases r with
  | success v => exact reply (v:=v) (xs:=[]) img cpu fits (by decide) j
  | failure _ =>
    have deny : Gate.Deny (image p) Layout.reject := by rw [img]; exact Guards.deny
    exact deny.linear (p:=p) (q:=p) (cost:=0) (s:=[q.a,q.b,Layout.reply]) (m:=m)
      ⟨fun _ _ => rfl,fun lo => (Nat.not_lt_zero _ lo).elim,rfl,rfl⟩ cpu (by simp) j

private theorem priced (e : Exact) (img : image p = code) (fits : 0+32 ≤ m.length)
    (cpu : p.cpu = ⟨Price.entry e,[x,y,n,Layout.reply],m⟩) (wx : x < EVM.modulus) (wy : y < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n) (j : State) :
    eval j p = Gate.finalResult j p (Price.cost e (price e x y n) + endFee (price e x y n))
      p.journal (discharge (some (price e x y n))) := by
  have path := plain img cpu (Price.run e _ m x y n Layout.reply [] wx wy word (.inl pos)
    replyValid (by decide))
  exact Gate.Linear.finish path
    (finalPrice (by exact img) fits (Exchange.Price.evaluate e x y n) _ rfl j)

def priceFee (e : Exact) (r : DSL.Result) := 22 + (Price.cost e r + endFee r)

theorem priceBound (e : Exact) (r : DSL.Result) : priceFee e r ≤ 168 := by
  cases e <;> cases r <;> simp only [priceFee,Price.cost,Exchange.Price.fee,Exchange.Price.pushFee,Exchange.Price.divideFee,endFee] <;> decide

theorem priceReturn (d : Direction) (e : Exact) (img : image p = code)
    (cpu : p.cpu = ⟨landing d e,[n,Layout.reply],m⟩) (fits : 0+32 ≤ m.length)
    (r : Nat) (read : EVM.read 32 m = r) (eth : p.journal.ledger.balance p.env.owner < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n) (j : State) :
    let out := ordered d e (p.journal.ledger.balance p.env.owner) r n
    eval j p = Gate.finalResult j p (priceFee e out) p.journal (discharge (some out)) := by
  have rw : r < EVM.modulus := read ▸ EVM.read_lt 32 m
  have route := prepare d e img cpu fits r read
  cases d with
  | ethToToken => exact Gate.Linear.finish route (priced e (by exact img) fits rfl eth rw word pos j)
  | tokenToEth => exact Gate.Linear.finish route (priced e (by exact img) fits rfl rw eth word pos j)

end FormalEVM.Market.Quote
