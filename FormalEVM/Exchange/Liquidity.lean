import FormalEVM.Exchange.Proportion
import FormalEVM.DSL.Exchange.Liquidity.Add
import FormalEVM.DSL.Exchange.Liquidity.Remove

/- At the point immediately following a successful balanceOf call the
   external reply has already fixed the reserve. These are local composition
   lemmas for the arithmetic subroutine, not whole-method bytecode proofs. -/
namespace FormalEVM.Exchange.Liquidity
open EVM DSL.Exchange.Full DSL.Exchange.Full.Liquidity Proportion

theorem same (x y n d bonus : Nat) : proportion x y n d bonus = spec x y n d bonus := rfl

def queried (a : DSL.Ambient) (s : DSL.State) (reserve : Nat) : Trace :=
  [.call (.abi (DSL.Exchange.token s) 0 balanceOf [a.self] .abi .closed)
    (.abi (.returned reserve))]

def issue (a : DSL.Ambient) (s : DSL.State) (caller minimum maximum reserve : Nat)
    (static : Bool) (rs : List DSL.Service.Answer) : Option (Nat × Nat) → Verdict
  | none => stop s rs (queried a s reserve)
  | some (tokens,minted) =>
      if tokens ≤ maximum ∧ minimum ≤ minted ∧ DSL.LP.supply s + minted < 2^256 then
        collect a s caller tokens minted static rs (queried a s reserve)
      else stop s rs (queried a s reserve)

def redeem (a : DSL.Ambient) (s : DSL.State) (caller amount minETH minTokens reserve : Nat)
    (static : Bool) (rs : List DSL.Service.Answer) : Option (Nat × Nat) → Verdict
  | none => stop s rs (queried a s reserve)
  | some (eth,tokens) =>
      if minETH ≤ eth ∧ minTokens ≤ tokens ∧ amount ≤ DSL.LP.balance s caller then
        refund s caller amount eth tokens static rs (queried a s reserve)
      else stop s rs (queried a s reserve)

variable {a : DSL.Ambient} {s t : DSL.State} {o : DSL.Service.Outcome}
  {caller minimum maximum amount minETH minTokens deadline reserve : Nat}
  {static : Bool} {rs : List DSL.Service.Answer}
  {c : Bytes} {pc reject ret : Nat}

theorem add (ok : a.Valid) (pre : DSL.Ambient.Clean s) (h : DSL.Exchange.Valid s)
    (sender : caller < 2^160) (lo : minimum < 2^256) (hi : maximum < 2^256)
    (time : deadline < 2^256) (timely : a.timestamp < deadline) (low : 0 < minimum)
    (high : 0 < maximum) (paid : 0 < a.value) (funded : 0 < DSL.LP.supply s)
    (received : reserve < 2^256)
    (checked : check c pc reject = true) (target : ret ∈ jumpdests c)
    (i : Input) (m : Bytes) (tail : List Nat) (room : tail.length + 11 ≤ 1024) :
    let shares := DSL.LP.supply s
    let eth := a.balance-a.value
    let q := addLiquidity reserve shares a.value eth
    Path c i ⟨pc,reserve::shares::a.value::eth::1::ret::tail,m⟩ (fee reject q)
      (landing reject ret m tail reserve shares a.value eth 1 q) ∧
    (program.admits (.named "addLiquidity") a
        {sender := caller,args := [minimum,maximum,deadline],read := s,static}
        (.abi (.returned reserve)::rs) o t ↔
      issue a s caller minimum maximum reserve static rs q = some (o,t)) := by
  dsimp only
  constructor
  · exact Proportion.run checked target i m tail room _ _ _ _ _ received h.lp.fits
      (Nat.lt_of_le_of_lt ok.payment ok.balance)
      (Nat.lt_of_le_of_lt (Nat.sub_le ..) ok.balance) (by decide)
  · rw [add_iff ok pre h sender lo hi time]
    have word : balanceOf.output.fits reserve = true := decide_eq_true received
    simp only [DSL.Exchange.Full.Liquidity.add,timely,high,paid,funded,low,and_self,ite_true,
      ask,word,same]
    unfold addLiquidity
    cases spec reserve (DSL.LP.supply s) a.value (a.balance-a.value) 1 <;> rfl

theorem remove (ok : a.Valid) (pre : DSL.Ambient.Clean s) (h : DSL.Exchange.Valid s)
    (sender : caller < 2^160) (fit : amount < 2^256) (eth : minETH < 2^256)
    (tokens : minTokens < 2^256) (time : deadline < 2^256) (timely : a.timestamp < deadline)
    (nonpayable : a.value = 0) (pos : 0 < amount) (low : 0 < minETH) (high : 0 < minTokens)
    (funded : 0 < DSL.LP.supply s) (received : reserve < 2^256)
    (checked : check c pc reject = true) (target : ret ∈ jumpdests c)
    (i : Input) (m : Bytes) (tail : List Nat) (room : tail.length + 11 ≤ 1024) :
    let shares := DSL.LP.supply s
    let q := removeLiquidity a.balance reserve amount shares
    Path c i ⟨pc,a.balance::reserve::amount::shares::0::ret::tail,m⟩ (fee reject q)
      (landing reject ret m tail a.balance reserve amount shares 0 q) ∧
    (program.admits (.named "removeLiquidity") a
        {sender := caller,args := [amount,minETH,minTokens,deadline],read := s,static}
        (.abi (.returned reserve)::rs) o t ↔
      redeem a s caller amount minETH minTokens reserve static rs q = some (o,t)) := by
  dsimp only
  constructor
  · exact Proportion.run checked target i m tail room _ _ _ _ _ ok.balance received fit
      h.lp.fits (by decide)
  · rw [remove_iff ok pre h sender fit eth tokens time]
    have word : balanceOf.output.fits reserve = true := decide_eq_true received
    simp only [DSL.Exchange.Full.Liquidity.remove,nonpayable,pos,timely,low,high,funded,
      and_self,ite_true,ask,word,same]
    unfold removeLiquidity
    cases spec a.balance reserve amount (DSL.LP.supply s) 0 <;> rfl

end FormalEVM.Exchange.Liquidity
