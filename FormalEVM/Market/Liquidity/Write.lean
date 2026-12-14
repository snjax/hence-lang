import FormalEVM.Market.Liquidity.Layout
import FormalEVM.Market.Liquidity.Price

/-! LP writes. Use separate gas charged and required so the 2300-gas
    SSTORE rule is valid even for no-op and warm dirty writes. -/
namespace FormalEVM.Market.Liquidity
open EVM Storage IR.Region
open DSL.LP (supply balance)
open LP (units)
open FormalEVM.Token (arg)
set_option maxHeartbeats 450000
set_option maxRecDepth 32000

structure Bill where
  used : Nat
  required : Nat

def simple (g : Nat) : Bill := ⟨g,g⟩
def writing (g : Nat) : Bill := ⟨g,max 2301 g⟩
def seq (a b : Bill) : Bill := ⟨a.used+b.used,max a.required (a.used+b.required)⟩

def priced (before first between second after : Nat) :=
  seq (seq (seq (seq (simple before) (writing first)) (simple between))
    (writing second)) (simple after)

def Writes (i : Input) (e : Env) (a : Frame) (s : State) (b : Frame) (t : State) (bill : Bill) :=
  Storage.Path code i e a s bill.used bill.required b t

variable {i : Input} {e : Env} {a b c d f g : Frame} {s t u v w z : State}
  {before first between second after : Nat}
  {m : Bytes} {eth tokens minted shares k : Nat} {live : LP.Scope} {state : DSL.State}

private theorem two
    (p : Plain code i e a s before b t)
    (q : Storage.Path code i e b t first (max 2301 first) c u)
    (r : Plain code i e c u between d v)
    (x : Storage.Path code i e d v second (max 2301 second) f w)
    (y : Plain code i e f w after g z) :
    Writes i e a s g z (priced before first between second after) :=
  (((p.trans q).trans r).trans x).trans y

def firstBill (s : State) (e : Env) (eth : Nat) : Bill :=
  priced 6 (price s e 1 eth) 11 (price (issued s e eth) e (units e.caller) eth) (17+18)

theorem initial (i : Input) (s : State) (m : Bytes) (eth : Nat)
    (rw : e.static = false) (addr : e.caller < 2^160) :
    Writes i e ⟨1575,[eth],m⟩ s
      ⟨1395,[arg i 36,1689,arg i 36,eth],m⟩ (fresh s e eth) (firstBill s e eth) := by
  have mid := Paths.firstOwner i e (issued s e eth) eth m
  rw [LP.unitKey addr] at mid
  let t := fresh s e eth
  have post := join (Paths.joinFirst i e t eth m) (Paths.collectFirst i e t (arg i 36) eth m)
  exact two (Paths.mintFirst i e s eth m) (store (pc:=1578) rfl rw (by simp))
    mid (store (pc:=1584) rfl rw (by simp)) post

def moreBill (s : State) (e : Env) (total funds : Nat) : Bill :=
  let key := units e.caller
  let t := issued s e total
  priced 3 (price s e 1 total) (11 + loaded t key + 9)
    (price (t.touch key) e key funds) 18

theorem additional (i : Input) (m : Bytes) (tokens minted : Nat)
    (rw : e.static = false) (addr : e.caller < 2^160) (rep : Exchange.Represents live s state)
    (valid : DSL.Exchange.Valid state) (fits : supply state + minted < modulus) :
    let shares := supply state
    let total := shares + minted
    let funds := balance state e.caller + minted
    Writes i e ⟨1667,[total,tokens,minted,shares],m⟩ s
      ⟨1395,[tokens,1689,tokens,minted,shares],m⟩ (credit s e total funds)
      (moreBill s e total funds) := by
  let total := supply state + minted
  let key := units e.caller
  let t := issued s e total
  have read : t.current key = balance state e.caller :=
    (State.store_other s e (v:=total) (show key ≠ 1 by unfold key units;omega)).trans
      (rep.lp.funds e.caller addr)
  have bound : balance state e.caller ≤ supply state := valid.lp.issued.bound e.caller
  have start := Paths.addOwner i e t tokens minted (supply state) m
  rw [LP.unitKey addr] at start
  have get := join start (load (pc:=1675) rfl (by simp))
  have put := Paths.addCredit i e (t.touch key) (t.current key)
    key tokens minted (supply state) m
  have mid := join get put
  rw [read,Nat.add_comm minted,Nat.mod_eq_of_lt (by omega)] at mid
  let u := credit s e total (balance state e.caller + minted)
  exact two (Paths.addSupply i e s total tokens minted (supply state) m)
    (store (pc:=1669) rfl rw (by simp)) mid (store (pc:=1679) rfl rw (by simp))
    (Paths.collect i e u tokens minted (supply state) m)

def burnBill (s : State) (e : Env) (total funds : Nat) : Bill :=
  let key := units e.caller
  priced 15 (price s e key funds) 15 (price (s.store e key funds) e 1 total) 15

theorem redemption (i : Input) (m : Bytes) (eth tokens : Nat)
    (rw : e.static = false) (valid : DSL.Exchange.Valid state)
    (paid : arg i 4 ≤ balance state e.caller) (s : State) :
    let shares := supply state
    let funds := balance state e.caller
    let amount := arg i 4
    Writes i e ⟨1874,[funds,units e.caller,eth,tokens,shares],m⟩ s
      ⟨1896,[0,e.caller,eth,0,0,0,0,eth,tokens,shares],m⟩
      (debit s e (shares-amount) (funds-amount))
      (burnBill s e (shares-amount) (funds-amount)) := by
  let funds := balance state e.caller
  let shares := supply state
  let key := units e.caller
  let t := s.store e key (funds-arg i 4)
  let u := debit s e (shares-arg i 4) (funds-arg i 4)
  have bound : funds ≤ shares := valid.lp.issued.bound e.caller
  have first := Paths.removeDebit i e s funds key eth tokens shares m
  have second := Paths.removeSupply i e t eth tokens shares m
  unfold arg at paid
  rw [sub_exact (x:=funds) (Nat.lt_of_le_of_lt bound valid.lp.fits) paid] at first
  rw [sub_exact (x:=shares) valid.lp.fits (Nat.le_trans paid bound)] at second
  exact two first (store (pc:=1880) rfl rw (by simp)) second
    (store (pc:=1888) rfl rw (by simp)) (Paths.send i e u eth tokens shares m)

end FormalEVM.Market.Liquidity
