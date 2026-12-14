import FormalEVM.DSL.CurveLP
import FormalEVM.DSL.Bounded.Unique
import FormalEVM.DSL.LP.Issue

namespace FormalEVM.DSL.CurveLP
open Bounded (Bytes number)

structure Valid (s : State) : Prop where
  lp : LP.Valid s
  issuer : minter s < 2^160
  digits : precision s ≤ 77
  name : ∃ b, title.holds s b
  symbol : ∃ b, ticker.holds s b

def appoint (s : State) (a : Nat) := replace s (.scalar "issuer") a

def relabel (s : State) (a b : Bytes) : State :=
  let s := replace s (.scalar "tokenName") a.length
  let s := replace s (.scalar "tokenName$0") (number 32 a)
  let s := replace s (.scalar "tokenName$1") (number 32 (a.drop 32))
  let s := replace s (.scalar "tokenSymbol") b.length
  replace s (.scalar "tokenSymbol$0") (number 32 b)

def initial (caller : Nat) (a b : Bytes) (places quantity : Nat) : State :=
  let s := relabel empty a b
  let s := appoint (replace s (.scalar "precision") places) caller
  LP.mint s caller (quantity * 10^places)

variable {s t : State} {caller a b n : Nat} {x y : Bytes}

theorem Valid.pre (v : Valid s) : contract.invariant s :=
  invariant_iff.mpr ⟨v.issuer,LP.invariant_iff.mpr v.lp.issued⟩

theorem Valid.transfer (v : Valid s) (b : Nat) (funded : n ≤ LP.balance s a) :
    Valid (LP.transfer s a b n) := ⟨v.lp.transfer b funded,v.issuer,v.digits,v.name,v.symbol⟩

theorem Valid.approve (v : Valid s) (a b : Nat) (fits : n < 2^256) :
    Valid (LP.approve s a b n) := ⟨v.lp.approve a b fits,v.issuer,v.digits,v.name,v.symbol⟩

theorem Valid.spend (v : Valid s) (b caller : Nat) (funded : n ≤ LP.balance s a) :
    Valid (LP.spend s a b caller n) := ⟨v.lp.spend b caller funded,v.issuer,v.digits,v.name,v.symbol⟩

theorem Valid.mint (v : Valid s) (a : Nat) (fits : LP.supply s + n < 2^256) :
    Valid (LP.mint s a n) := ⟨v.lp.mint a fits,v.issuer,v.digits,v.name,v.symbol⟩

theorem Valid.burn (v : Valid s) (funded : n ≤ LP.balance s a) :
    Valid (LP.burn s a n) := ⟨v.lp.burn funded,v.issuer,v.digits,v.name,v.symbol⟩

theorem Valid.appoint (v : Valid s) (fits : a < 2^160) : Valid (appoint s a) :=
  ⟨⟨v.lp.issued,v.lp.fits,v.lp.limits⟩,fits,v.digits,v.name,v.symbol⟩

theorem Valid.relabel (v : Valid s) (name : x.length ≤ 64) (symbol : y.length ≤ 32) :
    Valid (relabel s x y) :=
  ⟨⟨v.lp.issued,v.lp.fits,v.lp.limits⟩,v.issuer,v.digits,⟨x,name,rfl⟩,⟨y,symbol,rfl⟩⟩

theorem Valid.initial (sender : caller < 2^160) (name : x.length ≤ 64) (symbol : y.length ≤ 32)
    (digits : a ≤ 77) (fits : b * 10^a < 2^256) :
    Valid (initial caller x y a b) := by
  let t := CurveLP.appoint (replace (CurveLP.relabel empty x y) (.scalar "precision") a) caller
  have good : Valid t :=
    ⟨⟨LP.Valid.empty.issued,LP.Valid.empty.fits,LP.Valid.empty.limits⟩,sender,digits,
      ⟨x,name,rfl⟩,⟨y,symbol,rfl⟩⟩
  apply good.mint
  change 0 + b * 10^a < 2^256
  rwa [Nat.zero_add]

theorem name_iff (holds : title.holds s x) :
    program.read "name" s y t ↔ y = x ∧ t = s := by
  change (∃ f, some title = some f ∧ f.holds s y ∧ t = s) ↔ _
  simp only [Option.some.injEq,eq_comm (a := title),exists_eq_left]
  exact and_congr_left' ⟨fun h => h.unique (by decide) holds,by rintro rfl; exact holds⟩

theorem symbol_iff (holds : ticker.holds s x) :
    program.read "symbol" s y t ↔ y = x ∧ t = s := by
  change (∃ f, some ticker = some f ∧ f.holds s y ∧ t = s) ↔ _
  simp only [Option.some.injEq,eq_comm (a := ticker),exists_eq_left]
  exact and_congr_left' ⟨fun h => h.unique (by decide) holds,by rintro rfl; exact holds⟩

end FormalEVM.DSL.CurveLP
