import Hence.DSL.ThreePool.State
import Hence.DSL.ThreePool.Liquidity

namespace Hence.DSL.ThreePool
open Fixed Math

namespace Assets
private def a := Field.scalar .address
private def n := Field.scalar .uint
private def b := Field.scalar .bool

def balanceOf : Header := ⟨"balanceOf",[a],[n],true⟩
def totalSupply : Header := ⟨"totalSupply",[],[n],true⟩
def transfer : Header := ⟨"transfer",[a,n],[b],false⟩
def transferFrom : Header := ⟨"transferFrom",[a,a,n],[b],false⟩
def issue : Header := ⟨"mint",[a,n],[b],false⟩
def redeem : Header := ⟨"burnFrom",[a,n],[b],false⟩

def read (req : Request) : Flow Nat :=
  .call req fun
    | .returned [x] => if x < 2^256 then .done x else .fail
    | _ => .fail

/-- Historical coins can return no value. LP mint and burn must acknowledge. -/
def move (req : Request) (allowEmpty : Bool) : Flow Unit :=
  .call req fun
    | .returned [1] => .done ()
    | .returned [] => if allowEmpty then .done () else .fail
    | _ => .fail
end Assets

def Pool.supply (s : Pool) := Assets.read ⟨s.token,Assets.totalSupply,[]⟩

def Pool.funds (s : Pool) (msg : Fixed.Context) (i : Nat) :=
  Assets.read ⟨s.coins.get i,Assets.balanceOf,[msg.self]⟩

def Pool.pay (s : Pool) (msg : Fixed.Context) (i n : Nat) :=
  Assets.move ⟨s.coins.get i,Assets.transfer,[msg.sender,n]⟩ true

def Pool.collect (s : Pool) (msg : Fixed.Context) (i n : Nat) : Flow Nat := do
  let debit := Assets.move ⟨s.coins.get i,Assets.transferFrom,[msg.sender,msg.self,n]⟩ true
  if i = 2 then
    let start ← s.funds msg i
    debit
    return ← sub (← s.funds msg i) start
  debit
  return n

def Pool.issue (s : Pool) (msg : Fixed.Context) (n : Nat) :=
  Assets.move ⟨s.token,Assets.issue,[msg.sender,n]⟩ false

def Pool.redeem (s : Pool) (msg : Fixed.Context) (n : Nat) :=
  Assets.move ⟨s.token,Assets.redeem,[msg.sender,n]⟩ false

def each (f : Nat → Flow Nat) : Flow Triple := do
  return ⟨← f 0, ← f 1, ← f 2⟩

def allCoins (f : Nat → Flow Unit) : Flow Unit := do
  f 0
  f 1
  f 2

def Pool.quote (s : Pool) (msg : Fixed.Context) (i j : Int) (dx : Nat) (underlying : Bool) :
    Flow Nat := do
  return ← getDy s.balances (← s.amp msg.time) s.fee (← index i 3) (← index j 3) dx underlying

def Pool.one (s : Pool) (msg : Fixed.Context) (shares i : Nat) : Flow (Nat × Nat) := do
  let amp ← s.amp msg.time
  let rate ← lpRate s.fee
  return ← single s.balances amp rate (← s.supply) shares i

def Pool.surplus (s : Pool) (msg : Fixed.Context) (i : Nat) : Flow Nat := do
  require (i < 3)
  return ← sub (← s.funds msg i) (s.balances.get i)

end Hence.DSL.ThreePool
