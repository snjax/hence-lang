import Notation

-- The token specification lives in FixedToken.lean.
namespace Uni
def net := 997
def base := 1000

-- x and y are the input and output reserves. LP supply stays fixed during a swap.
action swapIn (x y dx dy shares shares' : Nat) :=
  shares' = shares ∧ floorOf dy (net * dx * y) (base * x + net * dx)
action swapOut (x y dx dy shares shares' : Nat) :=
  shares' = shares ∧ dy < y ∧ above dx (base * x * dy) (net * (y - dy))

invariant product (x y dx dy : Nat) :=
  dy ≤ y ∧ x * y ≤ (x + dx) * (y - dy)

action addLiquidity (x y shares dx dy minted : Nat) :=
  above dy (dx * y) x ∧ floorOf minted (dx * shares) x

action removeLiquidity (x y shares burned dx dy : Nat) :=
  burned ≤ shares ∧ floorOf dx (burned * x) shares ∧ floorOf dy (burned * y) shares
end Uni

namespace Curve
def scale : Nat := 10^12
def feeBase : Nat := 10^10
def iterations := 255

-- x, y, z use the same precision. ann = 3 * A.
invariant surface (ann x y z d : Nat) :=
  (ann * (x+y+z) + d) * (27*x*y*z) = ann * d * (27*x*y*z) + d^4

action exchange (gross fee unit paid shares shares' : Nat) :=
  shares' = shares ∧ fee ≤ feeBase ∧
  floorOf paid (gross - (fee * gross) / feeBase) unit

action get_dy (gross fee unit quoted : Nat) :=
  let whole := gross / unit
  fee ≤ feeBase ∧ 0 < unit ∧ quoted + (fee * whole) / feeBase = whole
end Curve

-- Closed interfaces. V1 restricts the historical payable default to empty calls.
namespace PublicABI
structure Interface where
  methods : List (ABI.Entry × List ABI.Word)
  receiveEther : Bool := false

def token : Interface := ⟨ABI.Token.functions, false⟩
def exchange : Interface := ⟨ABI.V1.functions, ABI.V1.payableDefault⟩
def pool : Interface := ⟨ABI.Pool.functions, false⟩
end PublicABI
