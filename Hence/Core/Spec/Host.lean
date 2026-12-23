import Hence.Core.Spec.Upgrade

/-!
A contract whose code can be replaced, as one ordinary specification.

The account keeps the code of the first version for ever. One more entry of its
storage, `seat`, names the version that runs and the address of its code. It is
zero in a new contract. The method that upgrades writes there `n * 2^160 + x`,
where `n` is the number of the version that gives up its place and `x` the
address of the next code. The next code then changes the storage and writes its
own number. So a version that is running finds zero or its own number there,
and the change can happen only once.

Everything else about such a contract is said and proved as for any other.
-/
namespace Hence.Core.Spec

/-- No source can use this name. -/
def seat : String := "$version"

/-- Version `n` with its code at the address `x`. -/
def seated (n x : Nat) : Nat := n * 2^160 + x

/-- What stands at the seat. -/
def held : Expr := .read seat []

/-- Nothing has been upgraded, or version `n` runs. -/
def seatRule (n : Nat) : Invariant where
  rule := .holds ((Expr.op .eq held (.lit 0)).or
    ((Expr.op .le (.lit (n * 2^160)) held).and (.op .lt held (.lit ((n+1) * 2^160)))))

def seatTable : Table := {name := seat, value := .uint}

/-- The method that upgrades, as the version sees it that gives up its place. The rest is done by the next code. -/
def Upgradeable.entry (x : Upgradeable) (n : Nat) : Method where
  name := x.method
  inputs := [{name := "next", ty := .address, wire := .address}]
  line := x.line
  body := .step x.line [] (.require (.op .eq (.ctx .sender) x.who) .empty)
    (.step x.line [] (.write seat [] (.set (.op .add (.lit (n * 2^160)) (.var 0)))) .stop)

/-- The same method of a version that cannot be replaced. Its code answers only the version before it,
    and that one has given up its place when this code runs. -/
def Upgradeable.past (x : Upgradeable) (line : Nat) : Method where
  name := x.method
  inputs := [{name := "next", ty := .address, wire := .address}]
  line
  body := .step line [] (.require (.lit 0) .empty) .stop

/-- What the version adds to the methods that its source declares. -/
def Version.gates (v : Version) : List Method :=
  let now := (v.upgradeable.map (·.entry v.number)).toList
  now ++ ((v.upgrade.map fun u => u.gate.past u.line).toList.filter fun m => now.all (·.canonical != m.canonical))

def Version.hosted (v : Version) : Bool := v.upgradeable.isSome || v.upgrade.isSome

/-- The whole behaviour of a version, with the place where its number stands. -/
def Version.host (v : Version) : Spec :=
  if v.hosted then {v.spec with
    tables := v.spec.tables ++ [seatTable]
    invariants := v.spec.invariants ++ [seatRule v.number]
    methods := v.spec.methods ++ v.gates}
  else v.spec

/-- The upgrade between the hosted specifications. -/
def Upgrade.host (u : Upgrade) : Upgrade := {u with
  old := u.was
  fields := u.fields ++ [(seat,.value (.op .add (.lit ((u.number+1) * 2^160)) (.op .mod held (.lit (2^160)))))]}

end Hence.Core.Spec
