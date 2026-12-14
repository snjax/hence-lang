/- The CLI and the delivered theorem use this same parser on the original file
   bytes. No fragment of the source is interpreted as a Lean term or command. -/
namespace FormalEVM.PoolPlan

inductive Family where
  | v1 | liquidity | stable
  deriving BEq

structure Request where
  family : Family
  creator : Nat
  nonce : Nat
  pins : List Nat
  maxPoolGas : Nat
  maxPoolBytes : Nat

def Family.name : Family → String
  | .v1 => "V1"
  | .liquidity => "Liquidity"
  | .stable => "Stable"

def Family.keys : Family → List String
  | .stable => ["pool", "coinA", "coinB", "coinC"]
  | _ => ["pool", "assetA", "assetB"]

private def push (word : List Char) (acc : List String) : List String :=
  if word.isEmpty then acc else String.ofList word.reverse :: acc

private def tokens : List Nat → List Char → List String → Except String (List String)
  | [], w, acc => .ok (push w acc).reverse
  | b :: bs, w, acc =>
    if b == 32 || b == 9 || b == 10 || b == 13 then tokens bs [] (push w acc)
    else if b == 123 || b == 125 || b == 61 then
      tokens bs [] (String.singleton (Char.ofNat b) :: push w acc)
    else if 33 ≤ b && b ≤ 126 then tokens bs (Char.ofNat b :: w) acc
    else .error "expected ASCII text"

private def number (s : String) : Option Nat := do
  let (base, digits) := match s.toList with
    | '0' :: 'x' :: rest => (16, rest)
    | ds => (10, ds)
  guard (!digits.isEmpty && digits.length ≤ (if base == 16 then 40 else 49))
  digits.foldlM (init := 0) fun n c => do
    let b := c.toNat
    let d := if 48 ≤ b && b ≤ 57 then b - 48
             else if 97 ≤ b && b ≤ 102 then b - 87
             else if 65 ≤ b && b ≤ 70 then b - 55
             else 16
    guard (d < base)
    return base * n + d

private def fields (names : List String) :
    List String → List (String × Nat) → Except String (List (String × Nat))
  | ["}"], acc => .ok acc
  | k :: "=" :: raw :: rest, acc => do
    unless names.contains k do throw ("unknown field " ++ k)
    if (acc.lookup k).isSome then throw ("duplicate field " ++ k)
    let some n := number raw | throw ("expected decimal or 0x hexadecimal value for " ++ k)
    fields names rest ((k,n) :: acc)
  | _, _ => .error "expected field = value or closing brace"

private def ordinary (n : Nat) : Bool := 10 < n && n < 2^160

/-- Addresses use the links order, pool first. Zero is reserved for an
    omitted creator or cap. A nonce is only meaningful with a creator. -/
def parse (src : List Nat) : Except String Request := do
  unless src.length ≤ 1024 do throw "project exceeds 1024 bytes"
  let "deploy" :: name :: "{" :: rest ← tokens src [] []
    | throw "expected deploy V1, Liquidity or Stable followed by { ... }"
  let family ← match name with
    | "V1" => pure Family.v1
    | "Liquidity" => pure Family.liquidity
    | "Stable" => pure Family.stable
    | _ => throw "unknown pool profile"
  let ks := family.keys
  let fs ← fields (["creator", "nonce", "maxPoolGas", "maxPoolBytes"] ++ ks) rest []
  let pins := ks.filterMap (fun k => fs.lookup k)
  if !pins.isEmpty && pins.length != ks.length then throw "provide all linked addresses or none"
  unless pins.all ordinary && pins.eraseDups == pins do
    throw "expected distinct nonzero addresses outside Cancun precompiles"
  let creator := fs.lookup "creator"
  let nonce := fs.lookup "nonce"
  match creator with
  | some n =>
    unless ordinary n && !pins.contains n do throw "invalid or colliding creator"
    unless nonce.getD 0 + ks.length < 2^64 do throw "not enough CREATE nonces"
  | none =>
    if nonce.isSome then throw "nonce requires creator"
    if pins.isEmpty then throw "provide a creator or all linked addresses"
  let gas := fs.lookup "maxPoolGas"
  let size := fs.lookup "maxPoolBytes"
  if gas == some 0 || size == some 0 then throw "deployment limits must be positive"
  return ⟨family, creator.getD 0, nonce.getD 0, pins, gas.getD 0, size.getD 0⟩

def accepts (src : List Nat) (family : Family) (links : List Nat)
    (creator nonce gas size : Nat) : Bool :=
  match parse src with
  | .error _ => false
  | .ok r =>
    r.family == family && r.creator == creator && r.nonce == nonce &&
    (r.pins.isEmpty || r.pins == links) &&
    (r.maxPoolGas == 0 || gas ≤ r.maxPoolGas) &&
    (r.maxPoolBytes == 0 || size ≤ r.maxPoolBytes)

end FormalEVM.PoolPlan

-- CLI
def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    match FormalEVM.PoolPlan.parse (src.data.toList.map UInt8.toNat) with
    | .error message => IO.println ("error " ++ message)
    | .ok r =>
      let values := [r.creator, r.nonce, r.maxPoolGas, r.maxPoolBytes] ++ r.pins
      IO.println (String.intercalate " " (r.family.name :: values.map toString))
