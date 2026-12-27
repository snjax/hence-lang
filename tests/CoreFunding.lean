import Hence.Core.Refute.Tell

namespace Hence.Core.Refute.Test
private def start : World :=
  { purse := [((9, 1), 7)], hosts := [(5, {spec := default})] }

private def send : Move :=
  {caller := 1, target := 9, method := some "transfer(address,uint256)",
   args := #[.lit 5, .lit 3], wait := 7}

private def refused (m : Move) (w := start) : Bool :=
  (m.play w).toOption.isNone

#guard refused {send with method := none}
#guard refused {send with method := some "approve(address,uint256)"}
#guard refused {send with args := #[.lit 5]}
#guard refused {send with args := #[.lit 4, .lit 3]}
#guard refused {send with args := #[.lit 5, .lit 0]}
#guard refused {send with args := #[.lit 5, .lit 8]}
#guard refused {send with args := #[.lit 5, .lit (2^256)]} {start with purse := [((9,1),2^256)]}
#guard refused send {start with purse := [((9,1),7), ((9,5),2^256-3)]}
#guard refused send {start with purse := []}
#guard refused {send with value := .lit 1}
#guard refused {send with times := 2}
#guard refused {send with target := 0}

private def correct : Bool := Id.run do
  let .ok (w,t) := send.play start | return false
  let ordinary := {t with funding := none, times := 3}
  let c := { (default : Course) with played := #[t, ordinary, t] }
  let ns : Names := [(1,"alice"), (5,"vault"), (9,"coin")]
  let report : Counterexample :=
    {contract := "pair", time := 0, stands := [], calls := [], balances := [],
     transfers := c.payments.map fun (i,p) => Funding.line ns i p}
  let .ok (.arr rows) := (report.json "example").getObjVal? "transfers" | return false
  let expected (n : Nat) := Lean.Json.mkObj [("from", "alice"), ("to", "vault"), ("token", "coin"),
    ("amount", "3"), ("after", .num n)]
  return w.time == start.time + 7 && w.purse.held 9 1 == 4 && w.purse.held 9 5 == 3 &&
    w.got.held 9 5 == 3 && rows == #[expected 0, expected 3]

#guard correct

private def cash : World := {start with purse := [((0,1),7)]}
private def forced : Move := {send with target := 0, method := some "#ether"}

#guard refused {send with target := 0} cash
#guard refused {send with method := forced.method} start
#guard refused {forced with value := .lit 1} cash
#guard refused forced start

private def outsideCall : Bool := Id.run do
  let .ok (w,t) := forced.play cash | return false
  let some line := t.funding | return false
  let c := {(default : Course) with played := #[t]}
  let m := (literal c)[0]?
  let shown := line.line [(1,"alice"), (5,"vault")] 0
  return w.purse.held 0 1 == 4 && w.purse.held 0 5 == 3 && t.records.isEmpty &&
    t.values.isEmpty && c.story.entries.isEmpty && m == some forced &&
    shown.asset == "ether" && shown.describe.endsWith "3 wei to vault without a call"

#guard outsideCall
end Hence.Core.Refute.Test
