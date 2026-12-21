import Hence.DSL.Fixed.Source

namespace TestSourceBook
open HenceSourceBook

def token := include_str "../examples/fixed/Token.hence"
def check (s : String) : Option Model := (parse (s.toUTF8.data.toList.map UInt8.toNat)).toOption
def changed (a b : String) := check (token.replace a b)

#guard (check token).isSome
#guard changed "Account" "Holder" == check token
#guard changed "limit" "credits" == check token
#guard changed "dst.balance = ?" "dst.balance += amount" == check token
#guard changed "src.balance -= amount" "src.balance = ?" == none
#guard changed "creator.balance = initial" "creator.balance = 0" == none
#guard changed "sum(Account.balance) = supply" "sum(Account.balance) = 1" == none
#guard changed "amount)\n    return true" "amount)\n    return false" == none
#guard changed "move(sender, to, amount)" "move(to, sender, amount)" == none
#guard changed "limit(owner, spender) -= amount" "limit(spender, owner) -= amount" == none
#guard changed "2^256 - 1" "2^256 - 2" == none
#guard changed "move(owner, to, amount)" "require amount > 1\n    move(owner, to, amount)" == none
#guard changed "move(owner, to, amount)" "supply = amount\n    move(owner, to, amount)" == none
#guard changed "limit(owner, spender) = amount" "limit(owner, spender) = amount / 0" == none
#guard changed "owner.balance" "Account(msg.sender).balance" == none
#guard changed "Approval(owner, spender, amount)" "Approval(spender, owner, amount)" != check token
#guard (check (token ++ "\n#eval IO.println 42")).isNone
#guard (check (token ++ "\nimport Lean")).isNone

def alternate := ((token.replace "external transfer(" "external pay(").replace
  "if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }"
  "limit(owner, spender) -= amount").replace "return true" ""
#guard (check alternate).map (fun m => m.rows.map fun r => (r.name,r.op,r.acknowledge)) ==
  some [("totalSupply", .total, false), ("balanceOf", .balance, false),
        ("allowance", .permission, false), ("pay", .move, false), ("approve", .grant, false),
        ("transferFrom", .delegated false, false)]

end TestSourceBook
