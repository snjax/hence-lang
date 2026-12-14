import FormalEVM.DSL.Inventory

open FormalEVM.DSL.Inventory
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private def raw (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def inventory := include_str "Inventory.fem"
private def warehouse := include_str "Warehouse.fem"

private def two : Scheme := ⟨"Inventory",["left","right"],[("left",100)],
  [⟨"leftBalance",.read "left"⟩,⟨"rightBalance",.read "right"⟩,
   ⟨"toRight",.move "left" "right"⟩,⟨"toLeft",.move "right" "left"⟩]⟩

private def three : Scheme := ⟨"Warehouse",["dock","shelf","recovery"],[("dock",60),("shelf",40)],
  [⟨"stock",.move "dock" "shelf"⟩,⟨"restock",.move "recovery" "shelf"⟩,
   ⟨"refund",.move "shelf" "recovery"⟩,⟨"inbound",.read "dock"⟩,
   ⟨"onHand",.read "shelf"⟩,⟨"returned",.read "recovery"⟩]⟩

private theorem checkTwo : Translation (raw inventory) two := ⟨by decide +kernel,by decide +kernel⟩
private theorem checkThree : Translation (raw warehouse) three := ⟨by decide +kernel,by decide +kernel⟩

example : (declarations (raw warehouse)).toOption = some (three.contract,three.initial) :=
  checkThree.model

private def rejects (s : String) := (parse (raw s)).toOption.isNone

#guard rejects (inventory ++ "\n#eval IO.println 0")
#guard rejects (inventory.replace "left = 100" "left = 100 left = 100")
#guard rejects (inventory.replace "left = 100" "hidden = 100")
#guard rejects (inventory.replace "== 100" "== 99")
#guard rejects (inventory.replace "right, left, amount" "right, right, amount")
#guard rejects (inventory.replace "dst += n" "dst -= n")
#guard rejects (inventory.replace "dst += n" "dst += n dst += n")
#guard rejects (inventory.replace "src -= n" "require 0 < n src -= n")
#guard rejects (inventory.replace "require n <= src" "")
#guard rejects (inventory.replace "n <= src" "n < src")
#guard rejects (inventory.replace "n <= src" "n <= dst")
#guard rejects (inventory.replace "leftBalance()" "leftBalance(n: Nat)")
#guard rejects (inventory.replace "rightBalance" "leftBalance")
#guard rejects (warehouse.replace "shelf -= q" "shelf -= 1")
#guard rejects (warehouse.replace "shelf -= q" "shelf -= q recovery += q")
#guard rejects ("contract Large { state a, b: Nat constructor() { a = " ++
  toString (2^256-1 : Nat) ++ " b = 1 } external view read() = a }")
#guard !rejects "contract Empty { state a: Nat external view read() = a }"
#guard !rejects "contract Zero { state a: Nat constructor() { a = 0 } external view read() = a }"
