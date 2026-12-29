import Hence.Core.Storage.Lanes
import Hence.Core.Spec.Import

open Hence.Core Hence.Core.Storage

private def rest : Layout := { entries := [.scalar [0,1,2,3,4,5,6], .direct [256] 8] }
private def names := ["reserve","accrued"]
private def mapped : Layout := { entries := [.chain ⟨0,[]⟩ [(some 32,⟨0,[]⟩)]] }

#eval show IO Unit from do
  let files ← Spec.Import.readFiles "examples/core/ThreePool.hence"
  let .ok (p,_) := Spec.Import.parseFiles files | throw (IO.userError "ThreePool source")
  let some xs := Lanes.plan p names rest 7 | throw (IO.userError "no layout")
  unless xs == [⟨"reserve",[0],7,0,128⟩, ⟨"accrued",[0],7,128,128⟩,
    ⟨"reserve",[1],8,0,64⟩, ⟨"reserve",[2],8,64,64⟩,
    ⟨"accrued",[1],8,128,64⟩, ⟨"accrued",[2],8,192,64⟩] do
    throw (IO.userError s!"unexpected plan {repr xs}")
  let [a,b,c,d,e,f] := xs | throw (IO.userError "six coordinates expected")
  let tight := [{a with width := 100},b,{c with width := 60},d,e,f]
  let tagged : Layout := { entries := [.hashed 0 [32,32] 1] }
  unless Lanes.check p names tagged tight.reverse do throw (IO.userError "alternative widths")
  for (what,bad) in [
      ("missing key",xs.tail), ("duplicate",a :: xs),
      ("wrong table",{a with table := "token"} :: xs.tail),
      ("out of range",{a with keys := [3]} :: xs.tail),
      ("lost high bit",{a with width := 99} :: xs.tail),
      ("lost high bit of USDC",[a,b,{c with width := 59},d,e,f]),
      ("wrong scale",[{a with keys := [1]},b,{c with keys := [0]},d,e,f]),
      ("empty",{a with width := 0} :: xs.tail),
      ("overlap",[a,{b with shift := 127},c,d,e,f]),
      ("past end",[a,b,c,d,e,{f with shift := 193}]),
      ("scalar",{a with slot := 6} :: xs.tail),
      ("bank",{a with slot := 511} :: xs.tail),
      ("upgrade",{a with slot := 2^161-1} :: xs.tail),
      ("wrap",{a with slot := 2^256} :: xs.tail)] do
    if Lanes.check p names rest bad then throw (IO.userError s!"accepted {what}")
  unless mapped.check && (Lanes.extend mapped xs).check && mapped.risk != (Lanes.extend mapped xs).risk do
    throw (IO.userError "expected a larger collision premise")
  if Lanes.check p names mapped xs || Lanes.check p ("reserve" :: names) rest xs ||
     Lanes.check {p with invariants := []} names rest xs then
    throw (IO.userError "accepted different assumptions")
  let s : Spec.State := fun table ks =>
    let cap := if ks == [0] then 10^30 else 10^18
    if table == "reserve" then cap - 1 else 1
  for x in xs do
    let w := Lanes.encode s x.slot xs
    unless x.read w == s x.table x.keys do throw (IO.userError "round trip")
    for v in [0,2^x.width - 1] do
      let next := x.write w v
      unless next < 2^256 && x.read next == v do throw (IO.userError "write")
      for y in xs do
        if x.slot == y.slot && x != y && y.read next != y.read w then
          throw (IO.userError "changed neighbour")
  -- Exhaust every subset of the six coordinates. The expected writes follow
  -- directly from the coin indices, independently of the implementation.
  let st : Hence.EVM.Storage.State := { current := fun i => if i == 9 then 123 else Lanes.encode s i xs }
  for mask in [:64] do
    let u : Spec.State := fun table ks =>
      let j := 2 * ks.headD 0 + (if table == "reserve" then 0 else 1)
      if mask.testBit j then 0 else s table ks
    let changed := Lanes.changes xs s u
    let expected := (if mask % 4 == 0 then [] else [7]) ++ (if mask < 4 then [] else [8])
    unless changed == expected do throw (IO.userError s!"wrong writes {mask}")
    let next := Lanes.commit xs u {} st changed
    unless next.current 9 == 123 && !next.warm 9 do throw (IO.userError "unrelated word")
    for i in [7,8] do
      unless next.warm i == expected.contains i && next.current i == Lanes.encode u i xs do
        throw (IO.userError "batch update")
    for x in xs do
      unless x.read (next.current x.slot) == u x.table x.keys do throw (IO.userError "batch read")

#eval show IO Unit from do
  let files ← Spec.Import.readFiles "tests/core/Board.hence"
  let .ok (p,_) := Spec.Import.parseFiles files | throw (IO.userError "Board source")
  let some xs := Lanes.plan p ["halted","posted"] rest 7 | throw (IO.userError "boolean tables")
  unless xs.length == 54 && Lanes.slots xs == [7] && xs.all (·.width == 1) do
    throw (IO.userError "missing triple key or wasted bits")
  let up : Spec.State := fun _ _ => 1
  let down : Spec.State := fun _ _ => 0
  let full := Lanes.commit xs up {} {} (Lanes.changes xs down up)
  let empty := Lanes.commit xs down {} full (Lanes.changes xs up down)
  unless full.current 7 == 2^54 - 1 && empty.current 7 == 0 do throw (IO.userError "padding")
  for table in ["price","quota","missing"] do
    if (Lanes.plan p [table] rest 7).isSome then throw (IO.userError s!"accepted {table}")
