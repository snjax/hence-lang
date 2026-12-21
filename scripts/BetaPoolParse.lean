import Hence.DSL.PoolSource

/-- Measure parsing independently of the implementation selected by PoolSource.lean. -/
def main (args : List String) : IO Unit := do
  let (addresses, paths) := args.splitAt 4
  let links := addresses.filterMap String.toNat?
  unless links.length == 4 do throw (IO.userError "expected four Stable addresses")
  for path in paths do
    let raw ← IO.FS.readBinFile path
    match Hence.DSL.PoolSource.parse (raw.data.toList.map UInt8.toNat) links with
    | .ok _ => IO.println "ok"
    | .error e => IO.println ("error " ++ e)
