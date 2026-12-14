import ir.Counterexample
namespace IR.Pool

-- Independent decode of the emitted hex. JUMPDEST in immediate data is not
-- a block boundary. The raw machine never dispatches a checked IR macro.
elab "disassemble" path:str : term => do
  let raw := (← IO.FS.readFile path.getString).trimAscii.toString
  unless raw.startsWith "0x" do throwError "bad hex"
  let s := raw.drop 2
  let alphabet := "0123456789abcdef".toList
  let mut data := #[]
  let mut hi := none
  for c in s.toString.toList do
    let n := alphabet.idxOf c
    if n ≥ 16 then throwError "bad digit"
    match hi with
    | some x =>
      data := data.push (x*16+n)
      hi := none
    | none => hi := some n
  if hi.isSome then throwError "truncated hex"
  let mut rows : Array (Nat × List Atom) := #[]
  let mut acc := #[]
  let mut base := 0
  let mut pc := 0
  while pc < data.size do
    let op := data[pc]!
    if op == 91 && !acc.isEmpty then
      rows := rows.push (base,acc.toList)
      acc := #[]
      base := pc
    let n := if 96 ≤ op ∧ op ≤ 127 then op-95 else 0
    if pc+1+n > data.size then throwError "truncated push"
    acc := acc.push (.evm op (data.extract (pc+1) (pc+1+n)).toList)
    pc := pc+1+n
  return Lean.toExpr (rows.push (base,acc.toList)).toList

set_option maxRecDepth 240000
set_option maxHeartbeats 100000000
def rawRows : View.Rows := disassemble "ir/curve.runtime.hex"
theorem rawCode : emit (rawRows.flatMap Prod.snd) = runtime := by rfl
theorem rawOffsets : View.layout 0 rawRows = true := by decide +kernel
def rawQuote := View.invoke rawRows world [6562,7694] 6000
theorem rawFromPC0 : rawQuote = .ok observed
    [990810042210314007019906,3000000000000000000000000] := by decide +kernel

theorem rawViolation :
    emit (rawRows.flatMap Prod.snd) = plan.runtime ∧ View.layout 0 rawRows = true ∧
    rawQuote = quote ∧
    ∃ q trace, rawQuote = .ok q trace ∧
      ¬ admissibleQuote Curve3Pool.Precision.exampleOrder ⟨1,0⟩ 4000000 q :=
  ⟨rawCode.trans runtime_emitted.symm, rawOffsets, rawFromPC0.trans fromPC0.symm,
    _,_,rawFromPC0,observable⟩
end IR.Pool
