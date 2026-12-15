import FormalEVM.IR.Auto.Progress

namespace TestSequenceBudget
open FormalEVM IR.Auto IR.Auto.Coverage DSL.Fixed World World.Execution
open FrameProof.Remote
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def groups : List (Group Unit) :=
  [⟨[1,4],.sequence (fun _ => True)⟩,⟨[2],.query (fun _ => True) (fun _ _ => [])⟩,
   ⟨[3,4],.remote (fun _ => True)⟩]
example : (List.range 5).map (sequenceEligible groups) = [false,true,false,false,false] := by decide

def req : Request := ⟨400,⟨"set",[],[.scalar .bool],false⟩,[]⟩
def frame : Frame := ⟨200,200,100,0,[],0,false⟩
def journal (parent peer : EVM.Bytes) (warm : Bool) (depth : Nat) : State :=
  {ledger := {state := {}, code := fun a => if a = 200 then parent else peer}
   warm := fun _ => warm, depth}
def site (j : State) (mode : AbiCall.Ack) (ret : Nat) (xs : List Nat := []) : Process :=
  {env := frame, journal := writeTransient j frame.owner 0 1, cpu := ⟨0,FrameProof.Remote.Token.stack req mode ret xs,
    FrameProof.payload (encoded req)⟩}

-- All modes, any peer, short stack, depth, cold or warm target and budget.
theorem measured (parent peer : EVM.Bytes) (mode : AbiCall.Ack) (d ret : Nat)
    (xs : List Nat) (small : xs.length ≤ 1015) (warm : Bool) (depth : Nat)
    (ok : FrameProof.Remote.Token.check mode parent (EVM.jumpdests parent) 0 d ret = true) :
    let j := journal parent peer warm depth
    payment j (site j mode ret xs) = Sequence.moveBill j (site j mode ret xs) 400 req ret xs mode := by
  intro j
  have typed : FrameProof.Remote.Token.Site (site j mode ret xs) req mode 0 d ret xs [] :=
    ⟨ok,rfl,rfl,by cases mode <;> simp [AbiCall.Ack.rest] <;> omega⟩
  exact Sequence.moveBill.eq j typed

def wordGuard (d : UInt8) : EVM.Bytes :=
  [91,61,96,32,24,96,d,87,95,81,96,1,24,96,d,87,91,86]
def strict (d : UInt8) : EVM.Bytes := [90,241,21,96,d,87] ++ wordGuard d
def compat (t d : UInt8) : EVM.Bytes :=
  [91,21,96,d,87,80,61,21,97,0,t+16,87,97,0,t,86] ++ wordGuard d
def tail : EVM.Bytes := [91,0,91,95,95,253]
def code := strict 26 ++ tail
def optional := ([90,241] : EVM.Bytes) ++ compat 18 38 ++ tail
def shared := ([90,241,97,0,6,86] : EVM.Bytes) ++ compat 22 42 ++ tail

def valid (c : EVM.Bytes) (mode : AbiCall.Ack) (d ret : Nat) :=
  FrameProof.Remote.Token.check mode c (EVM.jumpdests c) 0 d ret

example : valid code .strict 26 24 = true := by decide
example : valid optional (.optional 18) 38 36 = true := by decide
example : valid shared (.shared 6 22) 42 40 = true := by decide
example : valid optional .strict 38 36 = false := by decide
example : valid shared (.shared 6 22) 42 41 = false := by decide

def bill (peer : EVM.Bytes) (warm := false) (depth := 0) :=
  let j := journal code peer warm depth
  Sequence.moveBill j (site j .strict 24) 400 req 24 [] .strict

def result (price : Payment) (gas : Nat) :=
  (price gas).map fun a => (a.exit,a.gasLeft,a.observed.length)

-- The parent pays a cold or warm access fee, one child and the strict guard.
def answer : EVM.Bytes := [96,1,95,82,96,32,95,243]
example : result (bill answer) 2689 = some (.exception,0,1) := by rfl
example : result (bill answer) 2690 = some (.returned [],0,1) := by rfl
example : result (bill answer true) 190 = some (.returned [],0,1) := by rfl
example : result (bill (answer.set 1 2)) 2685 = some (.reverted [],0,1) := by rfl
example : result (bill [] false 1024) 2622 = some (.exception,0,0) := by rfl
example : result (bill [] false 1024) 2623 = some (.reverted [],0,0) := by rfl

-- A successful empty reply is legal only under the compatibility policy.
def empty (parent : EVM.Bytes) (mode : AbiCall.Ack) (ret : Nat) :=
  let j := journal parent [0] false 0
  Sequence.moveBill j (site j mode ret) 400 req ret [] mode

example : result (bill [0]) 2645 = some (.reverted [],0,1) := by rfl
example : result (empty optional (.optional 18) 36) 2649 = some (.returned [],0,1) := by rfl
example : result (empty shared (.shared 6 22) 40) 2660 = some (.returned [],0,1) := by rfl

-- Check both helpers, the selector write, and the release on the shared path.
def mixed : EVM.Bytes :=
  strict 54 ++ [91,99,0x3f,0xa4,0xf2,0x45,95,82] ++
    [90,250,21,96,54,87,61,96,32,24,96,54,87,95,81,144,86] ++
    [91,95,95,93,0,91,95,95,253]
def trace : Sequence.Trace :=
  .move .strict 54 24 <| .op (.next .label) <| .op (.next (.push 4 0x3fa4f245)) <|
    .op (.next .zero) <| .word 0 <| .invoke 54 49 <| .op (.next .label) .done
def checked (c : EVM.Bytes) := trace.check c (EVM.jumpdests c) 0
example : checked mixed = true := by decide
example : checked (mixed.set 17 2) = false := by decide
example : checked (mixed.set 33 241) = false := by decide
example : checked (mixed.set 52 0) = false := by decide

-- The first call stores 7, the second call reads the same slot in static mode.
def peer : EVM.Bytes :=
  [95,84,128,96,19,87,80,96,7,95,85] ++ answer ++ [91,95,82,96,32,95,243]
def query : Request := ⟨400,⟨"value",[],[.scalar .uint],true⟩,[]⟩
def mixedBill : Payment :=
  let j := journal mixed peer false 0
  let xs := operands query 49 []
  Sequence.moveBill j (site j .strict 24 xs) 400 req 24 xs .strict
theorem mixedRun :
    let j := journal mixed peer false 0
    payment j (site j .strict 24 (operands query 49 [])) = mixedBill :=
  measured mixed peer .strict 54 24 (operands query 49 []) (by decide) false 0 (by decide)

def history (gas : Nat) :=
  (mixedBill gas).map fun o =>
    (o.exit,o.gasLeft,o.pending.ledger.state.current 400 0,
      o.pending.ledger.state.transient frame.owner 0,o.observed.map (·.exit))

-- Both calls successfully finish before the final release. With one less
-- unit of gas the parent rolls everything back but retains both observations.
def replies : List Exit := [.returned (EVM.write 32 1),.returned (EVM.write 32 7)]
example : history 25215 = some (.returned [],0,7,0,replies) := by rfl
example : history 25214 = some (.exception,0,0,0,replies) := by rfl

-- EIP-150 can leave the parent enough gas to *revert* after child exhaustion.
theorem childExhausted : history 25000 = some (.reverted [],328,0,0,[.exception]) := by rfl

example :
    let j := journal mixed peer false 0
    ¬ Sequence.Short j frame j mixedBill 25000 := by
  intro j h
  obtain ⟨_,ran⟩ := h.exhausts
  have eq := childExhausted
  rw [history,ran] at eq
  cases eq

-- Unsupported child execution is not a budget failure.
example : bill [0x41] false 0 3000 = none := by rfl
example :
    let j := journal code [0x41] false 0
    ¬ Sequence.Short j frame j (bill [0x41]) 3000 := by
  intro j h
  obtain ⟨_,ran⟩ := h.exhausts
  rw [show bill [0x41] false 0 3000 = none by rfl] at ran
  contradiction

end TestSequenceBudget
