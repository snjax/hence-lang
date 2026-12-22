import Hence.World.TailBlocks
import Hence.World.TailNonempty

namespace Hence.Tests.TailGraph
open World.Execution.Tail
open EVM

-- The first loop reads exactly the declared word. The second reads
-- one extra byte. A return address below other words must survive a join.
private def readLoop (offset : UInt8) : Bytes := [0x5b,0x60,offset,0x35,0x50,0x5f,0x56]

#guard Graph.check Graph.plain (readLoop 4) 36 0
#guard !Graph.check Graph.plain (readLoop 5) 36 0
#guard !Graph.check Graph.plain [0x5b,0x60,4,0x35,0x50,0x36,0x50,0x5f,0x56] 36 0
#guard Graph.check Graph.plain [0x60,5,0x60,7,0x56,0x5b,0,0x5b,0x56] 4 0
#guard !Graph.check Graph.plain [0x56] 4 0
#guard !Graph.check Graph.plain [0x37] 4 0
#guard !Graph.check Graph.plain [0x33,0x60,5,0x57,0,0x5b,0x36,0] 4 0

-- Both paths in a diamond call the same routine. Only one return site
-- inspects the size, so memoizing by PC alone would miss a bad path.
private def twoReturns : Bytes :=
  [0x33,0x60,11,0x57,0x60,9,0x60,19,0x56,0x5b,0,0x5b,0x60,17,0x60,19,0x56,0x5b,0x36,0x5b,0x56]
#guard !Graph.check Graph.plain twoReturns 4 0
#guard !Graph.check Graph.plain ((twoReturns.set 18 0).set 10 0x36) 4 0
#guard Graph.check Graph.plain (twoReturns.set 18 0) 4 0

-- Failure to discover a branch or the initial state cannot certify it.
#guard !Graph.validate Graph.plain [0] 4 0 {}
#guard !Graph.validate Graph.plain [0x5b,0] 4 0 (({} : Graph.Table).insert (0,[]))

private def guarded : Bytes := [0x36,0x60,5,0x57,0x36,0x5b,0]
#guard !Graph.check Graph.plain guarded 4 0
#guard !Graph.check Nonempty.target guarded 0 0
#guard Graph.check Nonempty.target guarded 4 0
#guard !Graph.check Nonempty.target (guarded.set 2 4) 4 0
#guard !Graph.check Nonempty.target (guarded.set 3 0x56) 4 0
#guard !Graph.check Nonempty.target (guarded.set 4 0x60) 4 0

example : Body guarded 4 0 :=
  Graph.checked (jump := Nonempty.target) Nonempty.transport (by native_decide)

-- Predicates shared by the named entries and an empty-input fallback.
-- Nonempty input makes SIZE ISZERO a known zero, including at a data load.
private def predicate (ops : Bytes) : Bytes := [0x33,0x36,0x15] ++ ops ++ [0]
#guard Graph.check Nonempty.target (predicate [0x17]) 4 0
#guard Graph.check Nonempty.target (predicate [0x15,0x16]) 4 0
#guard Graph.check Nonempty.target (predicate [0x16]) 4 0
#guard !Graph.check Nonempty.target (predicate [0x17]) 0 0
#guard !Graph.check Nonempty.target (predicate [0x36]) 4 0
#guard !Graph.check Nonempty.target ((predicate [0x17]).set 2 0x19) 4 0
#guard Graph.check Nonempty.target (predicate [0x35]) 32 0
#guard !Graph.check Nonempty.target (predicate [0x35]) 31 0

-- Keep a return address below both forms of presence test.
private def combined : Bytes :=
  [0x60,11,0x36,0x60,6,0x57,0x5b,0x36,0x15,0x50,0x56,0x5b,0]
#guard Graph.check Nonempty.target combined 1 0
#guard !Graph.check Nonempty.target (combined.set 12 0x36) 1 0

-- Kernel certificates must reject incomplete plans, incorrect argument
-- widths and the substitution of one caller's saved stack for another.
example : Body (readLoop 4) 36 0 :=
  Blocks.checked (jump := Graph.plain) (rows := [(0,[])]) Graph.plain_sound (by decide +kernel)

example : Body guarded 4 0 :=
  Blocks.checked (jump := Nonempty.target) (rows := [(0,[]), (5,[])])
    Nonempty.transport (by decide +kernel)

example : Blocks.valid (readLoop 4) Graph.plain 35 0 [(0,[])] = false := by decide +kernel
example : Blocks.valid guarded Nonempty.target 0 0 [(0,[]), (5,[])] = false := by decide +kernel
example : Blocks.valid guarded Nonempty.target 4 0 [(0,[])] = false := by decide +kernel
example : Blocks.valid [0x33,0x56] Graph.plain 4 0 [(0,[])] = false := by decide +kernel

private def goodReturns := twoReturns.set 18 0
private def sites : Blocks.Rows := [(0,[]), (9,[]), (11,[]), (17,[]), (19,[some 9]), (19,[some 17])]
example : Blocks.valid goodReturns Graph.plain 4 0 sites = true := by decide +kernel
example : Blocks.valid goodReturns Graph.plain 4 0 (sites.take 5) = false := by decide +kernel
example : Blocks.valid twoReturns Graph.plain 4 0 sites = false := by decide +kernel
example : Blocks.valid goodReturns Graph.plain 4 0 sites.tail = false := by decide +kernel

end Hence.Tests.TailGraph
