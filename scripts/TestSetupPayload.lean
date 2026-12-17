import FormalEVM.IR.Auto.SetupPayload
import FormalEVM.Market.Code

namespace TestSetupPayload
open FormalEVM.EVM FormalEVM.IR.Auto.SetupPayload

private def sig : Nat := 0x66d38203
private def boot (off : Nat) : Bytes := List.replicate off 7 ++ write 4 sig ++ List.replicate 32 0xaa
private def store (dst src : Bytes) : Bytes :=
  [0x81] ++ dst ++ [0x52,0x5f,0x5f,0x60,36] ++ src ++ [0x5f,0x85,0x5a,0xf1]

private def literal : Bytes := [0x63,0x66,0xd3,0x82,3,0x5f,0x52] ++ store [0x60,32] [0x60,28]
private def zero : Bytes := store [0x60,4] [0x5f]
private def one : Bytes := store [0x60,5] [0x60,1]
private def mixed : Bytes := store [0x61,1,0] [0x60,252]
private def wide : Bytes := store [0x61,1,4] [0x61,1,0]

-- Path and memory facts are available for arbitrary address, key and input.
#check path (code := literal) (pc := 0) (sig := sig) (boot := [0]) (by decide)
#check input (code := one) (pc := 0) (sig := sig) (boot := boot 1) (by decide)

private def exercise (ops template : Bytes) (off gas : Nat) : Bool :=
  let code := [0x3b,0x15,0x60,0,0x57] ++ ops
  let key := 2^160 - 1
  let f := frame code 5 template sig 37 key
  checked code 5 template sig && fee code 5 template sig == gas &&
    f.pc + 2 == code.length && f.stack == [37,0,off,36,0,0,37,key] &&
    slice f.memory off 36 == FormalEVM.DSL.AtomicFactory.setupData .market key

-- The literal version may need a second word of memory, the aliased version
-- uses the whole preloaded region. PUSH widths can differ on either side.
#guard exercise literal [0] 28 35
#guard exercise literal (boot 100) 28 32
#guard exercise zero (boot 0) 0 23
#guard exercise one (boot 1) 1 24
#guard exercise mixed (boot 252) 252 24
#guard exercise wide (boot 256) 256 24

-- Both emitted sequences with the actual Market constructor image.
private def compact : Bytes := store [0x61,2,0x1e] [0x61,2,0x1a]
#guard exercise literal FormalEVM.Market.init 28 32
#guard exercise compact FormalEVM.Market.init 538 24
#guard !checked compact 0 (FormalEVM.Market.init.set 538 0) sig

-- A different ABI name can have a selector with a leading zero byte.
#guard checked ([0x62,0xd3,0x82,3,0x5f,0x52] ++ literal.drop 7) 0 [0] 0xd38203
#guard !checked literal 0 [0] (sig + 2^32)
#guard !checked (literal.set 2 0xd4) 0 [0] sig
#guard !checked (literal.set 7 0x80) 0 [0] sig
#guard !checked one 0 ((boot 1).set 4 4) sig
#guard !checked zero 0 [0x66,0xd3,0x82] sig
#guard !checked (one.set 2 3) 0 (boot 1) sig
#guard !checked (one.set 7 35) 0 (boot 1) sig
#guard !checked (one.set 9 2) 0 (boot 1) sig
#guard !checked (one.set 10 0x34) 0 (boot 1) sig
#guard !checked (one.set 11 0x86) 0 (boot 1) sig
#guard !checked (one.set 12 0x5f) 0 (boot 1) sig
#guard !checked (one.set 13 0xf4) 0 (boot 1) sig
#guard !checked wide.dropLast 0 (boot 256) sig

end TestSetupPayload
