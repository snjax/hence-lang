import FormalEVM.Proof.Inventory.Compile
import FormalEVM.Proof.Inventory.Short
import FormalEVM.Proof.Inventory.Complement.Boot
import FormalEVM.Proof.Inventory.Complement.Handler

/- Independent opcode fixtures. A body starts just after successful routing.
   Its rollback destination is checked separately by the router. -/
open FormalEVM FormalEVM.EVM FormalEVM.Proof.Inventory
open FormalEVM.DSL.Inventory (Scheme Entry)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def readA : Entry := ⟨"getA",.read "a"⟩
private def readB : Entry := ⟨"getB",.read "b"⟩
private def moveAB : Entry := ⟨"toB",.move "a" "b"⟩
private def moveBA : Entry := ⟨"toA",.move "b" "a"⟩
private def pair (a b : Nat) : Scheme :=
  ⟨"Supply",["a","b"],[("a",a),("b",b)],[readA,readB,moveAB,moveBA]⟩

private def readTail : Bytes := [0x5f,0x52,0x60,32,0x5f,0xf3]
private def oneWord (d : Scheme) (projection : Bytes) : Bool :=
  let check := Complement.body d "a"
  let projected := [0x5f,0x54] ++ projection ++ readTail
  let debit := [0x60,4,0x35,0x5f,0x54,0x81,0x81]
  let guard := [0x10,0x60,37,0x57]
  let release := debit ++ guard ++ [3,0x5f,0x55,0]
  let acquire := debit ++ projection ++ guard ++ [1,0x5f,0x55,0]
  decide d.Valid && decide (Complement.Pair d "a") &&
  check ([0x5f,0x54] ++ readTail) 0 37 readA && check projected 0 37 readB &&
  check release 0 37 moveAB && check acquire 0 37 moveBA &&
  Complement.body d "b" acquire 0 37 moveAB && Complement.body d "b" release 0 37 moveBA &&
  !check acquire 0 38 moveBA && !check acquire 0 37 moveAB &&
  !check (release.set 11 1) 0 37 moveAB &&
  !check (acquire.set (acquire.length-4) 3) 0 37 moveBA &&
  !check (projected.set 2 0) 0 37 readB &&
  !check (acquire.set 7 0) 0 37 moveBA

-- The literal represents the logical total, regardless of the chosen balance.
example : oneWord (pair 255 1) [0x61,1,0,3] = true := by decide +kernel
#guard oneWord (pair 0 0) [0x5f,3]
#guard oneWord (pair 100 0) [0x60,100,3]
#guard oneWord (pair 0 255) [0x60,255,3]
#guard oneWord (pair (10^24-4) 4) [0x69,0xd3,0xc2,0x1b,0xce,0xcc,0xed,0xa1,0,0,0,3]
#guard oneWord (pair (2^256-2) 1) ([0x7f] ++ List.replicate 32 255 ++ [3])
#guard !oneWord (pair 255 1) [0x60,255,3]
#guard ¬ (pair (2^256-1) 1).Valid
#guard ¬ Complement.Pair (pair 100 0) "outside"

-- Keep the zero field. No constructor SSTORE may materialize the omitted one.
private def emptyBoot : Bytes :=
  [0x34,0x15,0x60,8,0x57,0x5f,0x5f,0xfd,0x5b,0x60,1,0x80,0x60,18,0x5f,0x39,0x5f,0xf3,0]
private def nonzeroBoot : Bytes :=
  [0x34,0x15,0x60,8,0x57,0x5f,0x5f,0xfd,0x5b,0x60,100,0x5f,0x55,
   0x60,1,0x80,0x60,22,0x5f,0x39,0x5f,0xf3,0]
example : Complement.checked (pair 100 0) "b" emptyBoot [0] = true := by decide +kernel
example : Complement.checked (pair 100 0) "a" nonzeroBoot [0] = true := by decide +kernel
#guard !Complement.checked (pair 100 0) "a" emptyBoot [0]
#guard !Complement.checked (pair 100 0) "b" nonzeroBoot [0]
#guard !Complement.checked (pair 100 0) "a" (nonzeroBoot ++ [1]) [0]

private def triple := {pair 60 40 with slots := ["a","b","unused"]}
private def slots (x : String) : Nat := if x = "a" then 0 else if x = "b" then 255 else 7
#guard triple.Valid
#guard Layout triple slots
#guard ¬ Layout triple (fun _ => 0)
#guard ¬ Layout triple (fun x => if x = "a" then 256 else slots x)
#guard ¬ Complement.Pair triple "a"

private def transfer (src dst branch : Bytes) : Bytes :=
  [0x60,4,0x35] ++ src ++ [0x54,0x81,0x81,0x10] ++ branch ++
  [0x57,0x81,0x90,3] ++ src ++ [0x55] ++ dst ++ [0x54,1] ++ dst ++ [0x55,0]

private def directTests (zero : Bytes) : Bool :=
  let high := [0x60,255]
  let ab := transfer zero high [0x60,37]
  let ba := transfer high zero [0x60,37]
  let check := Short.body slots
  check (zero ++ [0x54] ++ readTail) 0 37 readA &&
  check (high ++ [0x54] ++ readTail) 0 37 readB &&
  check ab 0 37 moveAB && check ba 0 37 moveBA &&
  !check ab 0 38 moveAB && !check ab 0 37 moveBA &&
  !check (ab.set (ab.length-3) 0) 0 37 moveAB &&
  !check (ba.set 2 0) 0 37 moveBA && !check (ba.set 4 0) 0 37 moveBA &&
  !check (ab.set (ab.length-2) 0) 0 37 moveAB && !body slots ab 0 37 moveAB

example : directTests [0x5f] = true := by decide +kernel
example : directTests [0x60,0] = true := by decide +kernel
private def wide := transfer [0x60,0] [0x60,255] [0x61,1,0]
example : body slots wide 0 256 moveAB = true := by decide +kernel
#guard !Short.body slots wide 0 256 moveAB
#guard !body slots wide 0 0 moveAB
