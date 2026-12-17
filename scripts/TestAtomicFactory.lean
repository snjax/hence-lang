import FormalEVM.DSL.AtomicFactory

namespace TestAtomicFactory
open FormalEVM DSL.AtomicFactory

-- Independent wire vectors for the linked Market. Only the test contains literals.
private def packet (tag token : Nat) := EVM.write 4 tag ++ EVM.write 32 token
private def get := packet 0x06f2bf62
private def create := packet 0x1648f38e
private def setup := packet 0x66d38203

#guard valid .market
#guard decode market (get 0) 0 == some (.lookup 0)
#guard decode market (create 0) 0 == some (.create 0)
#guard decode market (get (2^160-1) ++ [0xff]) 0 == some (.lookup (2^160-1))
#guard decode market (create 23 ++ [1, 2]) 0 == some (.create 23)
#guard decode market (create (2^160)) 0 == none
#guard decode market (get (2^160+1)) 0 == none
#guard decode market (create 23) 1 == none
#guard decode market (get 23) 1 == none
#guard decode market (setup 23) 0 == none
#guard decode market (packet 0 23) 0 == none
#guard (List.range 36).all fun n => (decode market ((create 256).take n) 0).isNone

-- Equal Keccak prefixes despite different method names.
private def collision : Config := ⟨"test24846", "test63680", "setup"⟩
#guard selector collision.lookupABI == 0xca3b9186
#guard selector collision.createABI == 0xca3b9186
#guard !valid collision && (decode collision (packet 0xca3b9186 1) 0).isNone
#guard !valid {market with setup := market.lookup}
#guard !valid {market with create := ""}

private def other : Config := ⟨"pool", "deploy", "init"⟩
#guard valid other && (decode other (get 23) 0).isNone
#guard decode other (packet (EVM.methodID "deploy(address)") 23) 0 == some (.create 23)
#guard plan other initial (.create 23) == some (.deploy (packet (EVM.methodID "init(address)") 23))

private def book : Registry := fun t => if t == 12 then 44 else 0
private def call := Effect.call 77 0 (setup 23) (some [])
private def test := commit market book (.create 23)
#guard plan market initial (.lookup 0) == some (.found 0)
#guard plan market initial (.create 0) == none
#guard plan market book (.create 12) == none
#guard (commit market book (.lookup 12) []).map Prod.snd == some (EVM.write 32 44)
#guard (commit market book (.lookup 12) [call]).isNone
#guard match test [.deployed 77, call] with
  | some (next, data) =>
    data == EVM.write 32 77 && next 23 == 77 && next 12 == 44 && next 24 == 0 &&
    (plan market next (.create 23)).isNone
  | none => false
#guard (test []).isNone && (test [.deployed 77]).isNone && (test [call, .deployed 77]).isNone
#guard (test [.deployed 77, call, call]).isNone
#guard (test [.deployed 78, call]).isNone
#guard (test [.deployed 77, .call 77 1 (setup 23) (some [])]).isNone
#guard (test [.deployed 77, .call 77 0 (setup 24) (some [])]).isNone
#guard (test [.deployed 77, .call 77 0 (setup 23) none]).isNone
#guard (test [.deployed 77, .call 77 0 (setup 23) (some [0])]).isNone
#guard [0, 2^160].all fun a =>
  (test [.deployed a, .call a 0 (setup 23) (some [])]).isNone

#guard match transition market book (create 23 ++ [123]) 0 [.deployed 77, call] with
  | some (next, _) =>
    (transition market next (get 23) 0 []).map Prod.snd == some (EVM.write 32 77) &&
    (transition market next (create 23) 0 [.deployed 77, call]).isNone
  | none => false
#guard (transition market book (create (2^160+23)) 0 [.deployed 77, call]).isNone
#guard (transition other book (packet (EVM.methodID "deploy(address)") 23) 0
  [.deployed 77, call]).isNone

end TestAtomicFactory
