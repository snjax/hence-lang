import FormalEVM.Flash.Tail
import FormalEVM.DSL.FlashSource
import FormalEVM.Flash.ClientSpec

namespace FormalEVM.DSL.FlashSource.Test
open Examples

private def source := include_str "../examples/flash/FullFlash.fem"
private def read (s : String) (sites := [256,30,20]) :=
  (parse (s.toUTF8.data.toList.map UInt8.toNat) sites).toOption

private def fixture : Project :=
  ⟨⟨0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266,0,5005,4000,7,[0,4001,3000,1999,1998,1,2]⟩,
    Flash,FlashClient,[⟨"repay","flash"⟩]⟩
private def matchesFixture (s : String) := read s == some fixture

#guard matchesFixture source
#guard matchesFixture (source.replace "fee =" "fee   =")
#guard matchesFixture (source.replace "premium" "premiumAmount")
#guard matchesFixture (source.replace "amount / 1000" "(amount / 1000)")
#guard (read source [256,30,30]).isNone
#guard (read source [256,30,8]).isNone
#guard (read (source ++ "#eval 4")).isNone
#guard (read (source ++ "end")).isNone
#guard Callback.valid Flash.windows Flash
#guard !Callback.valid [] Flash
#guard (read ((source.replace "flash.repay" "settle.repay").replace "during flash" "during settle")).isSome
#guard (read (source.replace "during flash" "")).isNone
#guard (read (source.replace "during flash" "during flash views allowed")).isNone
#guard (read (source.replace "during flash" "callback [repay, loan] during flash")).isNone
#guard (read (source.replace "during flash" "during flash require call borrower.onFlash(amount, fee) during flash")).isNone
#guard (read (source.replace "callback flash.repay" "external repay")).isNone
#guard (read (source.replace "callback flash.repay" "callback flash.feesPaid")).isNone
#guard (read (source.replace "lender, amount)" "lender, fees)")).isNone
#guard (read (source.replace "lender, amount)" "lender, amount + fees)")).isNone
#guard (read (source.replace "require call asset.transferFrom" "require fees > 0 require call asset.transferFrom")).isNone
#guard (read (source.replace "require call asset.transferFrom" "fees += amount require call asset.transferFrom")).isNone
#guard (read (source.replace "return true" "return fees == 0")).isNone
#guard (read (source.replace "call borrower" "call lender")).isNone
#guard (read (source.replace "certified Token" "assuming Token")).isNone
#guard (read (source.replace "certified Flash" "Flash")).isNone
#guard (read (source.replace "let cash:" "let fees:")).isNone
#guard (read (source.replace "amounts =" "amounts = [] amounts =")).isNone
#guard (read (source.replace "pool = 4000" "pool = 1000000000000000000000000")).isNone
#guard (read (source.replace "5005" (toString (2^256)))).isNone
#guard (read (source.replace "nonce = 0" ("nonce = " ++ toString (2^64 - 2)))).isNone
#guard (read (source.replace "flash.repay" "other.repay")).isNone
#guard !matchesFixture (source.replace "during flash" "during repay")
#guard !matchesFixture (source.replace "msg.sender == lender" "msg.sender != lender")
#guard !matchesFixture (source.replace "require call lender.repay(amount)" "")
#guard !matchesFixture (source.replace "asset.transfer(borrower" "asset.transfer(lender")
#guard !matchesFixture (source.replace "onFlash(amount, fee)" "onFlash(fee, amount)")
#guard !matchesFixture (source.replace "Underpaid(received" "Underpaid(cash")
#guard !matchesFixture (source.replace "received >=" "received >")
#guard !matchesFixture (source.replace "fees +=" "fees =")
#guard !matchesFixture (source.replace "indexed address" "address")
#guard !matchesFixture (source.replace "/ 1000" "/ 1001")
#guard !matchesFixture (source.replace "5005" "5004")

end FormalEVM.DSL.FlashSource.Test

namespace FormalEVM.DSL.FlashSource.SyntaxTest
open scoped FormalEVM.DSL.Syntax FormalEVM.DSL.CallbackSyntax

/-- error: expected phase.method -/
#guard_msgs in
phased contract Unscoped {
  callback repay(amount: Nat) { return true }
}

/-- error: duplicate callback or phase -/
#guard_msgs in
phased contract Duplicate {
  callback flash.repay(amount: Nat) { return true }
  callback flash.loan(amount: Nat) { return true }
}

/-- error: unused callback declaration -/
#guard_msgs in
phased contract Unused {
  callback flash.repay(amount: Nat) { return true }
}

/-- error: no callback declared for this phase -/
#guard_msgs in
phased contract Unknown {
  callback flash.repay(amount: Nat) { return true }
  external loan(amount: Nat) {
    require call borrower.onFlash(amount) during missing
    return true
  }
}

/-- error: phase already opened -/
#guard_msgs in
phased contract Repeated {
  callback flash.repay(amount: Nat) { return true }
  external loan(amount: Nat) {
    require call borrower.onFlash(amount) during flash
    require call borrower.onFlash(amount) during flash
    return true
  }
}

end FormalEVM.DSL.FlashSource.SyntaxTest

namespace FormalEVM.Flash
example : TailIndependent code := tails
#guard !EVM.TailCheck.cyclic code 67 (cut .loan) 450 (body .loan).pc []
#guard !EVM.TailCheck.cyclic code 35 (cut .repay) 450 (body .repay).pc []
end FormalEVM.Flash
