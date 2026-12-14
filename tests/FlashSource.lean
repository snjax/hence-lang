import FormalEVM.DSL.FlashSource
import FormalEVM.Flash.ClientSpec

namespace FormalEVM.DSL.FlashSource.Test
open Examples

private def source := include_str "../examples/flash/FullFlash.fem"
private def read (s : String) (sites := [256,30,20]) :=
  (parse (s.toUTF8.data.toList.map UInt8.toNat) sites).toOption

private def fixture : Project :=
  ⟨⟨0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266,0,5005,4000,7,[0,4001,3000,1999,1998,1,2]⟩,
    Flash,FlashClient,[⟨"repay","flash",true⟩]⟩
private def matchesFixture (s : String) := read s == some fixture

#guard matchesFixture source
#guard matchesFixture (source.replace "fee =" "fee   =")
#guard matchesFixture (source.replace "premium" "premiumAmount")
#guard matchesFixture (source.replace "amount / 1000" "(amount / 1000)")
#guard (read source [256,30,30]).isNone
#guard (read source [256,30,8]).isNone
#guard (read (source ++ "#eval 4")).isNone
#guard (read (source ++ "end")).isNone
#guard (read (source.replace "views blocked" "")).isNone
#guard (read (source.replace "views blocked" "views frozen")).isNone
#guard (read (source.replace "callback [repay]" "callback [repay, loan]")).isNone
#guard (read (source.replace "call borrower" "call lender")).isNone
#guard (read (source.replace "certified Token" "assuming Token")).isNone
#guard (read (source.replace "certified Flash" "Flash")).isNone
#guard (read (source.replace "let cash:" "let fees:")).isNone
#guard (read (source.replace "amounts =" "amounts = [] amounts =")).isNone
#guard (read (source.replace "pool = 4000" "pool = 1000000000000000000000000")).isNone
#guard (read (source.replace "5005" (toString (2^256)))).isNone
#guard (read (source.replace "nonce = 0" ("nonce = " ++ toString (2^64 - 2)))).isNone
#guard !matchesFixture (source.replace "repay] during" "loan] during")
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
