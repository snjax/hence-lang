import FormalEVM.World.Calls

namespace FormalEVM.Flash
open World

/-- A deployment parameter for the client proofs. The runtime bytes contain
    the lender address and the token address, but no borrower constant. -/
class ClientSite where
  account : Address
  ordinary : Calls.precompile account = false
  nonzero : account.val ≠ 0
  distinct : account.val ≠ 256
  token : account.val ≠ 30

/-- Compatibility profile used only when no local site is supplied. -/
instance (priority := low) defaultClient : ClientSite :=
  ⟨20,by decide,by decide,by decide,by decide⟩

abbrev borrowerSite [s : ClientSite] := s.account
abbrev borrowerId [ClientSite] := borrowerSite.val

variable [s : ClientSite]
theorem borrowerNative : Calls.precompile borrowerSite = false := s.ordinary
theorem borrowerBound : borrowerId < 2^160 := borrowerSite.isLt
theorem borrowerNZ : borrowerId ≠ 0 := s.nonzero
theorem borrowerDistinct : borrowerId ≠ 256 := s.distinct
theorem poolDistinct : 256 ≠ borrowerId := Ne.symm s.distinct
theorem borrowerIndependent : borrowerId ≠ 30 := s.token

end FormalEVM.Flash
