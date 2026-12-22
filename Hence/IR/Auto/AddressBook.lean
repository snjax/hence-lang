import Hence.IR.Auto.TokenPeers

/-! Candidate participants and the full set of balance and allowance cells.
    Consumers check separation and membership independently of discovery. -/
namespace Hence.IR.Auto.AddressBook
open World ServiceReplay

def participants (f : Frame) : List Nat :=
  (TokenPeers.boundary f).message.touched.flatMap fun
    | .balance a => [a]
    | .allowance a b => [a,b]

def pairs (who : List Nat) := who.flatMap fun a => who.map (a,·)

def cells (who : List Nat) := who.map Token.Cell.balance ++
  (pairs who).map (fun (a,b) => Token.Cell.allowance a b)

def covers (who : List Nat) (token : Address) (qs : List RecordedCall) : Bool :=
  let ks := cells who
  (TokenPeers.calls token qs).all fun b => b.message.touched.all ks.contains

theorem covers.iff {who : List Nat} {token : Address} {qs : List RecordedCall} :
    covers who token qs = true ↔
      ∀ b ∈ TokenPeers.calls token qs, ∀ cell ∈ b.message.touched, cell ∈ cells who := by
  simp only [covers,List.all_eq_true,List.contains_iff_mem]

end Hence.IR.Auto.AddressBook
