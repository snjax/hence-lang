import FormalEVM.IR.Auto.TokenOrigins

namespace FormalEVM.TestTokenPeers
open World World.Execution IR.Auto IR.Auto.ServiceReplay

-- The index checks every row, including overwritten and repeated ones.
#guard TokenPeers.separate []
#guard TokenPeers.separate [.balance 7,.allowance 7 8,.balance 7]
#guard !TokenPeers.separate [.balance 7,.balance (7+2^256),.balance 7]
#guard !TokenPeers.separate [.allowance 7 8,.allowance 7 (8+2^256)]
#guard SlotIndex.check (fun p : Nat × Nat => (p.1,0)) Prod.snd [(3,10),(4,11)]
#guard !(SlotIndex.check (fun p : Nat × Nat => (p.1,0)) Prod.snd [(3,10),(3,11)])

-- Removing duplicates must preserve every initial-state obligation.
private def rows := [7,7,8,7,8]
#guard (SlotIndex.unique rows).length == 2
#guard SlotIndex.validate id id rows (· + 10) (· + 10)
#guard !SlotIndex.validate id id rows (· + 10) (fun n => if n = 8 then 0 else n + 10)
#guard !SlotIndex.validate (fun _ => 0) id rows (fun _ => 0) (fun _ => 0)
#guard SlotIndex.validate (fun _ => 0) id [7,7] (fun _ => 17) (· + 10)
#guard SlotIndex.validate (fun p : Nat × Nat => (p.1,0)) Prod.snd [(3,10),(4,11),(3,10)]
  (fun slot => slot.1 + 7) Prod.snd

private def caller : Address := 60
private def token : Address := 100
private def accessToken : Bytes :=
  [0x60,0x20,0x5f,0x5f,0x5f,0x5f,0x60,100,0x5a,0xf1,0]
private def world : State :=
  {ledger := {
    state := {current := fun a => if a = token then
      (Token.Creation.installed caller.val token.val (EVM.Deployment.initial token.val [])).current else fun _ => 0}
    code := fun a => if a = token then Token.code else if a = 101 then accessToken else []}}

private def transfer (n : Nat) (keep := true) : Request :=
  {frame := ⟨token,token,caller,0,EVM.write 4 (Token.header .transfer).selector ++
    EVM.write 32 11 ++ EVM.write 32 n,100000,false⟩, keep, opening := some {}}
private def invokePeer : Request := {frame := ⟨101,101,caller,0,[],100000,false⟩, opening := some {}}
private def checked (xs : List Request) (creator := caller) :=
  match driveJournal world xs with
  | none => false
  | some (qs,_) => TokenPeers.deployed creator [token] world qs

#guard checked [transfer 7]
#guard checked [invokePeer]
#guard checked [transfer 7 false,invokePeer,transfer 6]
#guard !checked []
#guard !checked [transfer 1] 61
#guard !checked [{transfer 1 with frame := ⟨token,200,caller,0,[],100000,false⟩}]
#guard !checked [invokePeer] 0

-- The deployed book can be accounted for whether or not coverage was exercised.
private theorem origin : TokenPeers.Origin token caller world :=
  ⟨by decide,by decide,rfl,rfl⟩

example : TokenPeers.Accounted token caller world [] world :=
  TokenPeers.fromOrigin origin (xs := []) rfl (by simp) (by native_decide)

private def valid (xs : List Request) : Bool :=
  match driveJournal world xs with
  | none => false
  | some (qs,_) =>
    (qs.all fun q => q.frame.codeAt == q.frame.owner) &&
      TokenPeers.separate (TokenPeers.cells token caller [] qs)

private theorem accounted {xs} (ok : valid xs = true) :
    ∃ qs k, driveJournal world xs = some (qs,k) ∧ TokenPeers.Accounted token caller world qs k := by
  unfold valid at ok
  split at ok
  · contradiction
  next qs k played =>
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    exact ⟨qs,k,played,TokenPeers.fromOrigin origin played ok.1 (TokenPeers.separate.sound ok.2)⟩

example : ∃ qs k, driveJournal world [transfer 7,invokePeer,transfer 6 false] = some (qs,k) ∧
    TokenPeers.Accounted token caller world qs k := accounted (by native_decide)

private def unrelated : Request := {frame := ⟨200,200,caller,0,[],100000,false⟩, opening := some {}}

#guard !checked [unrelated]
example : ∃ qs k, driveJournal world [unrelated] = some (qs,k) ∧
    TokenPeers.Accounted token caller world qs k := accounted (by native_decide)
#guard !valid [{transfer 1 with frame := ⟨token,200,caller,0,[],100000,false⟩}]

end FormalEVM.TestTokenPeers
