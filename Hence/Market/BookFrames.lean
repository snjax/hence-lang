import Hence.Market.Participants
import Hence.World.CodeSuffix

/-! Cover the last request of a history without requiring its final ledger.
    The input predicate uses storage owners, just like the two footprints
    in Book.covers. Payment and plan membership are checked separately. -/
namespace Hence.Market.Replay.Book
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay AddressBook
attribute [local irreducible] run

def frameKeys (who : List Nat) (roots : List Bundle.Item) (tokens : List Address) : Frame → Bool :=
  let sites := Bundle.sites roots
  let ps := pairs who
  let ks := cells who
  fun f => (!sites.contains f.owner || pairsIn ps f) &&
    (!tokens.contains f.owner || (TokenPeers.boundary f).message.touched.all ks.contains)

def checkFrames (who : List Nat) (roots : List Bundle.Item) (tokens : List Address)
    (fuel : Nat) (j : State) (i : Request) : Bool :=
  Coverage.Suffix.checkFrames (frameKeys who roots tokens) fuel (i.credit j) i.frame

variable {who : List Nat} {roots : List Bundle.Item} {tokens : List Address}

theorem frameKeys.covers {q : RecordedCall}
    (root : frameKeys who roots tokens q.frame = true)
    (children : q.receipt.observed.all (fun b => frameKeys who roots tokens b.frame) = true) :
    covers who roots tokens [q] = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro d hd
    apply List.all_eq_true.mpr
    intro f hf
    simp only [ServiceRoots.Checks.footprint, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_filter, List.mem_cons, List.mem_map] at hf
    have here : f.owner ∈ Bundle.sites roots := List.mem_map.mpr ⟨d,hd,(eq_of_beq hf.2).symm⟩
    have ok : frameKeys who roots tokens f = true := by
      rcases hf.1 with rfl | ⟨b,hb,rfl⟩
      · exact root
      · exact List.all_eq_true.mp children b hb
    simpa only [List.contains_iff_mem.mpr here, Bool.not_true, Bool.false_or] using
      (Bool.and_eq_true_iff.mp ok).1
  · intro x hx
    apply AddressBook.covers.iff.mpr
    intro b hb
    have token {f : Frame} (owner : f.owner = x) (ok : frameKeys who roots tokens f = true) :
        ∀ c ∈ (TokenPeers.boundary f).message.touched, c ∈ cells who := by
      simpa only [owner, List.contains_iff_mem.mpr hx, Bool.not_true, Bool.false_or,
        List.all_eq_true, List.contains_iff_mem] using (Bool.and_eq_true_iff.mp ok).2
    simp only [TokenPeers.calls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_filter, List.mem_map] at hb
    rcases hb with top | ⟨o,⟨ho,own⟩,rfl⟩
    · split at top
      · next own =>
        cases List.mem_singleton.mp top
        exact token (eq_of_beq own) root
      · contradiction
    · exact token (of_decide_eq_true own) (List.all_eq_true.mp children o ho)

theorem checkFrames.covers {j : State} {i : Request} {o : Outcome} {fuel : Nat}
    (ok : checkFrames who roots tokens fuel j i = true)
    (ran : driveJournal j [i] = some ([i.record j o],i.settle j o)) :
    covers who roots tokens [i.record j o] = true := by
  obtain ⟨a,hit,root,children⟩ := Coverage.Suffix.frames ok
  rw [driveJournal] at ran
  split at ran
  · contradiction
  simp only [hit, bind, Option.bind, driveJournal, pure, Pure.pure] at ran
  have equal : [i.record j a] = [i.record j o] := congrArg Prod.fst (Option.some.inj ran)
  rw [← equal]
  exact frameKeys.covers root children

end Hence.Market.Replay.Book
