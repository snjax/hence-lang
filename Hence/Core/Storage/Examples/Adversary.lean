import Hence.Core.Storage.Run
import Hence.Core.Storage.Examples.Layouts

/-! The probability theorem on both layouts, with no bytecode involved.

An adversary hashes at will and picks every write after seeing all previous
answers. The storage hashes the preimage of each written cell itself. The
physical storage then differs from the logical one only with the stated
probability. A second check runs KECCAK256 under a hash other than keccak. -/
namespace Hence.Core.Storage.Examples
open EVM (Bytes Hash modulus)

abbrev Write (L : Layout) := {w : Cell × Nat // L.Valid w.1}

/-- Hashes what leads to a cell. -/
def along (slotFirst : Bool) : Nat → List (Bytes × Nat) → Game Unit
  | _, [] => .done ()
  | here, (key,far)::ls => .ask (joined slotFirst here key) fun h => along slotFirst ((h + far) % modulus) ls

def way (L : Layout) (c : Cell) : Game Unit := match L.entries[c.entry]? with
  | some (.hashed tag widths _) => .ask (EVM.write L.tagBytes tag ++ encode c.keys widths) fun _ => .done ()
  | some (.chain first rest) => along L.slotFirst (first.far c.keys) (links rest (c.keys.drop first.dims.length))
  | _ => .done ()

theorem way_asked (H : Hash) (L : Layout) (c : Cell) : (way L c).asked H = L.preimages c := by
  have one (f : Bool) (n : Nat) (ls : List (Bytes × Nat)) : (along f n ls).asked H = hashes f n ls := by
    induction ls generalizing n with
    | nil => rfl
    | cons x ls ih => exact congrArg (_ :: ·) (ih _)
  unfold way Layout.preimages
  cases L.entries[c.entry]? with
  | none => rfl
  | some e => cases e <;> first | rfl | exact one _ _ _

def writes (L : Layout) (A : List (Write L) → Game (Option (Write L))) :
    Nat → List (Write L) → Game (List (Write L))
  | 0, past => .done past
  | n+1, past => (A past).bind fun
    | none => .done past
    | some w => (way L w.1.1).bind fun _ => writes L A n (w::past)

def physical [H : Hash] (L : Layout) (ws : List (Cell × Nat)) : Nat → Nat :=
  ws.foldr (fun w s => fun x => if x = L.slot w.1 then w.2 else s x) fun _ => 0

def logical (ws : List (Cell × Nat)) : Cell → Nat :=
  ws.foldr (fun w s => update s w.1 w.2) fun _ => 0

private theorem writes_asked (H : Hash) (L : Layout) (A) (n : Nat) (past : List (Write L))
    (known : List Bytes) (before : ∀ w ∈ past, L.Asked known w.1.1) :
    ∀ w ∈ (writes L A n past).eval H, L.Asked (known ++ (writes L A n past).asked H) w.1.1 := by
  induction n generalizing past known with
  | zero => exact fun w hw => (before w hw).mono fun p hp => List.mem_append_left _ hp
  | succ n ih =>
    rw [writes,Game.eval_bind,Game.asked_bind]
    have grown : ∀ w ∈ past, L.Asked (known ++ (A past).asked H) w.1.1 := fun w hw =>
      (before w hw).mono fun p hp => List.mem_append_left _ hp
    cases (A past).eval H with
    | none => simpa only [Game.eval,Game.asked,List.append_nil] using grown
    | some w =>
      simp only [Game.eval_bind,Game.asked_bind,way_asked]
      have := ih (w::past) (known ++ (A past).asked H ++ @Layout.preimages H L w.1.1) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact fun p hp => List.mem_append_right _ (List.mem_append_right _ hp)
        · exact (grown x hx).mono fun r hr => List.mem_append_left _ hr
      simpa only [List.append_assoc] using this

/-- Every adversary with at most `q` hashes in total, its own and those of the
    storage, breaks the representation with at most this probability. -/
def Bounded (L : Layout) : Prop :=
  ∀ (A : List (Write L) → Game (Option (Write L))) (n q : Nat),
    (∀ H, ((writes L A n []).asked H).length ≤ q) →
    ∀ (domain : List Bytes), domain.Nodup → (∀ H, ∀ p ∈ (writes L A n []).asked H, p ∈ domain) →
    ∀ H, Pr domain H (fun K => ¬ Represents (H := K) L ((writes L A n []).asked K)
        (physical (H := K) L (((writes L A n []).eval K).map (·.1)))
        (logical (((writes L A n []).eval K).map (·.1)))) ≤
      ((L.risk.cost q : Nat) : Rat) / (2^256 : Nat)

theorem bounded {L : Layout} (wf : L.WellFormed) (plain : L.named = []) : Bounded L := by
  intro A n q budget domain nodup cover H
  refine storage_sound L.risk plain (writes L A n []) q budget (fun K => Represents (H := K) L _ _ _)
    ?_ nodup cover H
  intro K safe
  refine Represents.empty.writes wf safe _ fun x hx => ?_
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact ⟨w.2,by simpa using writes_asked K L A n [] [] (by simp) w hw⟩

theorem token_bound : Bounded token := bounded (by decide) rfl
theorem orders_bound : Bounded orders := bounded (by decide) rfl
theorem solidity_bound : Bounded solidity := bounded (by decide) rfl
theorem vyper_bound : Bounded vyper := bounded (by decide) rfl

/-- At `2^64` hashes the numbers are below `2^-128` and `2^-126` for our layouts and below `2^-126` for the one of Vyper. The
    list in the one of Solidity may have `2^64` records, which gives only `2^-62`. -/
example : token.risk.cost (2^64) * 2^128 ≤ 2^256 ∧ orders.risk.cost (2^64) * 2^126 ≤ 2^256 ∧
    vyper.risk.cost (2^64) * 2^126 ≤ 2^256 ∧ solidity.risk.cost (2^64) * 2^62 ≤ 2^256 := by decide

/-- PUSH1 32, PUSH1 0, KECCAK256, PUSH1 0, MSTORE, PUSH1 32, PUSH1 0, RETURN. -/
def hashWord : Bytes := [0x60,32,0x60,0,0x20,0x60,0,0x52,0x60,32,0x60,0,0xf3]

private def returned (r : EVM.Storage.Outcome) : Option Bytes :=
  match r.1 with
  | .done false data _ => some data
  | _ => none

example : returned (EVM.Storage.run (H := answer 7) hashWord ⟨[],0⟩ {} 100 {}) =
    some (EVM.write 32 7) := by decide +kernel
example : returned (EVM.Storage.run hashWord ⟨[],0⟩ {} 100 {}) =
    some (EVM.write 32 (EVM.keccak (List.replicate 32 0))) := by decide +kernel

end Hence.Core.Storage.Examples
