import amm.Binding

-- The cut point is directly after the first TSTORE. Only slot zero is used.
-- The transient state belongs to the contract across all its nested calls.
namespace AMM.Guard
open Dispatch (flag)
open ABI.Pool
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
def entries : Dispatch.Image := blocksFrom "dispatch/curve.runtime.hex"
  "3868:27 8558:51 10713:27 11621:27 16027:39 3890:5 8604:5 10735:5 11643:5 16061:5"

inductive Exit where
  | next (pc lock : Nat) (stack : List Nat)
  | revert
  | fault
  | unsupported

def run (static : Bool) (lock : Nat) : Nat → Nat → List Nat → List Nat → Exit
  | 0, _, _, _ => .unsupported
  | n+1, pc, bytes, st =>
    match bytes, st with
    | 95::r, s => run static lock n (pc+1) r (0::s)
    | 96::x::r, s => run static lock n (pc+2) r (x::s)
    | 97::x::y::r, s => run static lock n (pc+3) r ((x*256+y)::s)
    | 128::r, x::s => run static lock n (pc+1) r (x::x::s)
    | 21::r, x::s => run static lock n (pc+1) r (flag (x = 0)::s)
    | 87::r, dst::x::s =>
      if x = 0 then run static lock n (pc+1) r s
      else run static lock n dst (Dispatch.fetch entries dst) s
    | 91::r, s => run static lock n (pc+1) r s
    | 92::r, 0::s => run static lock n (pc+1) r (lock::s)
    | [93], 0::v::s => if static then .fault else .next (pc+1) v s
    | 253::_, 0::0::_ => .revert
    | _, _ => .unsupported

def atEntry (a : ABI.Entry) (static : Bool) (lock sig : Nat) :=
  match Pool.methods.find? (fun i => i.1.1.signature == a.signature) with
  | some (_,k) =>
    run static lock 15 k.body ((Dispatch.fetch entries k.guardPC).drop (k.body-k.guardPC)) [sig]
  | none => .unsupported

def guarded := [add_liquidity,exchange,remove_liquidity,remove_liquidity_imbalance,remove_liquidity_one_coin]

theorem lockStep (a : ABI.Entry) (ha : a ∈ guarded) (static : Bool) (lock sig : Nat) :
    ∃ pc, atEntry a static lock sig =
      if lock = 0 then (if static then .fault else .next pc 1 [sig]) else .revert := by
  simp only [guarded,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · refine ⟨3895,?_⟩
    change (if flag (lock = 0) = 0 then Exit.revert else if static then .fault else .next 3895 1 [sig]) = _
    simp [flag]
  · refine ⟨8609,?_⟩
    change (if flag (lock = 0) = 0 then Exit.revert else if static then .fault else .next 8609 1 [sig]) = _
    simp [flag]
  · refine ⟨10740,?_⟩
    change (if flag (lock = 0) = 0 then Exit.revert else if static then .fault else .next 10740 1 [sig]) = _
    simp [flag]
  · refine ⟨11648,?_⟩
    change (if flag (lock = 0) = 0 then Exit.revert else if static then .fault else .next 11648 1 [sig]) = _
    simp [flag]
  · refine ⟨16066,?_⟩
    change (if flag (lock = 0) = 0 then Exit.revert else if static then .fault else .next 16066 1 [sig]) = _
    simp [flag]

theorem nested (a : ABI.Entry) (ha : a ∈ guarded) (static : Bool) (sig : Nat) :
    atEntry a static 1 sig = .revert := by
  obtain ⟨_,eq⟩ := lockStep a ha static 1 sig
  exact eq
#print axioms lockStep
#print axioms nested
end AMM.Guard
