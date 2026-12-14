import ir.Ops
namespace IR
open AMM
open Dispatch (M)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def Op.steps : Op → Nat
  | .plus | .minus => 7
  | .times => 17
  | .div => 6

def finish (k : Stack → AMM.Result) : Option Stack → AMM.Result
  | some ys => k ys
  | none => .revert

-- Four extra steps suffice for the error block. Every theorem quantifies
-- over arbitrary remaining fuel, continuation bytes and machine context.
def Refines (p : Frame → Nat → Step) (a : List Atom) (steps : Nat) (xs : Stack)
    (out : Option Stack) : Prop :=
  ∀ (e : Frame) (m s : Store) (log : List Log) (tail : List Nat) (fuel : Nat),
  p e (fuel+4+steps) (emit a ++ tail) xs m s log =
    finish (fun ys => p e (fuel+4) tail ys m s log) out

theorem thenBlock {p a b n k xs r} {f : Block} (ha : Refines p a n xs r)
    (hb : ∀ ys, r = some ys → Refines p b k ys (f ys)) :
    Refines p (a ++ b) (n+k) xs (r.bind f) := by
  intro e m s log tail fuel
  have first := ha e m s log (emit b ++ tail) (fuel+k)
  rewrite [emit_append,List.append_assoc]
  have eq : fuel+4+(n+k) = fuel+k+4+n := by omega
  rewrite [eq]
  refine first.trans ?_
  cases r with
  | none => rfl
  | some ys =>
    have last := hb ys rfl e m s log tail fuel
    have eq' : fuel+k+4 = fuel+4+k := by omega
    rewrite [eq']
    exact last

def failAt (p : Program) (hi lo : Nat) :=
  Dispatch.fetch p.blocks (word [hi,lo]) = [91,95,95,253]

def raw (op : Op) (x y : Nat) (k : Nat → AMM.Result) :=
  match op with
  | .plus => Newton.plus x y k
  | .minus => Newton.minus x y k
  | .times => Newton.times x y k
  | .div => Newton.divide x y k

theorem errorEdge {p : Program} {h l : Nat} (err : failAt p h l)
    (e : Frame) (m s : Store) (logs : List Log) (st : Stack) (n : Nat) :
    run p e (n+4) (Dispatch.fetch p.blocks (word [h,l])) st m s logs = .revert := by
  rw [err]
  rfl

theorem checked {p h l} (err : failAt p h l) (op : Op) (x y : Nat) (rest : Stack)
    (hx : x < M) (hy : y < M) :
    Refines (run p) [.checked op h l] op.steps (y::x::rest) ((op.calc x y).map (·::rest)) := by
  intro e m s logs tail fuel
  let ret := fun v => run p e (fuel+4) tail (v::rest) m s logs
  refine Eq.trans (b := raw op x y ret) ?_ ?_
  · cases op
    · unfold raw Newton.plus reject
      rw [← errorEdge err e m s logs (add x y::rest) fuel]
      rfl
    · unfold raw Newton.minus reject
      rw [← errorEdge err e m s logs (y::x::rest) (fuel+2)]
      rfl
    · unfold raw Newton.times reject
      rw [← errorEdge err e m s logs (mul x y::y::x::rest) (fuel+3)]
      rfl
    · unfold raw Newton.divide reject
      rw [← errorEdge err e m s logs (y::x::rest) (fuel+2)]
      rfl
  · cases op <;> simp only [raw,Op.calc,Newton.checkedPlus x y _ hx hy,
      Newton.checkedMinus x y _ hx,Newton.checkedTimes,Newton.checkedDiv] <;>
      split <;> rfl

theorem goto (p : Program) (e : Frame) (m s : Store) (logs : List Log) (xs : Stack)
    (tail : List Nat) (n h l : Nat) :
    run p e (n+2) ((Atom.goto h l).bytes ++ tail) xs m s logs =
    run p e n (Dispatch.fetch p.blocks (word [h,l])) xs m s logs := by rfl

theorem whenTrue (p : Program) (e : Frame) (m s : Store) (logs : List Log) (xs : Stack)
    (tail : List Nat) (n h l c : Nat) :
    run p e (n+2) ((Atom.whenTrue h l).bytes ++ tail) (c::xs) m s logs =
    if c = 0 then run p e n tail xs m s logs
    else run p e n (Dispatch.fetch p.blocks (word [h,l])) xs m s logs := by rfl
end IR
