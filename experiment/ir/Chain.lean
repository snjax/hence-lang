import ir.Bindings

namespace IR
open Dispatch (M)
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

def compile (h l : Nat) : List Op → List Atom := List.map fun op => .checked op h l
def steps (ops : List Op) := (ops.map Op.steps).sum

def eval : List Op → Block
  | [], xs => some xs
  | op::ops, y::x::xs => (op.calc x y).bind fun z => eval ops (z::xs)
  | _, _ => none

theorem wordClosed {x y z : Nat} (op : Op) (hx : x < M)
    (ok : op.calc x y = some z) : z < M := by
  cases op <;> simp only [Op.calc] at ok <;> split at ok <;> cases ok
  all_goals first | assumption | omega | exact (Nat.div_le_self _ _).trans_lt hx

-- No underflow can be classified as a revert. The untouched suffix
-- of the input stack need not contain words used by this block.
theorem chain {p h l} (err : failAt p h l) (ops : List Op) (args rest : Stack)
    (arity : ops.length < args.length) (words : ∀ v ∈ args, v < M) :
    Refines (AMM.run p) (compile h l ops) (steps ops) (args ++ rest)
      (eval ops (args ++ rest)) := by
  induction ops generalizing args with
  | nil => intro e m s log suffix fuel; rfl
  | cons op ops ih =>
    match args with
    | [] | [_] => simp at arity
    | y::x::xs =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at arity
      simp only [List.forall_mem_cons] at words
      have step := checked err op x y (xs ++ rest) words.2.1 words.1
      have later : ∀ ys, (op.calc x y).map (· :: (xs ++ rest)) = some ys →
          Refines (AMM.run p) (compile h l ops) (steps ops) ys (eval ops ys) := by
        intro ys ok
        obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact ih (z::xs) arity (List.forall_mem_cons.mpr ⟨wordClosed op words.2.1 hz,words.2.2⟩)
      have proof := thenBlock (f := eval ops) step later
      simpa only [compile,steps,List.map_cons,List.sum_cons,List.cons_append,List.nil_append,
        eval,Option.bind_map,Function.comp_def] using proof

namespace Pool
-- The end of the denominator calculation in the D loop.
def denominator : List Op := [.times,.plus,.div]
theorem located : (runtime.drop 2144).take 36 = emit (compile 74 225 denominator) := by rfl

theorem denominatorStep (x y b z : Nat) (tail : Stack)
    (hx : x < M) (hy : y < M) (hb : b < M) (hz : z < M) :
    Refines (AMM.run program) (compile 74 225 denominator) 30 (y::x::b::z::tail)
      (if b+x*y < M ∧ b+x*y ≠ 0 then some (z/(b+x*y)::tail) else none) := by
  have words : ∀ v ∈ [y,x,b,z], v < M := by simp [hx,hy,hb,hz]
  have proof := chain (p := program) (h := 74) (l := 225) (by rfl)
    denominator [y,x,b,z] tail (by simp [denominator]) words
  have result : eval denominator ([y,x,b,z] ++ tail) =
      if b+x*y < M ∧ b+x*y ≠ 0 then some (z/(b+x*y)::tail) else none := by
    by_cases fit : b+x*y < M
    · by_cases zero : b+x*y = 0 <;>
        simp [denominator,eval,Op.calc,show x*y < M by omega,fit,zero,-Nat.add_eq_zero_iff]
    · by_cases fits : x*y < M <;> simp [denominator,eval,Op.calc,fits,fit]
  rw [result] at proof
  exact proof
end Pool
end IR
