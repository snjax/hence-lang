import Hence.Core.Exec.Library

/-! What the shared mathematics of a contract computes, read from the source of its library.

A method of such a library is `let z = max ? { P(z) <= m*z + c }  return z`, where the coefficients come from
the arguments. A large result travels in several words. `Problem.of` reads the constraint, and `Problem.says`
states the answer in the form in which the prover knows the end of a loop. -/
namespace Hence.Core.Exec
open Math
open EVM (modulus)

/-! ### Numbers and polynomials -/

namespace Num

def plus : Num → Num → Num
  | .lit 0, b => b
  | a, .lit 0 => a
  | .lit a, .lit b => .lit (a+b)
  | a, b => .op .add a b

def times : Num → Num → Num
  | .lit 0, _ | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  | .lit a, .lit b => .lit (a*b)
  | a, b => .op .mul a b

variable (v : List Nat) (n : Nat)

theorem plus_den (a b : Num) : (plus a b).den v n = a.den v n + b.den v n := by
  unfold plus
  split <;> simp [Num.den,NumOp.eval]

theorem times_den (a b : Num) : (times a b).den v n = a.den v n * b.den v n := by
  unfold times
  split <;> simp [Num.den,NumOp.eval]

end Num

/-- Coefficients, the constant first. -/
abbrev Terms := List Num

namespace Terms

def add : Terms → Terms → Terms
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => a.plus b :: add p q

def mul : Terms → Terms → Terms
  | [], _ => []
  | a :: p, q => add (q.map a.times) (.lit 0 :: mul p q)

def pow (p : Terms) : Nat → Terms
  | 0 => [.lit 1]
  | n+1 => mul (pow p n) p

/-- The value at `x`. -/
def at_ (x : Num) : Terms → Num
  | [] => .lit 0
  | a :: p => a.plus (x.times (at_ x p))

def den (v : List Nat) (p : Terms) : List Nat := p.map (Num.den v 0)

variable (v : List Nat) (z : Nat)

theorem add_den (p q : Terms) : Poly.eval (den v (add p q)) z = Poly.eval (den v p) z + Poly.eval (den v q) z := by
  induction p generalizing q with
  | nil => simp [add,den,Poly.eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,den,Poly.eval]
    | cons b q =>
      have := ih q
      simp only [den] at this
      simp only [add,den,List.map_cons,Poly.eval,Num.plus_den,this,Nat.mul_add]
      omega

theorem scale_den (a : Num) (q : Terms) : Poly.eval (den v (q.map a.times)) z = a.den v 0 * Poly.eval (den v q) z := by
  induction q with
  | nil => simp [den,Poly.eval]
  | cons b q ih =>
    simp only [den] at ih
    simp only [den,List.map_cons,Poly.eval,Num.times_den,ih,Nat.mul_add]
    rw [Nat.mul_left_comm]

theorem mul_den (p q : Terms) : Poly.eval (den v (mul p q)) z = Poly.eval (den v p) z * Poly.eval (den v q) z := by
  induction p with
  | nil => simp [mul,den,Poly.eval]
  | cons a p ih =>
    rw [mul,add_den,scale_den]
    simp only [den] at ih
    simp only [den,List.map_cons,Poly.eval,ih,Num.den,Nat.zero_add,Nat.add_mul,Nat.mul_assoc]

theorem pow_den (p : Terms) (n : Nat) : Poly.eval (den v (pow p n)) z = Poly.eval (den v p) z ^ n := by
  induction n with
  | zero => simp [pow,den,Poly.eval,Num.den]
  | succ n ih => rw [pow,mul_den,ih,Nat.pow_succ]

theorem at_den (x : Num) (p : Terms) : (at_ x p).den v 0 = Poly.eval (den v p) (x.den v 0) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [at_,Num.plus_den,Num.times_den,ih]; rfl

end Terms

/-! ### Reading a method -/

/-- An expression in the arguments and the unknown, which has the number `k`. The arguments stand from `off`. -/
def termsOf (k off : Nat) : Spec.Expr → Option Terms
  | .lit n => some [.lit n]
  | .var i => if i = k then some [.lit 0,.lit 1] else if i < k then some [.arg (off+i)] else none
  | .op .add a b => do return Terms.add (← termsOf k off a) (← termsOf k off b)
  | .op .mul a b => do return Terms.mul (← termsOf k off a) (← termsOf k off b)
  | .op .pow a (.lit n) => do return Terms.pow (← termsOf k off a) n
  | _ => none

/-- `v` has the arguments from `off`. -/
def Lists (v args : List Nat) (off : Nat) : Prop := ∀ i, i < args.length → v[off+i]? = args[i]?

theorem terms_eval {s : Spec.State} {c : Spec.Ctx} {v args : List Nat} {off z : Nat} (lists : Lists v args off) :
    ∀ {e : Spec.Expr} {p : Terms}, termsOf args.length off e = some p →
      e.eval s c (args ++ [z]) = some (Poly.eval (p.den v) z) := by
  intro e
  fun_induction termsOf args.length off e with
  | case1 n => intro p h; cases h; simp [Spec.Expr.eval,Terms.den,Poly.eval,Num.den]
  | case2 => intro p h; cases h; simp [Spec.Expr.eval,Terms.den,Poly.eval,Num.den]
  | case3 i no lt =>
    intro p h; cases h
    simp only [Spec.Expr.eval,Terms.den,Poly.eval,Num.den,List.map_cons,List.map_nil,Nat.mul_zero,Nat.add_zero]
    rw [List.getElem?_append_left lt,lists i lt,List.getElem?_eq_getElem lt]; rfl
  | case4 => intro p h; cases h
  | case5 a b iha ihb =>
    intro p h
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    simp only [Spec.Expr.eval,iha hx,ihb hy,Terms.add_den,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply]
  | case6 a b iha ihb =>
    intro p h
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    simp only [Spec.Expr.eval,iha hx,ihb hy,Terms.mul_den,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply]
  | case7 a n iha =>
    intro p h
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨x,hx,rfl⟩ := h
    simp only [Spec.Expr.eval,iha hx,Terms.pow_den,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply]
  | case8 => intro p h; cases h

/-- `max ? { below(z) ≤ slope*z + const }` in the arguments, which stand from some place on. -/
structure Problem where
  below : Terms
  slope : Num
  const : Num
  deriving DecidableEq, Repr

/-- A literal, also one that is written as a power. -/
def fixed : Spec.Expr → Option Nat
  | .lit n => some n
  | .op .pow a (.lit n) => (fixed a).map (· ^ n)
  | _ => none

theorem fixed_eval {s : Spec.State} {c : Spec.Ctx} {env : List Nat} {e : Spec.Expr} {n : Nat} (h : fixed e = some n) :
    e.eval s c env = some n := by
  fun_induction fixed e generalizing n with
  | case1 => cases h; rfl
  | case2 a k ih =>
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Spec.Expr.eval,ih hx,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply]
  | case3 => cases h

/-- The word number `i` of the variable `k`. -/
def digit (k i : Nat) : Spec.Expr → Bool
  | .op .mod (.var j) b => i == 0 && j == k && fixed b == some modulus
  | .op .mod (.op .div (.var j) a) b => i != 0 && j == k && fixed a == some (modulus^i) && fixed b == some modulus
  | _ => false

theorem digit_eval {s : Spec.State} {c : Spec.Ctx} {env : List Nat} {k i z : Nat} {e : Spec.Expr} (at_ : env[k]? = some z)
    (h : digit k i e = true) : e.eval s c env = some (z / modulus^i % modulus) := by
  unfold digit at h
  have pos : modulus ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 256)
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,b⟩ := h
    simp only [Spec.Expr.eval,at_,fixed_eval b,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply,ite_eq_right pos,Nat.pow_zero,Nat.div_one]
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨_,rfl⟩,a⟩,b⟩ := h
    have pos' : modulus^i ≠ 0 := fun e => pos (Nat.pow_eq_zero.mp e).1
    simp only [Spec.Expr.eval,at_,fixed_eval a,fixed_eval b,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply,ite_eq_right pos,ite_eq_right pos']
  · cases h

/-- The words of a number, the least significant first. -/
def split (n z : Nat) : List Nat := (List.range n).map fun i => z / modulus^i % modulus

/-- The method returns the variable `k` in this many words. -/
def results (k : Nat) (es : List Spec.Expr) : Option Nat :=
  if es = [.var k] then some 1 else
  if es.length ≠ 1 && es.zipIdx.all (fun (e,i) => digit k i e) then some es.length else none

/-- One word from `off`, or the sum of several. -/
def joinAt (off : Nat) : Nat → Num
  | 0 => .lit 0
  | 1 => .arg off
  | n+1 => (joinAt off n).plus (.op .mul (.arg (off+n)) (.lit (modulus^n)))

namespace Problem

/-- The constraint and the number of words of the answer. -/
def of (k off : Nat) : Spec.Body → Option (Problem × Nat)
  | .step _ _ (.choose .greatest (.op .le a b)) (.ret es) => do
    let p ← termsOf k off a
    let q ← termsOf k off b
    let n ← results k es
    if q.length ≤ 2 then return (⟨p,q[1]?.getD (.lit 0),q[0]?.getD (.lit 0)⟩,n) else none
  | _ => none

/-- `x` is the greatest solution. -/
def says (p : Problem) (x : Num) : Law :=
  .and (.rel .le (p.below.at_ x) (p.const.plus (p.slope.times x))) (.top p.below p.slope p.const x)

/-- Zero is a solution, and `top` is not. It fits the words of the answer, and so do all solutions. -/
def fits (p : Problem) (top : Num) (n : Nat) : Law :=
  .and (.rel .le (p.below.at_ (.lit 0)) p.const)
    (.and (.rel .lt (p.const.plus (p.slope.times top)) (p.below.at_ top)) (.rel .le top (.lit (modulus^n))))

theorem of_eq {k off n : Nat} {body : Spec.Body} {p : Problem} (h : of k off body = some (p,n)) :
    ∃ ln names a b es q, body = .step ln names (.choose .greatest (.op .le a b)) (.ret es) ∧ termsOf k off a = some p.below ∧
      termsOf k off b = some q ∧ results k es = some n ∧ q.length ≤ 2 ∧ p.slope = q[1]?.getD (.lit 0) ∧ p.const = q[0]?.getD (.lit 0) := by
  unfold of at h
  split at h
  · simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,q,hq,m,hm,h⟩ := h
    split at h
    · next len => cases h; exact ⟨_,_,_,_,_,q,rfl,hx,hq,hm,len,rfl,rfl⟩
    · cases h
  · cases h

theorem line (v : List Nat) (z : Nat) {q : Terms} (len : q.length ≤ 2) :
    Poly.eval (q.den v) z = (q[1]?.getD (Num.lit 0)).den v 0 * z + (q[0]?.getD (Num.lit 0)).den v 0 := by
  match q, len with
  | [], _ => simp [Terms.den,Poly.eval,Num.den]
  | [a], _ => simp [Terms.den,Poly.eval,Num.den]
  | [a,b], _ => simp [Terms.den,Poly.eval,Num.den,Nat.mul_comm,Nat.add_comm]
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)

/-- The test of the source and the curve agree on every number. -/
theorem test_eval {s : Spec.State} {c : Spec.Ctx} {v args : List Nat} {off z : Nat} {a b : Spec.Expr} {p : Problem} {q : Terms}
    (lists : Lists v args off) (ha : termsOf args.length off a = some p.below) (hb : termsOf args.length off b = some q)
    (len : q.length ≤ 2) (slope : p.slope = q[1]?.getD (.lit 0)) (const : p.const = q[0]?.getD (.lit 0)) :
    (Spec.Expr.op .le a b).eval s c (args ++ [z]) = some 1 ↔ (curve v p.below p.slope p.const).Below z := by
  simp only [Spec.Expr.eval,terms_eval lists ha,terms_eval lists hb,Option.bind_eq_bind,Option.bind_some,Spec.Op.apply,
    line v z len,Option.some.injEq,Spec.bool_one]
  unfold curve Convex.Below
  rw [slope,const]; exact Iff.rfl

end Problem

theorem split_get {n z i : Nat} (lt : i < n) : (split n z)[i]? = some (z / modulus^i % modulus) := by
  unfold split
  rw [List.getElem?_map,List.getElem?_range lt]; rfl

theorem join_den (v : List Nat) (off : Nat) {n z : Nat} (words : ∀ i, i < n → v[off+i]? = some (z / modulus^i % modulus)) :
    (joinAt off n).den v 0 = z % modulus^n := by
  fun_induction joinAt off n with
  | case1 => simp [Num.den,Nat.mod_one]
  | case2 =>
    have := words 0 (by omega)
    rw [Nat.add_zero] at this
    simp [Num.den,this]
  | case3 n _ ih =>
    rw [Num.plus_den,ih fun i lt => words i (Nat.lt_succ_of_lt lt)]
    simp only [Num.den,words n (Nat.lt_succ_self n),NumOp.eval,Option.getD_some]
    rw [Nat.mul_comm (z / modulus^n % modulus)]
    exact Nat.mod_pow_succ.symm

theorem results_eval {s : Spec.State} {c : Spec.Ctx} {env : List Nat} {k n z : Nat} {es : List Spec.Expr} (at_ : env[k]? = some z)
    (small : z < modulus^n) (h : results k es = some n) : Spec.evalAll s c env es = some (split n z) := by
  unfold results at h
  split at h
  · next e =>
    cases h; subst e
    rw [Nat.pow_one] at small
    simp [Spec.evalAll,Spec.Expr.eval,at_,split,Nat.mod_eq_of_lt small]
  split at h
  · next ok =>
    cases h
    simp only [Bool.and_eq_true,List.all_eq_true] at ok
    have all (d : Nat) (xs : List Spec.Expr) (each : ∀ x ∈ xs.zipIdx d, digit k x.2 x.1 = true) :
        Spec.evalAll s c env xs = some ((List.range' d xs.length).map fun i => z / modulus^i % modulus) := by
      induction xs generalizing d with
      | nil => rfl
      | cons x xs ih =>
        rw [List.zipIdx_cons] at each
        have one := digit_eval (s := s) (c := c) at_ (each _ List.mem_cons_self)
        have rest := ih (d+1) fun y m => each y (List.mem_cons_of_mem _ m)
        simp only [Spec.evalAll,one,rest,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.length_cons,List.range'_succ,List.map_cons]
    rw [all 0 es ok.2,split,List.range_eq_range']
  · cases h

/-- The solver has an answer, and the specification returns it. -/
theorem Problem.solved {S : Core.Spec} {m : Spec.Method} {s : Spec.State} {c : Spec.Ctx} {args : List Nat} {n : Nat} {p : Problem}
    (read : Problem.of args.length 0 m.body = some (p,n)) {top : Num} (fits : (p.fits top n).holds args 0) (value : c.value = 0)
    (inputs : Spec.accepts m.inputs args = true) (outputs : ∀ ws, ws.length = n → (∀ w ∈ ws, w < modulus) → Spec.accepts m.outputs ws = true) :
    ∃ z, z < modulus^n ∧ m.flow S false s c args = .done ⟨s,split n z,[]⟩ ∧
      ∀ (v : List Nat) (off : Nat) (q : Problem) (x : Num), Lists v args off → Problem.of args.length off m.body = some (q,n) →
        x.den v 0 = z → (q.says x).holds v 0 := by
  obtain ⟨ln,names,a,b,es,q,body,ha,hb,res,len,slope,const⟩ := Problem.of_eq read
  obtain ⟨zero,out,small⟩ := fits
  have self : Lists args args 0 := fun i _ => by rw [Nat.zero_add]
  let f := curve args p.below p.slope p.const
  have zero : Poly.eval f.p 0 ≤ f.c := by
    have := (show (p.below.at_ (.lit 0)).den args 0 ≤ p.const.den args 0 from zero)
    rwa [Terms.at_den] at this
  have out : ¬ f.Below (top.den args 0) := by
    have := (show (p.const.plus (p.slope.times top)).den args 0 < (p.below.at_ top).den args 0 from out)
    rw [Terms.at_den,Num.plus_den,Num.times_den] at this
    change ¬ Poly.eval (p.below.den args) (top.den args 0) ≤ p.slope.den args 0 * top.den args 0 + p.const.den args 0
    omega
  have small : top.den args 0 ≤ modulus^n := small
  have max := Newton.root_isMax zero (Newton.top_of_above zero out)
  generalize f.root (top.den args 0) = z at max
  have lt : z < top.den args 0 := by
    refine Nat.lt_of_le_of_ne (Newton.top_of_above zero out _ max.1) fun e => out (e ▸ max.1)
  have lt : z < modulus^n := Nat.lt_of_lt_of_le lt small
  have form (z : Nat) := Problem.test_eval (s := s) (c := c) (z := z) self ha hb len slope const
  refine ⟨z,lt,?_,?_⟩
  · unfold Spec.Method.flow
    rw [ite_eq_right (by rw [inputs]; nofun),ite_eq_right (fun h => h.1 value),body]
    simp only [Spec.Body.run,Spec.step_choose]
    rw [Spec.choice_max (n := z) ⟨(form z).mpr max.1,fun y h => max.2 y ((form y).mp h)⟩]
    have words := results_eval (s := s) (c := c) (env := args ++ [z]) (k := args.length) (by simp) lt res
    simp only [Spec.Frame.bind,Spec.Frame.evalAll,words,Spec.finish]
    rw [ite_eq_right (by
      rw [outputs _ (by simp [split]) fun w m => ?_]
      · nofun
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
        exact Nat.mod_lt _ (Nat.two_pow_pos 256))]
    simp [Spec.commit]
  · intro v off q' x lists read' value
    obtain ⟨_,_,_,_,_,r,body',ha',hb',_,len',slope',const'⟩ := Problem.of_eq read'
    rw [body] at body'
    cases body'
    have form' (z : Nat) := Problem.test_eval (s := s) (c := c) (z := z) lists ha' hb' len' slope' const'
    have here := (form' z).mp ((form z).mpr max.1)
    refine ⟨?_,?_⟩
    · change (q'.below.at_ x).den v 0 ≤ (q'.const.plus (q'.slope.times x)).den v 0
      rw [Terms.at_den,Num.plus_den,Num.times_den,value,Nat.add_comm]; exact here
    · change Top _ (x.den v 0)
      rw [value]
      exact fun y h => max.2 y ((form y).mp ((form' y).mpr h))

end Hence.Core.Exec
