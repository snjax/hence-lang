import FormalEVM.IR.Checked.Replacement
import FormalEVM.ThreePool.Math.World

/-! Compose the shared coefficient preparation with an automatically compiled
    checked solver. The reference schedule only identifies the mathematical
    step. It imposes no order or sharing requirements on the deployed body. -/

namespace FormalEVM.ThreePool.Math.Auto
open IR.Checked
open DSL.Checked (iterateTo Solver)
open DSL.ThreePool.Math (iterate Triple getD solveY)
open World World.Execution

/-- The D source takes d,a,b,c,u,v while the prefix leaves d,u,v,a,b,c.
    The y source already takes its arguments in the physical order. -/
def order (inv : Bool) : List Nat :=
  if inv then [0,3,4,5,1,2] else [0,1,2,3]

def args : Params → List Nat
  | .inv a b c u v => [a,b,c,u,v]
  | .out b c d => [b,c,d]

theorem access (p : Params) (v : Nat) :
    Loop.Reads (order p.isD) (v::args p) (v::p.words) := by
  intro j
  cases p <;> repeat' first | rfl | (cases j <;> first | rfl | rename_i j)

def test (u : Loop.Update) : LoopTest := fun c reject entry ops depth inv =>
  let e := u.body (order inv)
  u.compatible (order inv).length 255 1 &&
  Loop.keep (depth-2) e (Loop.witness ops) &&
  Loop.check c reject entry (depth-2) 1 e u.plan

theorem reuse (u : Loop.Update) {raw : List Nat} (h : Loop.Update.key raw = Loop.Update.key u.source) :
    test {u with source := raw} = test u := by
  obtain ⟨body,compatible⟩ := u.reuse h
  funext c reject entry ops depth inv
  unfold test
  rw [body,compatible]

def bill (u : Loop.Update) : LoopCost := fun reject entry p =>
  Loop.gas reject entry 1 (u.body (order p.isD)) u.plan p.words

private theorem same {u : Loop.Update} {p : Params}
    (checked : Loop.keep p.words.length (u.body (order p.isD)) (Loop.witness p.ops) = true)
    (k v : Nat) :
    iterateTo (u.body (order p.isD)) p.words 1 k v = iterate p.step k v := by
  have step := Loop.agrees (xs:=p.words) (f:=p.step) checked (by cases p <;> rfl)
    (fun v => p.correct 0 v)
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [iterateTo,iterate,step]
    apply congrArg (fun f : Nat → Option Nat => p.step v >>= f)
    funext w
    by_cases h : v ≤ w+1 ∧ w ≤ v+1
    · simp [h]
    · by_cases last : k = 0
      · subst k
        simp [h,iterate]
      · simp [h,last,ih]

variable {u : Loop.Update} {p : Params}
  {code : EVM.Bytes} {reject entry : Nat}

/-- The .fem method on its own parameter order computes the historical
    recurrence for every input, not just for reachable coefficients. -/
theorem source (ok : test u code reject entry p.ops (2+p.words.length) p.isD = true)
    (v : Nat) :
    (Solver.parse u.source).toOption.bind (fun s => s.eval (v::args p)) =
      iterate p.step 255 v := by
  simp only [test, Bool.and_eq_true, Nat.add_sub_cancel_left] at ok
  rw [Loop.Update.source_eval ok.1.1 (access p)]
  exact same ok.1.2 255 v

theorem valid (u : Loop.Update) : ValidLoop (test u) (bill u) := by
  intro c i m tail reject ret entry v k p deny target room ok pos bound words
  simp only [test,Bool.and_eq_true,Nat.add_sub_cancel_left] at ok
  rw [← same (p:=p) (u:=u) ok.1.2 k v]
  exact Loop.path deny target room ok.2 pos bound words

variable {q : Process} {pc start ret x z amp d : Nat} {tail : List Nat}
  {m : Bytes} {b : Triple}

theorem evalD (ok : checkD (image q) pc start reject (test u) = true)
    (cpu : q.cpu = ⟨pc,b.x::b.y::b.z::amp::ret::tail,m⟩)
    (deny : Gate.Deny (image q) reject) (target : ret ∈ EVM.jumpdests (image q))
    (room : tail.length + 25 ≤ 1024) (fit : b.Fits) (wa : amp < EVM.modulus) (j : State) :
    eval j q = dispatch j q ret tail (gasD pc start reject b amp (bill u)) (getD b amp) :=
  (runDWith (valid u) ok target room fit wa).eval cpu deny j

theorem evalY (ok : checkY (image q) pc reject (test u) = true)
    (cpu : q.cpu = ⟨pc,x::z::amp::d::ret::tail,m⟩)
    (deny : Gate.Deny (image q) reject) (target : ret ∈ EVM.jumpdests (image q))
    (room : tail.length + 25 ≤ 1024)
    (wx : x < EVM.modulus) (wz : z < EVM.modulus) (wa : amp < EVM.modulus)
    (wd : d < EVM.modulus) (j : State) :
    eval j q = dispatch j q ret tail (gasY pc reject x z amp d (bill u)) (solveY x z amp d) :=
  (runYWith (valid u) ok target room wx wz wa wd).eval cpu deny j

/-- Closed statement for an actual pair of linked routines. Each entry may
    return to an arbitrary valid caller, with an arbitrary memory and stack
    suffix. The common reject handler is supplied by that caller. -/
structure Certified (c : EVM.Bytes) (pc start out reject : Nat) (inv res : Loop.Update) : Prop where
  invSource : ∀ a b c u v seed,
    (Solver.parse inv.source).toOption.bind (fun s => s.eval [seed,a,b,c,u,v]) =
      iterate (DSL.ThreePool.Math.dStep a b c u v) 255 seed
  outSource : ∀ b c d seed,
    (Solver.parse res.source).toOption.bind (fun s => s.eval [seed,b,c,d]) =
      iterate (DSL.ThreePool.Math.yStep b c d) 255 seed
  invariant : ∀ {q : Process} {b : Triple} {amp ret : Nat} {tail : List Nat} {m : Bytes},
    image q = c → q.cpu = ⟨pc,b.x::b.y::b.z::amp::ret::tail,m⟩ →
    Gate.Deny c reject → ret ∈ EVM.jumpdests c → tail.length + 25 ≤ 1024 →
    b.Fits → amp < EVM.modulus → ∀ j,
    eval j q = dispatch j q ret tail (gasD pc start reject b amp (bill inv)) (getD b amp)
  reserve : ∀ {q : Process} {x z amp d ret : Nat} {tail : List Nat} {m : Bytes},
    image q = c → q.cpu = ⟨out,x::z::amp::d::ret::tail,m⟩ →
    Gate.Deny c reject → ret ∈ EVM.jumpdests c → tail.length + 25 ≤ 1024 →
    x < EVM.modulus → z < EVM.modulus → amp < EVM.modulus → d < EVM.modulus → ∀ j,
    eval j q = dispatch j q ret tail (gasY out reject x z amp d (bill res)) (solveY x z amp d)

theorem certify {out : Nat} {inv res : Loop.Update}
    (a : checkD code pc start reject (test inv) = true)
    (b : checkY code out reject (test res) = true) :
    Certified code pc start out reject inv res where
  invSource x y z u v seed := by
    simp only [checkD,initD,Bool.and_eq_true] at a
    exact source (p:=.inv x y z u v) a.2.2 seed
  outSource x y d seed := by
    simp only [checkY,Bool.and_eq_true] at b
    exact source (p:=.out x y d) b.2 seed
  invariant := by
    intro q t amp ret tail m img
    subst code
    exact evalD a
  reserve := by
    intro q x z amp d ret tail m img
    subst code
    exact evalY b

end FormalEVM.ThreePool.Math.Auto
