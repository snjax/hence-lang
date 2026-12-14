import full.Artifact

namespace Proof.Init
open AMM
open Dispatch (flag M)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

-- Constructor input is eight ABI words appended to the creation image.
-- All other accesses to code are within the original file.
def program : Program :=
  ⟨blocksFrom "full/curve.creation.hex"
    "0:162 162:25 187:29 216:29 245:29 274:29 303:67 316:54 338:32 353:135 354:134 466:22 20129:24",0,0,0⟩

def empty : Store := fun _ => 0
def copied (a m : Store) : Store :=
  (List.range 8).foldl (fun t i => put t (320+32*i) (a i)) m

-- CODECOPY/RETURN of exactly the copied slice. All intermediate instructions
-- on this path are the literal PUSH2, PUSH2, SUB, PUSH1, RETURN sequence.
def copy (a : Store) (go : Step) : Step
  | tail, 320::off::size::st, m, s, l =>
    if off = 20153 ∧ size = 256 then go tail st (copied a m) s l else .unsupported
  | tail, 192::off::32::st, m, s, l =>
    if 20153 ≤ off ∧ off < 20153+256 ∧ (off-20153)%32 = 0
    then go tail st (put m 192 (a ((off-20153)/32))) s l else .unsupported
  | [97,b,c,97,h,k,3,96,0,243], 0::off::size::_, _, s, l =>
    if size = sub (256*h+k) (256*b+c) ∧ off+size ≤ 20153 then
      .ok s ((Artifact.initImage.drop off).take size) l
    else .unsupported
  | _, _, _, _, _ => .unsupported

def run (a : Store) (e : Frame) : Nat → Step
  | 0 => fun _ _ _ _ _ => .unsupported
  | n+1 => fun bytes st m s l => match bytes with
    | 57::tail => copy a (run a e n) tail st m s l
    | b::tail => step program { e with static := false } (run a e n) (b::tail) st m s l
    | [] => .unsupported

def deploy (a : Store) (e : Frame) :=
  run a e 400 (Dispatch.fetch program.blocks 0) [] empty empty []

def storage (a : Store) (e : Frame) :=
  let h := e.hash1 0
  let t := put (put (put empty h (a 1)) (add h 1) (a 2)) (add h 2) (a 3)
  let t := put (put t 6 (a 5)) 7 (a 5)
  let t := put (put (put t 2 (a 6)) 3 (a 7)) 4 (a 0)
  put (put t 16 (add e.time 5184000)) 5 (a 4)

def tests (a : Store) (e : Frame) (k : Result) :=
  AMM.check (flag (e.d.value = 0)) <|
  AMM.check (flag (a 0 < 2^160)) <|
  AMM.check (flag (a 1 < 2^160)) <|
  AMM.check (flag (a 2 < 2^160)) <|
  AMM.check (flag (a 3 < 2^160)) <|
  AMM.check (flag (a 4 < 2^160)) <|
  AMM.check (a 1 ^^^ 0) <| AMM.check (a 2 ^^^ 0) <| AMM.check (a 3 ^^^ 0) <|
  AMM.check (flag (flag (add e.time 5184000 < e.time) = 0)) k


private def evalHead : Lean.Elab.Tactic.TacticM Unit := do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  let some (_,lhs,_) := tgt.eq? | throwError "expected equality"
  let op ← Lean.Meta.withTransparency .all <| Lean.Meta.whnf lhs
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (← Lean.Meta.mkEqRefl op)
  Lean.Elab.Tactic.replaceMainGoal []

def params (a : Store) :=
  let m := put (put empty 32 (2^160)) 64 (2^127-1)
  let m := put m 96 (2^256-2^127)
  let m := put m 128 ((2^127-1)*10^10)
  copied a (put m 160 (2^256-2^127*10^10))

def wordsAt (a : Store) (n : Nat) :=
  (List.range n).foldl (fun t i => put t 192 (a i)) (params a)
def indices (a : Store) (n : Nat) :=
  (List.range n).foldl (fun t i => put t 576 i) (wordsAt a 5)
def atPC (a : Store) (e : Frame) (fuel pc : Nat) (stack : List Nat) (m s : Store) :=
  run a e fuel (Dispatch.fetch program.blocks pc) stack m s []
variable (a : Store) (e : Frame) (n : Nat)

theorem value :
    atPC a e (n+3+23) 0 [] empty empty =
    AMM.check (flag (e.d.value = 0)) (atPC a e (n+3) 162 [] (wordsAt a 0) empty) := by run_tac evalHead

theorem addr0 (m : Store) :
    atPC a e (n+3+13) 162 [] m empty =
    AMM.check (flag (a 0 < m 32)) (atPC a e (n+3) 187 [a 0] (put m 192 (a 0)) empty) := by run_tac evalHead

theorem addr1 (m : Store) :
    atPC a e (n+3+16) 187 [a 0] m empty =
    AMM.check (flag (a 1 < m 32)) (atPC a e (n+3) 216 [a 1] (put m 192 (a 1)) empty) := by run_tac evalHead

theorem addr2 (m : Store) :
    atPC a e (n+3+16) 216 [a 1] m empty =
    AMM.check (flag (a 2 < m 32)) (atPC a e (n+3) 245 [a 2] (put m 192 (a 2)) empty) := by run_tac evalHead

theorem addr3 (m : Store) :
    atPC a e (n+3+16) 245 [a 2] m empty =
    AMM.check (flag (a 3 < m 32)) (atPC a e (n+3) 274 [a 3] (put m 192 (a 3)) empty) := by run_tac evalHead

theorem addr4 (m : Store) :
    atPC a e (n+3+16) 274 [a 3] m empty =
    AMM.check (flag (a 4 < m 32)) (atPC a e (n+3) 303 [a 4] (put m 192 (a 4)) empty) := by run_tac evalHead

theorem start :
    atPC a e (n+3+9) 303 [a 4] (wordsAt a 5) empty =
    atPC a e (n+3) 316 [3,576] (indices a 1) empty := by run_tac evalHead

theorem coin1 :
    atPC a e (n+3+32) 316 [3,576] (indices a 1) empty =
    AMM.check (a 1 ^^^ 0) (atPC a e (n+3) 316 [3,576] (indices a 2) empty) := by run_tac evalHead

theorem coin2 :
    atPC a e (n+3+32) 316 [3,576] (indices a 2) empty =
    AMM.check (a 2 ^^^ 0) (atPC a e (n+3) 316 [3,576] (indices a 3) empty) := by run_tac evalHead

theorem coin3 :
    atPC a e (n+3+32) 316 [3,576] (indices a 3) empty =
    AMM.check (a 3 ^^^ 0) (run a e (n+3) ((Dispatch.fetch program.blocks 353).drop 17) [3,576] (indices a 4) empty []) := by run_tac evalHead

def initStorage (a : Store) (e : Frame) :=
  let h := e.hash1 0
  let t := put (put (put empty h (a 1)) (add h 1) (a 2)) (add h 2) (a 3)
  let t := put (put t 6 (a 5)) 7 (a 5)
  put (put (put t 2 (a 6)) 3 (a 7)) 4 (a 0)


theorem storeCoins :
    run a e (n+54) ((Dispatch.fetch program.blocks 353).drop 17) [3,576] (indices a 4) empty [] =
    run a e n ((Dispatch.fetch program.blocks 353).drop 99) [5184000,e.time]
      (put (indices a 4) 192 0) (initStorage a e) [] := by run_tac evalHead

theorem clock (m s : Store) (t : Nat) :
    run a e (n+3+8) ((Dispatch.fetch program.blocks 353).drop 99) [t,e.time] m s [] =
    AMM.check (flag (flag (add e.time t < e.time) = 0))
      (atPC a e (n+3) 466 [t,e.time] m s) := by run_tac evalHead

theorem done (m s : Store) (t : Nat) :
    atPC a e 133 466 [t,e.time] m s =
    .ok (put (put s 16 (add e.time t)) 5 (m 448)) ((Artifact.initImage.drop 488).take 19641) [] := by run_tac evalHead

end Proof.Init
