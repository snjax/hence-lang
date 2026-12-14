import full.Settlement
namespace Proof.Return
open AMM AMM.Newton Curve3Pool
open Dispatch (flag M)
set_option maxHeartbeats 2400000
set_option maxRecDepth 90000

-- Reduce the left side through a single pass of the memory loop.
-- The kernel checks the resulting proof of reflexivity against both sides.
private def evalHead : Lean.Elab.Tactic.TacticM Unit := do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  let some (_,lhs,_) := tgt.eq? | throwError "expected equality"
  let op ← Lean.Meta.withTransparency .all <| Lean.Meta.whnf lhs
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (← Lean.Meta.mkEqRefl op)
  Lean.Elab.Tactic.replaceMainGoal []

def code : Program :=
  ⟨blocksFrom "full/curve.runtime.hex" "19173:468 7694:47 7706:35 7741:26 7767:75 7842:87 19169:4",0,0,0⟩

def atPC (pc fuel : Nat) (e : Frame) (m s : Store) (stack : List Nat) :=
  AMM.run code e fuel (Dispatch.fetch code.blocks pc) stack m s []

def saved (b : Store) (tail : List Nat) :=
  b 672 :: b 640 :: b 608 :: b 576 :: b 544 :: b 512 :: b 480 :: b 448 ::
  b 416 :: b 384 :: b 352 :: b 320 :: tail

def popGroup (m : Store) (k : Nat) (v : Nat) := put (put m k v) 704 (k-32)
def restored (b m : Store) (v : Nat) :=
  let t := put (put m 992 v) 704 672
  let t := popGroup t 672 (b 672)
  let t := popGroup t 640 (b 640)
  let t := popGroup t 608 (b 608)
  let t := popGroup t 576 (b 576)
  let t := popGroup t 544 (b 544)
  let t := popGroup t 512 (b 512)
  let t := popGroup t 480 (b 480)
  let t := popGroup t 448 (b 448)
  let t := popGroup t 416 (b 416)
  let t := popGroup t 384 (b 384)
  let t := popGroup t 352 (b 352)
  popGroup t 320 (b 320)

variable (e : Frame) (m s : Store) (tail : List Nat)

def epilogue (e : Frame) (m s : Store) (tail : List Nat) :=
  AMM.run code e 393 ((Dispatch.fetch code.blocks 19173).drop 455) tail m s []

theorem jumpBack (fuel : Nat) :
    AMM.run code e (fuel+9) ((Dispatch.fetch code.blocks 19173).drop 455) tail m s [] =
      atPC (m 512) fuel e (put m 0 (m 1152)) s (m 1152 :: tail) := by run_tac evalHead

theorem resume :
    epilogue e m s tail =
      atPC (m 512) 384 e (put m 0 (m 1152)) s (m 1152 :: tail) := jumpBack e m s tail 384

private theorem start (v fuel : Nat) :
    atPC 7694 (fuel+6) e m s (v :: tail) =
    atPC 7706 fuel e (put (put m 992 v) 704 672) s tail := by run_tac evalHead
private theorem pop672 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 672) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 672) 672 v) 704 640) s tail := by run_tac evalHead
private theorem pop640 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 640) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 640) 640 v) 704 608) s tail := by run_tac evalHead
private theorem pop608 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 608) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 608) 608 v) 704 576) s tail := by run_tac evalHead
private theorem pop576 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 576) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 576) 576 v) 704 544) s tail := by run_tac evalHead
private theorem pop544 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 544) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 544) 544 v) 704 512) s tail := by run_tac evalHead
private theorem pop512 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 512) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 512) 512 v) 704 480) s tail := by run_tac evalHead
private theorem pop480 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 480) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 480) 480 v) 704 448) s tail := by run_tac evalHead
private theorem pop448 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 448) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 448) 448 v) 704 416) s tail := by run_tac evalHead
private theorem pop416 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 416) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 416) 416 v) 704 384) s tail := by run_tac evalHead
private theorem pop384 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 384) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 384) 384 v) 704 352) s tail := by run_tac evalHead
private theorem pop352 (v fuel : Nat) :
    atPC 7706 (fuel+20) e (put m 704 352) s (v::tail) =
    atPC 7706 fuel e (put (put (put m 704 352) 352 v) 704 320) s tail := by run_tac evalHead
private theorem pop320 (v fuel : Nat) :
    atPC 7706 (fuel+18) e (put m 704 320) s (v::tail) =
    atPC 7741 fuel e (put (put (put m 704 320) 320 v) 704 288) s tail := by run_tac evalHead

theorem restore (b : Store) (v : Nat) :
    atPC 7694 384 e m s (v :: saved b tail) =
    atPC 7741 140 e (restored b m v) s tail := by
  unfold saved
  rw [start _ _ _ _ _ 378,
      pop672 _ _ _ _ _ 358,
      pop640 _ _ _ _ _ 338,
      pop608 _ _ _ _ _ 318,
      pop576 _ _ _ _ _ 298,
      pop544 _ _ _ _ _ 278,
      pop512 _ _ _ _ _ 258,
      pop480 _ _ _ _ _ 238,
      pop448 _ _ _ _ _ 218,
      pop416 _ _ _ _ _ 198,
      pop384 _ _ _ _ _ 178,
      pop352 _ _ _ _ _ 158,
      pop320 _ _ _ _ _ 140]
  rfl

theorem firstIndex :
    atPC 7741 140 e m s tail =
    AMM.check (flag (e.d.load 36 < 3))
      (atPC 7767 127 e (put m 672 (m 992)) s (e.d.load 36::416::tail)) := by rfl

def arithmetic (fuel : Nat) (e : Frame) (m s : Store) (tail : List Nat) (y v : Nat) :=
  AMM.run code e fuel ((Dispatch.fetch code.blocks 7767).drop 10) (v::y::tail) m s []

private theorem fetchAmounts (j : Coin) (fuel : Nat) :
    atPC 7767 (fuel+7) e m s (j.val::416::tail) =
    arithmetic fuel e m s tail (m (416+32*j.val)) (m 672) := by
  fin_cases j <;> rfl

def scaleUp (fuel : Nat) (e : Frame) (m s : Store) (tail : List Nat) (gross : Nat) :=
  AMM.run code e fuel ((Dispatch.fetch code.blocks 7767).drop 30) (gross::tail) m s []

private theorem diff (y v fuel : Nat) :
    arithmetic (fuel+19) e m s tail y v =
      minus y v fun left => minus left 1 fun gross =>
        scaleUp (fuel+4) e m s tail gross := by rfl

def multiply (fuel : Nat) (e : Frame) (m s : Store) (tail : List Nat) (gross k : Nat) :=
  AMM.run code e fuel ((Dispatch.fetch code.blocks 7767).drop 39) (k::gross::tail) m s []

private theorem pushScale (gross fuel : Nat) :
    scaleUp (fuel+1) e m s tail gross =
    multiply fuel e m s tail gross 1000000000000000000 := by rfl

private theorem checkedScale (gross k fuel : Nat) :
    multiply (fuel+29) e m s tail gross k =
      times gross k fun scaled =>
      AMM.check (flag (e.d.load 36 < 3))
        (atPC 7842 (fuel+4) e m s (e.d.load 36::320::scaled::tail)) := by rfl

private theorem scaleBy (gross fuel : Nat) :
    scaleUp (fuel+30) e m s tail gross =
      times gross (10^18) fun scaled =>
      AMM.check (flag (e.d.load 36 < 3))
        (atPC 7842 (fuel+4) e m s (e.d.load 36::320::scaled::tail)) := by
  rw [pushScale _ _ _ _ _ (fuel+29),checkedScale]
  rfl

theorem amount (j : Coin) :
    atPC 7767 127 e m s (j.val::416::tail) =
      minus (m (416+32*j.val)) (m 672) fun left =>
      minus left 1 fun gross =>
      times gross (10^18) fun scaled =>
      AMM.check (flag (e.d.load 36 < 3))
        (atPC 7842 79 e m s (e.d.load 36::320::scaled::tail)) := by
  rw [fetchAmounts _ _ _ _ _ 120,diff _ _ _ _ _ _ 101]
  simp only [scaleBy _ _ _ _ _ 75]

theorem result (j : Coin) (scaled : Nat) :
    atPC 7842 79 e m s (j.val::320::scaled::tail) =
      divide scaled (m (320+32*j.val)) fun units =>
      times (s 2) units fun numerator =>
      divide numerator (10^10) fun fee =>
      minus units fee fun q => .ok s [q] [] := by
  fin_cases j <;> rfl
end Proof.Return
