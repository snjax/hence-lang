import FormalEVM.Liquidity.CommitWrites
import FormalEVM.Liquidity.CommitTrade

namespace FormalEVM.Liquidity.Commit
open World World.Execution
open V1.Commit (receipt seedMem)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable {p : Process} {x y s a b lp : Nat}

def seedReceipt (p : Process) (entry : State) :=
  let i := Pure.input p.env
  let e := context p.journal p.env
  let st := project p.journal p.env.owner
  let a := arg i 4
  let b := arg i 36
  receipt p ((seedFee e st a b).seq (.fixed 100)) (seeded e st a b) [] entry

theorem seedExec (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = seedStart (Pure.input p.env) (context p.journal p.env))
    (a : arg (Pure.input p.env) 4 < 2^128)
    (b : arg (Pure.input p.env) 36 < 2^128) (entry : State) :
    eval entry p = some (seedReceipt p entry) := by
  have path := seed (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w p.env.sender.isLt a b
  rw [←cpu] at path
  exact release (extra := 0) (last := ⟨939,[],seedMem 256
    (arg (Pure.input p.env) 4) (arg (Pure.input p.env) 36)⟩)
    (output := []) installed w path rfl (by decide) (fun _ _ _ => .refl _ _) (fun _ => rfl) entry

def provideReceipt (p : Process) (x y s a b : Nat) (entry : State) :=
  let e := context p.journal p.env
  let st := project p.journal p.env.owner
  let t := arg (Pure.input p.env) 4
  let fee := provideFee e st x y s a b t
  receipt p (fee.seq (.fixed 100)) (provided e st x y s a b t) [] entry

theorem provideExec (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = provideStart (context p.journal p.env) x y s a b)
    (left : x + a < 2^128) (right : y + b < 2^128)
    (total : s + arg (Pure.input p.env) 4 < EVM.modulus)
    (units : (project p.journal p.env.owner).current (slotOf p.env.sender.val) +
      arg (Pure.input p.env) 4 < EVM.modulus) (entry : State) :
    eval entry p = some (provideReceipt p x y s a b entry) := by
  have path := provide (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w p.env.sender.isLt left right total units
  rw [←cpu] at path
  exact release (extra := 0) (last := ⟨1216,[],provideMem (arg (Pure.input p.env) 4) a b⟩)
    (output := []) installed w path rfl (by decide) (fun _ _ _ => .refl _ _) (fun _ => rfl) entry

def removeReceipt (p : Process) (x y s a b lp : Nat) (entry : State) :=
  let e := context p.journal p.env
  let st := project p.journal p.env.owner
  let t := arg (Pure.input p.env) 4
  let fee := removeFee e st x y s a b lp t
  receipt p (fee.seq (.fixed 100)) (removed e st x y s a b lp t) [] entry

theorem removeExec (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = removeStart (context p.journal p.env) x y s a b lp)
    (hx : x < 2^128) (hy : y < 2^128) (left : a ≤ x) (right : b ≤ y)
    (total : arg (Pure.input p.env) 4 ≤ s) (units : arg (Pure.input p.env) 4 ≤ lp)
    (hs : s < EVM.modulus) (hlp : lp < EVM.modulus) (entry : State) :
    eval entry p = some (removeReceipt p x y s a b lp entry) := by
  have path := remove (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w p.env.sender.isLt hx hy left right total units hs hlp
  rw [←cpu] at path
  exact release (extra := 0) (last := ⟨1401,[],removeMem (arg (Pure.input p.env) 4) a b⟩)
    (output := []) installed w path rfl (by decide) (fun _ _ _ => .refl _ _) (fun _ => rfl) entry

end FormalEVM.Liquidity.Commit
