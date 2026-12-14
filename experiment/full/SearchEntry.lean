import full.SearchVM

namespace Proof.Search.VM
open AMM
open Guard (cap amp)
open Dispatch (flag)
set_option maxHeartbeats 7000000
set_option maxRecDepth 60000

def checks (d : Dispatch.Input) (k : Result) :=
  reject (flag (flag (160 = d.size) = 0)) <|
  reject d.value <| reject (d.load 0 >>> 24) <|
  reject (d.load 32 >>> 108) <| reject (d.load 64 >>> 108) <|
  reject (d.load 96 >>> 108) <| reject (d.load 128 >>> 108) k

def valid (d : Dispatch.Input) : Prop :=
  d.size = 160 ∧ d.value = 0 ∧ d.load 0 < amp ∧ d.load 32 < cap ∧
  d.load 64 < cap ∧ d.load 96 < cap ∧ d.load 128 < cap

theorem prelude (e : Frame) (m s : Store) (n : Nat) :
    run e (n+54) (code 0) [] m s [] =
    checks e.d (head e (put m 0 108) s false n (e.d.load 0) (e.d.load 32) (e.d.load 64)
      (e.d.load 96) 0 cap) := by rfl

theorem classify (d : Dispatch.Input) (k : Result) :
    (valid d → checks d k = k) ∧ (¬ valid d → checks d k = .revert) := by
  have size : flag (flag (160 = d.size) = 0) = 0 ↔ d.size = 160 := by simp [flag,eq_comm]
  simp only [valid,checks,AMM.reject,branch,size,Nat.shiftRight_eq_div_pow,cap,amp]
  constructor <;> intro h <;> split_ifs <;> first | rfl | omega
end Proof.Search.VM
