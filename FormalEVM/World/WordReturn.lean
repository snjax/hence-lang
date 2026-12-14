import FormalEVM.World.PeerGuard
import FormalEVM.World.Reject

/-! Post-call guards shared by out-of-line exchange helpers. A failed check
    rejects the current frame, including any previously successful subcall. -/
namespace FormalEVM.World.Execution
open Calls

namespace Gate
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

def back (q : Process) (ret : Nat) (xs : List Nat) (cost : Nat) : Process :=
  next q cost ⟨ret,xs,q.cpu.memory⟩ q.journal

def settle (j : State) (q : Process) (ret : Nat) (xs : List Nat)
    (ok : Bool) (guard jump : Nat) : Option Outcome :=
  if ok then
    if q.env.gas < guard+jump then some ⟨j,.exception,0,q.observations⟩
    else eval j (back q ret xs (guard+jump))
  else rejected j q (guard+5)

theorem checked {q : Process} {ret pc d guard jump : Nat} {rest xs : List Nat} {ok : Bool}
    (deny : Deny (image q) d)
    (route : Linear q guard
      (next q guard ⟨if ok then pc else d,rest,q.cpu.memory⟩ q.journal))
    (room : rest.length ≤ 1022)
    (tail : EVM.Path (image q) (Pure.input q.env)
      ⟨pc,rest,q.cpu.memory⟩ jump ⟨ret,xs,q.cpu.memory⟩) (j : State) :
    eval j q = settle j q ret xs ok guard jump := by
  let t := next q guard ⟨pc,rest,q.cpu.memory⟩ q.journal
  unfold settle
  split
  next yes =>
    rw [ite_eq_left yes] at route
    have all := route.trans (Linear.pure (p:=t) tail)
    split
    · exact all.low (by assumption) j
    next enough =>
      simpa only [back,t,next,Nat.sub_sub] using all.paid (Nat.le_of_not_gt enough) j
  next no =>
    rw [ite_eq_right no] at route
    exact deny.linear (q:=next q guard ⟨d,rest,q.cpu.memory⟩ q.journal) route rfl room j

theorem jump {c : Bytes} {pc ret : Nat} {s : List Nat} {m : Bytes} {i : EVM.Input}
    (op : (c[pc]?.getD 0).toNat = 0x56) (valid : ret ∈ EVM.jumpdests c)
    (room : s.length ≤ 1024) :
    EVM.Path c i ⟨pc,ret::s,m⟩ 8 ⟨ret,s,m⟩ := by
  refine EVM.Path.first (g:=8) (b:=⟨ret,s,m⟩) ?_ (by simp [room]) (.refl _)
  simp only [EVM.step,op,ite_eq_left valid]

theorem swapJump {c : Bytes} {pc ret x : Nat} {s : List Nat} {m : Bytes} {i : EVM.Input}
    (swap : (c[pc]?.getD 0).toNat = 0x90) (op : (c[pc+1]?.getD 0).toNat = 0x56)
    (valid : ret ∈ EVM.jumpdests c) (room : s.length ≤ 1022) :
    EVM.Path c i ⟨pc,x::ret::s,m⟩ 11 ⟨ret,x::s,m⟩ := by
  refine EVM.Path.first (g:=3) (b:=⟨pc+1,ret::x::s,m⟩) ?_ (by simp;omega)
    (jump op valid (by simp;omega))
  simp only [EVM.step,swap]; rfl

end Gate

namespace StaticRead
structure WordGuard (code : Bytes) (pc reject : Nat) : Prop where
  word : PeerCall.Guard code pc reject
  swap : (code[pc+11]?.getD 0).toNat = 0x90
  jump : (code[pc+12]?.getD 0).toNat = 0x56

variable {p q : Process} {target : Address} {args : Bytes} {xs : List Nat}
  {x ret pc reject : Nat}

theorem WordGuard.check (g : WordGuard (image q) pc reject) (valid : ret ∈ EVM.jumpdests (image q))
    (j : State) (ex : Exit) (start : q.cpu.pc = pc+2)
    (stack : q.cpu.stack = (if ex.success then 1 else 0)::x::ret::xs)
    (raw : q.returnData = data ex) (room : xs.length ≤ 1019) :
    eval j q = Gate.settle j q ret (x::xs) (PeerCall.result ex).isSome 27 11 :=
  Gate.checked g.word.deny (g.word.route ex start stack raw (by simp;omega)) (by simp;omega)
    (Gate.swapJump g.swap g.jump valid (by omega)) j

theorem Site.returnedWord (h : Site p target args (x::ret::xs))
    (g : WordGuard (image p) p.cpu.pc reject) (valid : ret ∈ EVM.jumpdests (image p))
    (j : State) :
    eval j p =
      if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then Gate.rejected j (declined p target (x::ret::xs)) 32
      else (run (entry p target) (child p target args)).bind
        (fun a => Gate.settle j (finish p target args (x::ret::xs) a) ret (x::xs)
          (PeerCall.result a.exit).isSome 27 11) := by
  have room : xs.length ≤ 1019 := by have := h.width; simp at this; omega
  rw [h.execute]
  split
  · rfl
  split
  · exact WordGuard.check (q:=declined p target (x::ret::xs)) (x:=x) (xs:=xs)
      g valid j .refused rfl rfl rfl room
  cases ran : run (entry p target) (child p target args) with
  | none => rfl
  | some a =>
    have same := image_eq ran (x::ret::xs)
    rw [←same] at g valid
    exact WordGuard.check g valid j a.exit rfl rfl rfl room

end StaticRead
end FormalEVM.World.Execution
