import FormalEVM.Market.Find
import FormalEVM.Market.Guards

/-! The returned factory address is an ABI observation. No truthfulness or
    deployment assumptions on the external factory are hidden in this step. -/
namespace FormalEVM.Market.Find
open World World.Execution Exchange
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem addressGuard : StaticRead.Guard code 1473 63 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    Guards.valid,rfl,rfl,rfl,rfl⟩

def settle (j : State) (q : Process) (ret : Nat) (xs : List Nat) (ex : Exit) :
    Option Outcome :=
  match StaticRead.answer ex with
  | none => Gate.rejected j q (StaticRead.addressCost ex)
  | some x => Gate.settle j q ret (x::xs) true 54 11

variable {p q : Process} {asset target : Address} {ret : Nat} {xs : List Nat}

private theorem resume {code : EVM.Bytes} {pos : Nat}
    (img : image q = code) (pc : q.cpu.pc = pos)
    (swap : (code[pos+18]?.getD 0).toNat = 0x90)
    (jump : (code[pos+19]?.getD 0).toNat = 0x56)
    (room : xs.length ≤ 1017) (valid : ret ∈ EVM.jumpdests code) (j : State) (ex : Exit) :
    StaticRead.settle j q (ret::xs) ex = settle j q ret xs ex := by
  unfold StaticRead.settle settle
  cases ok : StaticRead.answer ex with
  | none => rfl
  | some x =>
    have fee : StaticRead.addressCost ex = 54 := by
      rw [StaticRead.answer_eq] at ok
      unfold StaticRead.addressCost
      split at ok
      · split at ok
        · rw [ite_eq_left (by assumption),ite_eq_left (by assumption)]
        · contradiction
      · contradiction
    rw [fee]
    let t := StaticRead.proceed q (ret::xs) x
    have tail : EVM.Path (image t) (Pure.input t.env) t.cpu 11
        ⟨ret,x::xs,q.cpu.memory⟩ := by
      change EVM.Path (image q) _ ⟨q.cpu.pc+18,x::ret::xs,q.cpu.memory⟩ _ _
      rw [img,pc]
      exact Gate.swapJump swap jump valid (by omega)
    have path := Gate.Linear.pure (p:=t) tail
    unfold Gate.settle
    simp only [↓reduceIte]
    by_cases low : q.env.gas < 54
    · rw [ite_eq_left low,ite_eq_left (show q.env.gas < 54 + 11 by omega)]
    rw [ite_eq_right low]
    split
    · exact path.low (by change q.env.gas - 54 < 11; omega) j
    · simpa only [t,StaticRead.proceed,Segment.after,Gate.back,next,Nat.sub_sub] using
        path.paid (by change 11 ≤ q.env.gas - 54;omega) j

def invoke (j : State) (q : Process) (target asset : Address) (ret : Nat) (xs : List Nat) :
    Option Outcome :=
  if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    Gate.rejected j (StaticRead.declined q target (ret::xs)) 32
  else (run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset))).bind
    (fun a => settle j (StaticRead.finish q target (Factory.query asset) (ret::xs) a)
      ret xs a.exit)

theorem checkedAt {code : EVM.Bytes} {gas reject : Nat}
    (img : image p = code)
    (path : Gate.Linear p (fee p) (readyAt gas p asset ret xs))
    (h : Factory.Site (readyAt gas p asset ret xs) target asset (ret::xs))
    (address : StaticRead.Guard code (gas+2) reject)
    (swap : (code[gas+20]?.getD 0).toNat = 0x90)
    (jump : (code[gas+21]?.getD 0).toNat = 0x56)
    (width : xs.length ≤ 1017) (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = if p.env.gas < fee p then some ⟨j,.exception,0,p.observations⟩
      else invoke j (readyAt gas p asset ret xs) target asset ret xs := by
  split
  · exact path.low (by assumption) j
  next paid =>
    let q := readyAt gas p asset ret xs
    have same : image q = code := img
    have guard : StaticRead.Guard (image q) (q.cpu.pc+2) reject := by
      rw [same]; exact address
    rw [path.paid (Nat.le_of_not_lt paid) j,Factory.checked h guard j,invoke]
    split
    · rfl
    split
    · rfl
    cases ran : run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset)) with
    | none => rfl
    | some a =>
      have installed := (StaticRead.image_eq ran (ret::xs)).trans same
      exact resume (pos := gas+2) installed rfl swap jump width valid j a.exit

theorem checked (img : image p = code) (pc : p.cpu.pc = 1445)
    (stack : p.cpu.stack = asset.val::ret::xs)
    (factory : (project p.journal p.env.owner).current slot = target.val)
    (width : xs.length ≤ 1017) (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = if p.env.gas < fee p then some ⟨j,.exception,0,p.observations⟩
      else invoke j (ready p asset ret xs) target asset ret xs := by
  exact checkedAt (gas := 1471) img (prepare img pc stack width) (site img factory width)
    addressGuard rfl rfl width valid j

end FormalEVM.Market.Find
