import FormalEVM.Proof.Steps
import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.Proof.Account.Proxy
open Steps
open World World.Calls World.Execution
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

def denied (entry : State) (left : Nat) (seen : List Observation) : Outcome :=
  if left < 21 then ⟨entry,.exception,0,seen⟩ else ⟨entry,.reverted [],left-21,seen⟩

def accepted (entry post : State) (bs : Bytes) (left : Nat) (seen : List Observation) : Outcome :=
  if left < 20 then ⟨entry,.exception,0,seen⟩ else ⟨post,.returned bs,left-20,seen⟩

variable {d : Config} {p : Process} {mem : Bytes}

set_option maxHeartbeats 1000000 in
private theorem rejectPath (d : Config) (i : EVM.Input) (mem : Bytes) :
    EVM.Path d.runtime i ⟨72,[0],mem⟩ 21 ⟨82,[0,0],mem⟩ := by
  refine EVM.Path.first (g := 3) (b := ⟨73,[1],mem⟩) (by simp only [EVM.step,show (d.runtime[72]?.getD 0).toNat = 21 from rfl] <;> rfl) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨75,[79,1],mem⟩) (push1 rfl rfl) (by simp) ?_
  refine EVM.Path.first (g := 10) (b := ⟨79,[],mem⟩) (conditional rfl (by rw [d.jumps]; decide)) (by simp) ?_
  refine EVM.Path.first (g := 1) (b := ⟨80,[],mem⟩) (by simp only [EVM.step,show (d.runtime[79]?.getD 0).toNat = 91 from rfl] <;> rfl) (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨81,[0],mem⟩) (by simp only [EVM.step,show (d.runtime[80]?.getD 0).toNat = 95 from rfl] <;> rfl) (by simp) ?_
  exact EVM.Path.first (g := 2) (by simp only [EVM.step,show (d.runtime[81]?.getD 0).toNat = 95 from rfl] <;> rfl) (by simp) (.refl _)

theorem rejectResult (loaded : image p = d.runtime) (atPc : p.cpu = ⟨72,[0],mem⟩)
    (entry : State) : eval entry p = some (denied entry p.env.gas p.observations) := by
  have path := rejectPath d (Pure.input p.env) mem
  rw [← loaded,← atPc] at path
  have s := Straight.plain (p := p) path
  unfold denied
  split
  next low => exact s.low low entry
  next high =>
    let q := next p 21 ⟨82,[0,0],mem⟩ p.journal
    have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 true [] := by
      rw [show image q = d.runtime from loaded]
      rfl
    exact s.path (by omega) entry _ (Execution.halt (halt_pure stop (Nat.zero_le _)) entry)

private theorem okPath (d : Config) (i : EVM.Input) (mem : Bytes) :
    EVM.Path d.runtime i ⟨72,[1],mem⟩ 16 ⟨76,[],mem⟩ := by
  refine EVM.Path.first (g := 3) (b := ⟨73,[0],mem⟩) (by simp only [EVM.step,show (d.runtime[72]?.getD 0).toNat = 21 from rfl] <;> rfl) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨75,[79,0],mem⟩) (push1 rfl rfl) (by simp) ?_
  exact EVM.Path.first (g := 10) (conditional rfl (by rw [d.jumps]; decide)) (by simp) (.refl _)

private theorem echo (mem bs : Bytes) (short : bs.length ≤ 32) :
    EVM.slice (EVM.put mem 0 (bs.take 32)) 0 bs.length = bs ∧
    EVM.expand (EVM.put mem 0 (bs.take 32)) 0 bs.length = 0 := by
  cases bs with
  | nil => simp [EVM.slice,EVM.expand]
  | cons x xs =>
    rw [List.take_of_length_le short]
    have len : 1 ≤ EVM.words (EVM.put mem 0 (x::xs)).length := by
      simp [EVM.put,EVM.slice,EVM.words]; omega
    have one : EVM.words (0+(x::xs).length) = 1 := by
      simp [EVM.words] at short ⊢; omega
    constructor
    · simp [EVM.put,EVM.slice]
    · unfold EVM.expand EVM.memCost
      rw [one]
      split <;> omega

theorem acceptResult (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[1],EVM.put mem 0 (p.returnData.take 32)⟩)
    (short : p.returnData.length ≤ 32) (entry : State) :
    eval entry p = some (accepted entry p.journal p.returnData p.env.gas p.observations) := by
  let m := EVM.put mem 0 (p.returnData.take 32)
  have path := okPath d (Pure.input p.env) m
  rw [← loaded,← atPc] at path
  let q := next p 16 ⟨76,[],m⟩ p.journal
  have op : opcode q = 0x3d := by rw [opcode,show image q = d.runtime from loaded]; rfl
  have s := (Straight.plain (p := p) path).trans
    (Straight.single (step_returndatasize op) (by decide) (by exact (show 1 ≤ 1024 by decide)))
  let r := next q 2 ⟨77,[p.returnData.length],m⟩ p.journal
  have push : EVM.step (image r) (Pure.input r.env) r.cpu =
      .next 2 ⟨78,[0,p.returnData.length],m⟩ := by
    rw [show image r = d.runtime from loaded]
    rfl
  have endp := s.trans (Straight.single (step_pure (p := r) push) (by decide) (by simp))
  unfold accepted
  split
  next low => exact endp.low low entry
  next high =>
    let u := next r 2 ⟨78,[0,p.returnData.length],m⟩ p.journal
    have stop : EVM.step (image u) (Pure.input u.env) u.cpu = .halt 0 false p.returnData := by
      rw [show image u = d.runtime from loaded]
      change EVM.Action.halt (EVM.expand m 0 p.returnData.length) false
        (EVM.slice m 0 p.returnData.length) = _
      rw [(echo mem _ short).1,(echo mem _ short).2]
    have result := Execution.halt (halt_pure stop (Nat.zero_le _)) entry
    simp only [u,r,q,next,Nat.sub_sub,Nat.sub_zero] at result
    exact endp.path (by omega) entry _ result

end FormalEVM.Proof.Account.Proxy
