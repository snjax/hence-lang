import FormalEVM.Proof.Steps
import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.Proof.Account.Proxy
open Steps
open World World.Calls World.Execution
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

def denied (entry : State) (left : Nat) (seen : List Observation) (data : Bytes := []) : Outcome :=
  if left < 21 then ⟨entry,.exception,0,seen⟩ else ⟨entry,.reverted data,left-21,seen⟩

def accepted (entry post : State) (bs : Bytes) (left : Nat) (seen : List Observation) : Outcome :=
  if left < 20 then ⟨entry,.exception,0,seen⟩ else ⟨post,.returned bs,left-20,seen⟩

variable {d : Config} {p : Process} {mem : Bytes}

set_option maxHeartbeats 1000000 in
private theorem rejectStart (d : Config) (i : EVM.Input) (mem : Bytes) :
    EVM.Path d.runtime i ⟨72,[0],mem⟩ 16 ⟨d.failurePC,[],mem⟩ := by
  refine EVM.Path.first (g := 3) (b := ⟨73,[1],mem⟩) (by simp only [EVM.step,show (d.runtime[72]?.getD 0).toNat = 21 from rfl] <;> rfl) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨75,[d.failurePC,1],mem⟩) (push1 rfl d.readFailure) (by simp) ?_
  exact EVM.Path.first (g := 10) (conditional rfl d.failureDest) (by simp) (.refl _)

private theorem compactPath (d : Config) (w : d.wide = false) (i : EVM.Input) (mem : Bytes) :
    EVM.Path d.runtime i ⟨72,[0],mem⟩ 21 ⟨82,[0,0],mem⟩ := by
  have start := rejectStart d i mem
  simp only [Config.failurePC,w,Bool.false_eq_true,↓reduceIte] at start
  refine start.trans (extra := 5) ?_
  refine EVM.Path.first (g := 1) (b := ⟨80,[],mem⟩) (by simp only [EVM.step,show (d.runtime[79]?.getD 0).toNat = 91 from rfl] <;> rfl) (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨81,[0],mem⟩) (by simp only [EVM.step,show (d.runtime[80]?.getD 0).toNat = 95 from rfl] <;> rfl) (by simp) ?_
  exact EVM.Path.first (g := 2) (by simp only [EVM.step,show (d.runtime[81]?.getD 0).toNat = 95 from rfl] <;> rfl) (by simp) (.refl _)

private theorem compactResult (w : d.wide = false) (loaded : image p = d.runtime) (atPc : p.cpu = ⟨72,[0],mem⟩)
    (entry : State) : eval entry p = some (denied entry p.env.gas p.observations) := by
  have path := compactPath d w (Pure.input p.env) mem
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
  refine EVM.Path.first (g := 3) (b := ⟨75,[d.failurePC,0],mem⟩) (push1 rfl d.readFailure) (by simp) ?_
  exact EVM.Path.first (g := 10) (conditional rfl d.failureDest) (by simp) (.refl _)

private theorem echo (mem bs : Bytes) {n : Nat} (short : bs.length ≤ n) :
    EVM.slice (EVM.put mem 0 (bs.take n)) 0 bs.length = bs ∧
    EVM.expand (EVM.put mem 0 (bs.take n)) 0 bs.length = 0 := by
  rw [List.take_of_length_le short]
  cases bs with
  | nil => simp [EVM.slice,EVM.expand]
  | cons x xs =>
    constructor
    · simp [EVM.put,EVM.slice]
    · have len : EVM.words (0+(x::xs).length) ≤ EVM.words (EVM.put mem 0 (x::xs)).length := by
        apply Nat.div_le_div_right
        simp [EVM.put,EVM.slice]
      exact Nat.sub_eq_zero_of_le (Nat.add_le_add (Nat.mul_le_mul_left _ len)
        (Nat.div_le_div_right (Nat.pow_le_pow_left len _)))

/-- Both tails use RETURNDATASIZE, PUSH0 and a halt. The caller still needs
    gas for this tail after the child returned, even for a successful write. -/
private theorem echoResult (loaded : image p = d.runtime)
    (short : p.returnData.length ≤ d.width) (entry : State) {cost pc : Nat}
    (path : EVM.Path d.runtime (Pure.input p.env) p.cpu cost
      ⟨pc,[],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (rev : Bool) (size : (d.runtime[pc]?.getD 0).toNat = 0x3d)
    (zero : (d.runtime[pc+1]?.getD 0).toNat = 0x5f)
    (exit : (d.runtime[pc+2]?.getD 0).toNat = if rev then 0xfd else 0xf3) :
    eval entry p = some
      (if p.env.gas < cost+4 then ⟨entry,.exception,0,p.observations⟩
       else close entry p (if rev then .reverted p.returnData else .returned p.returnData)
         (p.env.gas-(cost+4))) := by
  let m := EVM.put mem 0 (p.returnData.take d.width)
  rw [← loaded] at path
  let q := next p cost ⟨pc,[],m⟩ p.journal
  have op : opcode q = 0x3d := by rw [opcode,show image q = d.runtime from loaded]; exact size
  have s := (Straight.plain (p := p) path).trans
    (Straight.single (step_returndatasize op) (by decide) (by exact (show 1 ≤ 1024 by decide)))
  let r := next q 2 ⟨pc+1,[p.returnData.length],m⟩ p.journal
  have push : EVM.step (image r) (Pure.input r.env) r.cpu =
      .next 2 ⟨pc+2,[0,p.returnData.length],m⟩ := by
    rw [show image r = d.runtime from loaded]
    change EVM.step d.runtime _ ⟨pc+1,[p.returnData.length],m⟩ = _
    simp only [EVM.step,zero]
  have endp := s.trans (Straight.single (step_pure (p := r) push) (by decide) (by simp))
  split
  next low => exact endp.low low entry
  next high =>
    let u := next r 2 ⟨pc+2,[0,p.returnData.length],m⟩ p.journal
    have stop : EVM.step (image u) (Pure.input u.env) u.cpu = .halt 0 rev p.returnData := by
      rw [show image u = d.runtime from loaded]
      change EVM.step d.runtime _ ⟨pc+2,[0,p.returnData.length],m⟩ = _
      have same := echo mem _ short
      cases rev <;> simp only [EVM.step,exit] <;>
        change EVM.Action.halt (EVM.expand m 0 p.returnData.length) _
          (EVM.slice m 0 p.returnData.length) = _ <;> rw [same.1,same.2]
    have result := Execution.halt (halt_pure stop (Nat.zero_le _)) entry
    simp only [u,r,q,next,Nat.sub_sub,Nat.sub_zero] at result
    exact endp.path (by omega) entry _ result

theorem acceptResult (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[1],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (short : p.returnData.length ≤ d.width) (entry : State) :
    eval entry p = some (accepted entry p.journal p.returnData p.env.gas p.observations) := by
  have path := okPath d (Pure.input p.env) (EVM.put mem 0 (p.returnData.take d.width))
  rw [←atPc] at path
  exact echoResult loaded short entry path false rfl rfl rfl

private theorem widePath (d : Config) (w : d.wide = true) (i : EVM.Input) (mem : Bytes) :
    EVM.Path d.runtime i ⟨72,[0],mem⟩ 17 ⟨120,[],mem⟩ := by
  have start := rejectStart d i mem
  simp only [Config.failurePC,w,↓reduceIte] at start
  refine start.trans (extra := 1) ?_
  have jump : (d.runtime[119]?.getD 0).toNat = 91 := by rw [Config.runtime,w]; rfl
  exact EVM.Path.first (g := 1) (by simp only [EVM.step,jump] <;> rfl) (by simp) (.refl _)

theorem rejectResult (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[0],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (short : p.returnData.length ≤ d.width) (entry : State) :
    eval entry p = some (denied entry p.env.gas p.observations
      (if d.wide then p.returnData else [])) := by
  cases wide : d.wide
  · exact compactResult wide loaded atPc entry
  have path := widePath d wide (Pure.input p.env) (EVM.put mem 0 (p.returnData.take d.width))
  rw [←atPc] at path
  exact echoResult loaded short entry path true
    (by rw [Config.runtime,wide]; rfl) (by rw [Config.runtime,wide]; rfl)
    (by rw [Config.runtime,wide]; rfl)

theorem rejectEmpty (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[0],mem⟩) (empty : p.returnData = []) (entry : State) :
    eval entry p = some (denied entry p.env.gas p.observations) := by
  have tail := rejectResult (p := p) loaded (mem := mem) (by rw [empty,List.take_nil]; exact atPc)
    (by rw [empty]; exact Nat.zero_le _) entry
  rw [empty,ite_self] at tail
  exact tail

end FormalEVM.Proof.Account.Proxy
