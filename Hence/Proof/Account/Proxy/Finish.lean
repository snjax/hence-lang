import Hence.IR.Region
import Hence.IR.Region.Entry
import Hence.Proof.Account.Proxy.Code

namespace Hence.Proof.Account.Proxy
open Steps
open World World.Calls World.Execution
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

def denied (entry : State) (left : Nat) (seen : List Observation) (data : Bytes := []) : Outcome :=
  if left < 21 then ⟨entry,.exception,0,seen⟩ else ⟨entry,.reverted data,left-21,seen⟩

def accepted (entry post : State) (bs : Bytes) (left : Nat) (seen : List Observation) : Outcome :=
  if left < 20 then ⟨entry,.exception,0,seen⟩ else ⟨post,.returned bs,left-20,seen⟩

namespace Return
open IR Region

-- A pair of relocation labels: the PC after DELEGATECALL and the JUMPDEST
-- for a failed delegate. Typed reverts copy the child's return data.
def check (d : Config) (c : Bytes) (labels : Nat × Nat) :=
  sees c labels.1 [.op 0x15,.lit 1 labels.2,.op 0x57,.op 0x3d,.op 0x5f,.op 0xf3] &&
  decide (labels.2 ∈ EVM.jumpdests c) &&
  sees c labels.2 [.op 0x5b,.op (if d.wide then 0x3d else 0x5f),.op 0x5f,.op 0xfd]

variable {c mem : Bytes} {pc dest : Nat} {d : Config} {p : Process}

private theorem branch (ok : check d c (pc,dest) = true) (i : EVM.Input) (mem : Bytes)
    (flag : Bool) :
    EVM.Path c i ⟨pc,[if flag then 1 else 0],mem⟩ 16
      ⟨if flag then pc+4 else dest,[],mem⟩ := by
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨z,⟨op,k⟩,jump,_⟩,target⟩,_⟩ := ok
  refine EVM.Path.first (Entry.op15 z) (by simp) ?_
  refine EVM.Path.first (push1 op k) (by simp) ?_
  refine EVM.Path.first (conditional jump target) (by simp) ?_
  cases flag <;> exact .refl _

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
private theorem echoResult (loaded : image p = c)
    (short : p.returnData.length ≤ d.width) (entry : State) {cost pc : Nat}
    (path : EVM.Path c (Pure.input p.env) p.cpu cost
      ⟨pc,[],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (rev : Bool) (size : (c[pc]?.getD 0).toNat = 0x3d)
    (zero : (c[pc+1]?.getD 0).toNat = 0x5f)
    (exit : (c[pc+2]?.getD 0).toNat = if rev then 0xfd else 0xf3) :
    eval entry p = some
      (if p.env.gas < cost+4 then ⟨entry,.exception,0,p.observations⟩
       else close entry p (if rev then .reverted p.returnData else .returned p.returnData)
         (p.env.gas-(cost+4))) := by
  let m := EVM.put mem 0 (p.returnData.take d.width)
  rw [← loaded] at path
  let q := next p cost ⟨pc,[],m⟩ p.journal
  have op : opcode q = 0x3d := by rw [opcode,show image q = c from loaded]; exact size
  have s := (Straight.plain (p := p) path).trans
    (Straight.single (step_returndatasize op) (by decide) (by exact (show 1 ≤ 1024 by decide)))
  let r := next q 2 ⟨pc+1,[p.returnData.length],m⟩ p.journal
  have push : EVM.step (image r) (Pure.input r.env) r.cpu =
      .next 2 ⟨pc+2,[0,p.returnData.length],m⟩ := by
    rw [show image r = c from loaded]
    change EVM.step c _ ⟨pc+1,[p.returnData.length],m⟩ = _
    simp only [EVM.step,zero]
  have endp := s.trans (Straight.single (step_pure (p := r) push) (by decide) (by simp))
  split
  next low => exact endp.low low entry
  next high =>
    let u := next r 2 ⟨pc+2,[0,p.returnData.length],m⟩ p.journal
    have stop : EVM.step (image u) (Pure.input u.env) u.cpu = .halt 0 rev p.returnData := by
      rw [show image u = c from loaded]
      change EVM.step c _ ⟨pc+2,[0,p.returnData.length],m⟩ = _
      have same := echo mem _ short
      cases rev <;> simp only [EVM.step,exit] <;>
        change EVM.Action.halt (EVM.expand m 0 p.returnData.length) _
          (EVM.slice m 0 p.returnData.length) = _ <;> rw [same.1,same.2]
    have result := Execution.halt (halt_pure stop (Nat.zero_le _)) entry
    simp only [u,r,q,next,Nat.sub_sub,Nat.sub_zero] at result
    exact endp.path (by omega) entry _ result

theorem accept (ok : check d c (pc,dest) = true) (loaded : image p = c)
    (atPc : p.cpu = ⟨pc,[1],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (short : p.returnData.length ≤ d.width) (entry : State) :
    eval entry p = some (accepted entry p.journal p.returnData p.env.gas p.observations) := by
  have path := branch ok (Pure.input p.env) (EVM.put mem 0 (p.returnData.take d.width)) true
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,_,_,size,zero,exit,_⟩,_⟩,_⟩ := ok
  change EVM.Path c _ ⟨pc,[1],_⟩ 16 ⟨pc+4,[],_⟩ at path
  rw [←atPc] at path
  exact echoResult (d := d) loaded short entry path false size zero exit

theorem reject (ok : check d c (pc,dest) = true) (loaded : image p = c)
    (atPc : p.cpu = ⟨pc,[0],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (short : p.returnData.length ≤ d.width) (entry : State) :
    eval entry p = some (denied entry p.env.gas p.observations
      (if d.wide then p.returnData else [])) := by
  have path := branch ok (Pure.input p.env) (EVM.put mem 0 (p.returnData.take d.width)) false
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,label,size,zero,exit,_⟩ := ok
  change EVM.Path c _ ⟨pc,[0],_⟩ 16 ⟨dest,[],_⟩ at path
  rw [←atPc] at path
  let m := EVM.put mem 0 (p.returnData.take d.width)
  have toBody : EVM.Path c (Pure.input p.env) p.cpu 17 ⟨dest+1,[],m⟩ :=
    path.trans (extra := 1) (.first (Entry.op5b label) (by simp) (.refl _))
  cases wide : d.wide
  · rw [wide] at size
    have stop : EVM.Path c (Pure.input p.env) p.cpu 21 ⟨dest+3,[0,0],m⟩ :=
      toBody.trans (extra := 4) (.first (Entry.op5f size) (by simp)
        (.first (Entry.op5f zero) (by simp) (.refl _)))
    rw [←loaded] at stop
    have pre := Straight.plain (p := p) stop
    simp only [Bool.false_eq_true,↓reduceIte,denied]
    split
    · exact pre.low (by assumption) entry
    · let q := next p 21 ⟨dest+3,[0,0],m⟩ p.journal
      have halt : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 true [] := by
        change EVM.step (image p) _ ⟨dest+3,[0,0],m⟩ = _
        rw [loaded]
        simp [EVM.step,exit,EVM.expand,EVM.slice]
      exact pre.path (by omega) entry _ (Execution.halt (halt_pure halt (Nat.zero_le _)) entry)
  · rw [wide] at size
    exact echoResult (d := d) loaded short entry toBody true size zero exit

end Return

variable {d : Config} {p : Process} {mem : Bytes}

theorem returnChecked (d : Config) :
    Return.check d d.runtime ⟨72,d.failurePC⟩ = true := by
  simp only [Return.check,IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq,Nat.reduceAdd]
  refine ⟨⟨⟨rfl,⟨rfl,d.readFailure⟩,rfl,rfl,rfl,rfl,trivial⟩,d.failureDest⟩,?_⟩
  cases wide : d.wide
  · rw [Config.failurePC,wide]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · rw [Config.failurePC,Config.runtime,wide]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem acceptResult (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[1],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (short : p.returnData.length ≤ d.width) (entry : State) :
    eval entry p = some (accepted entry p.journal p.returnData p.env.gas p.observations) :=
  Return.accept (returnChecked d) loaded atPc short entry

theorem rejectResult (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[0],EVM.put mem 0 (p.returnData.take d.width)⟩)
    (short : p.returnData.length ≤ d.width) (entry : State) :
    eval entry p = some (denied entry p.env.gas p.observations
      (if d.wide then p.returnData else [])) :=
  Return.reject (returnChecked d) loaded atPc short entry

theorem rejectEmpty (loaded : image p = d.runtime)
    (atPc : p.cpu = ⟨72,[0],mem⟩) (empty : p.returnData = []) (entry : State) :
    eval entry p = some (denied entry p.env.gas p.observations) := by
  have tail := rejectResult (p := p) loaded (mem := mem) (by rw [empty,List.take_nil]; exact atPc)
    (by rw [empty]; exact Nat.zero_le _) entry
  rw [empty,ite_self] at tail
  exact tail

end Hence.Proof.Account.Proxy
