import Hence.Registry.Code
import Hence.World.PeerCall
import Hence.World.Reject
import Hence.Proof.MemOps

/-! Execute setup(address) on the selected pool. Opaque child code is run by
    the same machine with the registry as caller. Its return bytes are ignored
    for this void method. Unsupported child execution remains unsupported. -/
namespace Hence.Registry
open World World.Execution
open Proof.Steps (push1 conditional)
set_option maxRecDepth 36000
set_option maxHeartbeats 1200000

variable {c : Config} {p : Process} {f : Frame} {j : State} {pool : Address}

theorem deny (c : Config) : Gate.Deny c.runtime 163 :=
  ⟨by rfl',by rfl',by rfl',by rfl'⟩

def returned (j : State) (p : Process) (cost : Nat) (post : State) (data : Bytes) : Option Outcome :=
  some (if p.env.gas < cost then ⟨j,.exception,0,p.observations⟩
        else ⟨post,.returned data,p.env.gas-cost,p.observations⟩)

theorem completion {q : Process} {gas : Nat} {data : Bytes}
    (path : Gate.Linear p gas q)
    (halted : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 false data) (j : State) :
    eval j p = returned j p gas q.journal data := by
  unfold returned
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    simpa only [path.gas,path.seen,Nat.sub_zero,close,Exit.success,Bool.false_eq_true,↓reduceIte]
      using halt (halt_pure halted (Nat.zero_le _)) j

def settle (j : State) (p : Process) (ok : Bool) : Option Outcome :=
  if ok then returned j p 16 p.journal [] else Gate.rejected j p 21

private theorem check {m : Bytes} {a : Nat} (ok : Bool) (i : EVM.Input) :
    EVM.Path c.runtime i ⟨150,[if ok then 1 else 0,a],m⟩ 16
      ⟨if ok then 154 else 163,[a],m⟩ := by
  let b := EVM.flag ((if ok then 1 else 0) = 0)
  refine EVM.Path.first (g:=3) (b:=⟨151,[b,a],m⟩) (by rfl') (by simp) ?_
  refine EVM.Path.first (g:=3) (b:=⟨153,[163,b,a],m⟩)
    (push1 (by rfl') (by rfl')) (by simp) ?_
  rw [show (if ok then 154 else 163) = (if b = 0 then 154 else 163) by cases ok <;> rfl]
  exact EVM.Path.first (g:=10) (conditional (by rfl') (by rw [c.jumps]; decide)) (by simp) (.refl _)

private theorem checkOutcome {m : Bytes} {a : Nat}
    (installed : image p = c.runtime) (ok : Bool)
    (cpu : p.cpu = ⟨150,[if ok then 1 else 0,a],m⟩) (j : State) :
    eval j p = settle j p ok := by
  have trace := check (c:=c) (a:=a) (m:=m) ok (Pure.input p.env)
  rw [← installed,←cpu] at trace
  cases ok
  · exact (show Gate.Deny (image p) 163 by rw [installed];exact deny c).eval trace (by simp) j
  · refine completion (Gate.Linear.pure trace) ?_ j
    change EVM.step (image p) _ ⟨154,[a],m⟩ = _
    rw [installed]
    rfl'

def invoke (j : State) (p : Process) (pool : Address) (payload : Bytes) : Option Outcome :=
  if PeerCall.invalid p pool 0 then some ⟨j,.exception,0,p.observations⟩
  else if PeerCall.denied p 0 then
    settle j (PeerCall.declined p pool 0 [pool.val]) false
  else (run (PeerCall.entry p pool 0) (PeerCall.child p pool 0 payload)).bind
    fun outcome => settle j (PeerCall.finish p pool 0 payload [pool.val] outcome) outcome.exit.success

theorem invoked {payload : Bytes} (installed : image p = c.runtime) (pc : p.cpu.pc = 148)
    (site : PeerCall.Site p pool 0 payload [pool.val]) (j : State) :
    eval j p = invoke j p pool payload := by
  rw [site.execute,invoke]
  split
  · rfl
  split
  · exact checkOutcome (p:=PeerCall.declined p pool 0 [pool.val]) (m:=PeerCall.buffer p) (a:=pool.val) installed false
      (by simp only [PeerCall.declined,pc];rfl) j
  cases ran : run (PeerCall.entry p pool 0) (PeerCall.child p pool 0 payload) with
  | none => rfl
  | some a =>
    exact checkOutcome (p:=PeerCall.finish p pool 0 payload [pool.val] a) (m:=PeerCall.memory p a.exit) (a:=pool.val)
      ((PeerCall.image_eq ran _).trans installed) a.exit.success
      (by simp only [PeerCall.finish,pc]) j

def atGas (j : State) (f : Frame) (pool : Address) : Process :=
  {env := {f with gas := f.gas-179},journal := j
   cpu := ⟨148,[pool.val,0,0,36,0,32,pool.val],f.data.take 36⟩}

theorem atGasSite (installed : j.ledger.code f.codeAt = c.runtime)
    (long : 36 ≤ f.data.length) (pool : Address) :
    PeerCall.Site (atGas j f pool) pool 0 (f.data.take 36) [pool.val] := by
  have len : (f.data.take 36).length = 36 := by simp [long]
  refine ⟨?_,?_,?_,?_,?_,by simp⟩
  · rw [opcode,show image (atGas j f pool) = c.runtime from installed]
    change (c.runtime[148]?.getD 0).toNat = 0x5a
    rfl'
  · change (j.ledger.code f.codeAt)[149]? = _
    rw [installed]; rfl'
  · rw [len]; rfl
  · exact List.take_length
  · change 32 ≤ (f.data.take 36).length
    rw [len];decide

private theorem prepare (c : Config) (i : EVM.Input) (m : Bytes) (v : Nat) :
    EVM.Path c.runtime i ⟨140,[v],m⟩ 15 ⟨148,[v,0,0,36,0,32,v],m⟩ := by
  refine EVM.Path.first (g:=3) (b:=⟨142,[32,v],m⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨143,[0,32,v],m⟩) (by rfl') (by simp) ?_
  refine EVM.Path.first (g:=3) (b:=⟨145,[36,0,32,v],m⟩) (push1 (by rfl') (by rfl')) (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨146,[0,36,0,32,v],m⟩) (by rfl') (by simp) ?_
  refine EVM.Path.first (g:=2) (b:=⟨147,[0,0,36,0,32,v],m⟩) (by rfl') (by simp) ?_
  exact EVM.Path.first (g:=3) (by rfl') (by simp) (.refl _)

private theorem copyOp {v : Nat} (op : opcode p = 0x37) (raw : p.cpu.stack = [0,0,36,v]) :
    step p = copy p p.env.data 0 0 36 [v] := by
  unfold opcode at op
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  rw [op,raw] <;> rfl

theorem reach (installed : j.ledger.code f.codeAt = c.runtime) (long : 36 ≤ f.data.length)
    (initial : EVM.Path c.runtime (Pure.input f) {} 142 ⟨135,[pool.val],[]⟩) :
    Gate.Linear (start j f) 179 (atGas j f pool) := by
  have first : EVM.Path (image (start j f)) (Pure.input f) {} 149 ⟨139,[0,0,36,pool.val],[]⟩ := by
    rw [show image (start j f) = c.runtime from installed]
    refine initial.trans (extra:=7) ?_
    refine EVM.Path.first (g:=3) (b:=⟨137,[36,pool.val],[]⟩)
      (push1 (by rfl') (by rfl')) (by simp) ?_
    refine EVM.Path.first (g:=2) (b:=⟨138,[0,36,pool.val],[]⟩) (by rfl') (by simp) ?_
    exact EVM.Path.first (g:=2) (by rfl') (by simp) (.refl _)
  let p := next (start j f) 149 ⟨139,[0,0,36,pool.val],[]⟩ j
  let q := next p 15 ⟨140,[pool.val],f.data.take 36⟩ j
  have copied : Gate.Linear p 15 q := by
    have op : step p = copy p f.data 0 0 36 [pool.val] := by
      have read : opcode p = 0x37 := by
        rw [opcode,show image p = c.runtime from installed]
        change (c.runtime[139]?.getD 0).toNat = 0x37
        rfl'
      exact copyOp read rfl
    apply Gate.Linear.step _ (by decide) (by simp)
    simp only [op,copy,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
    have mem : EVM.put [] 0 (EVM.slice f.data 0 36) = f.data.take 36 := by
      have len : (f.data.take 36).length = 36 := by simp [long]
      have ne : (f.data.take 36).isEmpty = false := by
        cases hs : f.data.take 36
        · rw [hs] at len; contradiction
        · rfl
      rw [EVM.sliceTaken (by omega),List.drop_zero,EVM.put,ne]
      simp [EVM.slice]
    rw [show p.cpu.memory = [] by rfl,show 3 + 3 * EVM.words 36 + EVM.expand [] 0 36 = 15 from rfl,mem]
    split
    next low => rw [Execution.advance,ite_eq_left (.inl low)]
    next => rfl
  have last := prepare c (Pure.input f) (f.data.take 36) pool.val
  rw [←installed] at last
  have full := ((Gate.Linear.pure (p:=start j f) first).trans copied).trans
    (Gate.Linear.pure (p:=q) last)
  simpa only [q,p,next,start,atGas,Nat.sub_sub] using full

end Hence.Registry
