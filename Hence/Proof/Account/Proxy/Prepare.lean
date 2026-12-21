import Hence.Proof.Account.Proxy.Route
import Hence.Proof.Blocks

namespace Hence.Proof.Account.Proxy
open Steps
open World World.Calls World.Execution
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

def copyFee (xs : Bytes) := 3 + 3 * EVM.words xs.length + EVM.expand [] 0 xs.length

def prepareFee (j : State) (f : Frame) :=
  36 + copyFee f.data + (14 + EVM.Storage.sloadCost (j.warmSlot f.owner tag) + 14) + 2

def localState (j : State) (f : Frame) := (project j f.owner).touch tag

def before (d : Config) (j : State) (f : Frame) : Process :=
  let left := f.gas - prepareFee j f
  let st := localState j f
  { env := {f with gas := left}, journal := patch j f.owner st
    cpu := ⟨71,[left,d.word (st.current tag),0,f.data.length,0,d.width],f.data⟩ }

private theorem copyData (xs : Bytes) : EVM.put [] 0 (EVM.slice xs 0 xs.length) = xs := by
  simp [EVM.slice,EVM.put]

variable {d : Config} {j : State} {f : Frame}

private theorem copied (p : Process) (env : p.env.data = f.data)
    (cpu : p.cpu = ⟨17,[0,0,f.data.length],[]⟩) (loaded : image p = d.runtime) :
    Straight p (copyFee f.data) (next p (copyFee f.data) ⟨18,[],f.data⟩ p.journal) := by
  have op : step p = copy p f.data 0 0 f.data.length [] := by
    rw [step,EVM.Storage.step,EVM.step,loaded,cpu]
    change extra p = _
    rw [extra,loaded,cpu,env]
    rfl
  apply Straight.single _ (by unfold copyFee; omega) (by simp)
  simp only [op,copy,cpu,Bool.false_eq_true,↓reduceIte,copyData]
  unfold copyFee
  split
  next low => rw [Execution.advance,ite_eq_left (.inl low)]
  next => rfl

private theorem addressPath (d : Config) (i : EVM.Input) (e : EVM.Storage.Env)
    (st : EVM.Storage.State) :
    EVM.Storage.Plain d.runtime i e ⟨18,[],i.data⟩ st
      (14 + EVM.Storage.sloadCost (st.warm tag) + 14)
      ⟨70,[d.word (st.current tag),0,i.data.length,0,d.width],i.data⟩ (st.touch tag) := by
  have p : EVM.Storage.Plain d.runtime i e ⟨18,[],i.data⟩ st 14
      ⟨25,[tag,0,i.data.length,0,d.width],i.data⟩ st := by
    refine EVM.Storage.first (g := 3) (b := ⟨20,[d.width],i.data⟩) (t := st) (EVM.Storage.step_next (push1 rfl d.readWidth)) (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨21,[0,d.width],i.data⟩) (t := st) (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[20]?.getD 0).toNat = 95 from rfl] <;> rfl)) (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨22,[i.data.length,0,d.width],i.data⟩) (t := st) (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[21]?.getD 0).toNat = 54 from rfl] <;> rfl)) (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨23,[0,i.data.length,0,d.width],i.data⟩) (t := st) (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[22]?.getD 0).toNat = 95 from rfl] <;> rfl)) (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨24,[0,0,i.data.length,0,d.width],i.data⟩) (t := st) (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[23]?.getD 0).toNat = 95 from rfl] <;> rfl)) (by simp) ?_
    exact EVM.Storage.one (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[24]?.getD 0).toNat = 25 from rfl] <;> rfl)) (by simp)
  have q := EVM.Storage.join p (EVM.Storage.loadStep rfl (by simp))
  let tail := [0,i.data.length,0,d.width]
  let n := st.current tag
  let x := d.delta * n % EVM.modulus
  refine EVM.Storage.join q ?_
  refine EVM.Storage.first (g := 3) (b := ⟨47,d.delta::n::tail,i.data⟩) (t := st.touch tag) ?_ (by simp [tail]) ?_
  · exact EVM.Storage.step_next (push20 rfl d.readDelta)
  refine EVM.Storage.first (g := 5) (b := ⟨48,x::tail,i.data⟩) (t := st.touch tag) (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[47]?.getD 0).toNat = 2 from rfl] <;> rfl)) (by simp [tail]) ?_
  refine EVM.Storage.first (g := 3) (b := ⟨69,d.first.val::x::tail,i.data⟩) (t := st.touch tag) ?_ (by simp [tail]) ?_
  · exact EVM.Storage.step_next (push20 rfl d.readFirst)
  exact EVM.Storage.one (EVM.Storage.step_next (by simp only [EVM.step,show (d.runtime[69]?.getD 0).toNat = 1 from rfl] <;> rfl)) (by simp)

theorem prepare (ordinary : EVM.read 4 f.data ≠ selector) (loaded : j.ledger.code f.codeAt = d.runtime) :
    Straight (start j f) (prepareFee j f) (before d j f) := by
  have args : EVM.Path (image (start j f)) (Pure.input f) {} 36 ⟨17,[0,0,f.data.length],[]⟩ := by
    rw [show image (start j f) = d.runtime from loaded]
    refine EVM.Path.trans (routeOrdinary d (Pure.input f) ordinary) (extra := 6) ?_
    refine EVM.Path.first (g := 2) (b := ⟨15,[f.data.length],[]⟩) rfl (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨16,[0,f.data.length],[]⟩) rfl (by simp) ?_
    exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)
  let p := next (start j f) 36 ⟨17,[0,0,f.data.length],[]⟩ j
  have left := (Straight.plain (p := start j f) args).trans (copied (f := f) p rfl rfl loaded)
  let q := next p (copyFee f.data) ⟨18,[],f.data⟩ j
  have addr := addressPath d (Pure.input f) (Execution.context j f) (project j f.owner)
  rw [← loaded] at addr
  have mid := left.trans (Straight.storage (p := q) addr)
  let r := applyStorage q (14 + EVM.Storage.sloadCost (j.warmSlot f.owner tag) + 14)
    ⟨70,[d.word ((project j f.owner).current tag),0,f.data.length,0,d.width],f.data⟩ (localState j f)
  have op : opcode r = 0x5a := by rw [opcode,show image r = d.runtime from loaded]; rfl
  have finish := mid.trans (Straight.single (step_gas op) (by decide) (by exact (show 6 ≤ 1024 by decide)))
  simp only [p,q,applyStorage,next,start,project,Nat.sub_sub] at finish
  exact finish

end Hence.Proof.Account.Proxy
