import Hence.Upgrade.Proxy.Link

namespace Hence.Upgrade.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 5000

def copyFee (xs : Bytes) := 3 + 3 * EVM.words xs.length + EVM.expand [] 0 xs.length

def prepareFee (j : State) (f : Frame) :=
  6 + copyFee f.data + (11 + EVM.Storage.sloadCost (j.warmSlot f.owner 0) + 14) + 2

def localState (j : State) (f : Frame) := (project j f.owner).touch 0

def before (d : Addresses) (j : State) (f : Frame) : Process :=
  let left := f.gas - prepareFee j f
  let st := localState j f
  { env := {f with gas := left}, journal := patch j f.owner st
    cpu := ⟨56,[left,d.word (st.current 0),0,f.data.length,0,32],f.data⟩ }

private theorem copyData (xs : Bytes) : EVM.put [] 0 (EVM.slice xs 0 xs.length) = xs := by
  simp [EVM.slice,EVM.put]

variable {d : Addresses} {j : State} {f : Frame}

private theorem copied (p : Process) (env : p.env.data = f.data)
    (cpu : p.cpu = ⟨3,[0,0,f.data.length],[]⟩) (loaded : image p = d.runtime) :
    Straight p (copyFee f.data) (next p (copyFee f.data) ⟨4,[],f.data⟩ p.journal) := by
  have op : step p = copy p f.data 0 0 f.data.length [] := by
    rw [step,EVM.Storage.step,EVM.step,loaded,cpu]
    change extra p = _
    rw [extra,loaded,cpu,env]
    rfl
  apply Straight.single _ (by unfold copyFee; omega) (by simp)
  simp only [op,copy,cpu,Bool.false_eq_true,↓reduceIte,copyData]
  unfold copyFee
  split
  next low => rw [advance,ite_eq_left (.inl low)]
  next => rfl

private theorem addressPath (d : Addresses) (i : EVM.Input) (e : EVM.Storage.Env)
    (st : EVM.Storage.State) :
    EVM.Storage.Plain d.runtime i e ⟨4,[],i.data⟩ st
      (11 + EVM.Storage.sloadCost (st.warm 0) + 14)
      ⟨55,[d.word (st.current 0),0,i.data.length,0,32],i.data⟩ (st.touch 0) := by
  have p : EVM.Storage.Plain d.runtime i e ⟨4,[],i.data⟩ st 11
      ⟨10,[0,0,i.data.length,0,32],i.data⟩ st := by
    refine EVM.Storage.first (g := 3) (b := ⟨6,[32],i.data⟩) (t := st) rfl (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨7,[0,32],i.data⟩) (t := st) rfl (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨8,[i.data.length,0,32],i.data⟩) (t := st) rfl (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨9,[0,i.data.length,0,32],i.data⟩) (t := st) rfl (by simp) ?_
    exact EVM.Storage.one rfl (by simp)
  have q := EVM.Storage.join p (EVM.Storage.loadStep rfl (by simp))
  let tail := [0,i.data.length,0,32]
  let n := st.current 0
  let x := d.delta * n % EVM.modulus
  refine EVM.Storage.join q ?_
  refine EVM.Storage.first (g := 3) (b := ⟨32,d.delta::n::tail,i.data⟩) (t := st.touch 0) ?_ (by simp [tail]) ?_
  · rw [← d.readDelta]; rfl
  refine EVM.Storage.first (g := 5) (b := ⟨33,x::tail,i.data⟩) (t := st.touch 0) rfl (by simp [tail]) ?_
  refine EVM.Storage.first (g := 3) (b := ⟨54,d.base::x::tail,i.data⟩) (t := st.touch 0) ?_ (by simp [tail]) ?_
  · rw [← d.readBase]; rfl
  exact EVM.Storage.one rfl (by simp)

theorem prepare (loaded : j.ledger.code f.codeAt = d.runtime) :
    Straight (start j f) (prepareFee j f) (before d j f) := by
  have args : EVM.Path (image (start j f)) (Pure.input f) {} 6 ⟨3,[0,0,f.data.length],[]⟩ := by
    rw [show image (start j f) = d.runtime from loaded]
    refine EVM.Path.first (g := 2) (b := ⟨1,[f.data.length],[]⟩) rfl (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨2,[0,f.data.length],[]⟩) rfl (by simp) ?_
    exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)
  let p := next (start j f) 6 ⟨3,[0,0,f.data.length],[]⟩ j
  have left := (Straight.plain (p := start j f) args).trans (copied (f := f) p rfl rfl loaded)
  let q := next p (copyFee f.data) ⟨4,[],f.data⟩ j
  have addr := addressPath d (Pure.input f) (Execution.context j f) (project j f.owner)
  rw [← loaded] at addr
  have mid := left.trans (Straight.storage (p := q) addr)
  let r := applyStorage q (11 + EVM.Storage.sloadCost (j.warmSlot f.owner 0) + 14)
    ⟨55,[d.word ((project j f.owner).current 0),0,f.data.length,0,32],f.data⟩ (localState j f)
  have op : opcode r = 0x5a := by rw [opcode,show image r = d.runtime from loaded]; rfl
  have finish := mid.trans (Straight.single (step_gas op) (by decide) (by exact (show 6 ≤ 1024 by decide)))
  simp only [p,q,applyStorage,next,start,project,Nat.sub_sub] at finish
  exact finish

end Hence.Upgrade.Proxy
