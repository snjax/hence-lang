import Hence.Upgrade.Proxy.Execute
import Hence.World.Watched

namespace Hence.Upgrade.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 5000
set_option maxHeartbeats 550000

variable {d : Addresses} {j : State} {f : Frame} {p q : Process} {a : Outcome}
  {policy : Inspection}

/-- A prefix of ordinary steps. Unlike extensional `Execution.Path` this
    transports an inspection policy over *all* intermediate call boundaries. -/
private inductive Silent : Process → Process → Prop
  | nil (p : Process) : Silent p p
  | cons {p q r : Process} (move : step p = .next q) (rest : Silent q r) : Silent p r

private theorem Silent.trans {r : Process} (first : Silent p q) (second : Silent q r) :
    Silent p r := by
  induction first with
  | nil => exact second
  | cons move _ ih => exact .cons move (ih second)

private theorem Silent.watch (h : Silent p q) : Watched policy j p a ↔ Watched policy j q a := by
  induction h with
  | nil => rfl
  | cons move _ ih =>
    rw [← ih]
    refine ⟨?_,.next move⟩
    intro tree
    cases tree with
    | halt op | enter op => rw [move] at op; contradiction
    | next op tail => rw [move] at op; cases op; exact tail

private theorem silentStep {g : Nat} {b : EVM.Frame} {st : State}
    (move : step p = advance p g 0 b st) (paid : g ≤ p.env.gas)
    (width : b.stack.length ≤ 1024) : Silent p (next p g b st) := by
  exact .cons (by rw [move,advance,ite_eq_right (by omega)]; rfl) (.nil _)

private theorem silentPath {code i e cpu state cost need b s}
    (path : EVM.Storage.Path code i e cpu state cost need b s) (p : Process)
    (loaded : image p = code) (input : Pure.input p.env = i)
    (ctx : Execution.context p.journal p.env = e) (fr : p.cpu = cpu)
    (st : project p.journal p.env.owner = state) (paid : need ≤ p.env.gas) :
    Silent p (applyStorage p cost b s) := by
  induction path generalizing p with
  | refl =>
    rw [← fr,← st]
    simpa [applyStorage] using (show Silent p p from .nil p)
  | @cons a b c _ t u g guard amount required h bounds _ ih =>
    have act : step p = advance p g guard b (patch p.journal p.env.owner t) := by
      rw [step,loaded,input,ctx,fr,st,h]
    let q := applyStorage p g b t
    have first : step p = .next q := by rw [act,advance,ite_eq_right (by omega)]; rfl
    have tail : Silent q (applyStorage q amount c u) := ih q loaded input ctx rfl (project_patch _ _ _)
      (by change required ≤ p.env.gas - g; omega)
    simp only [q,applyStorage_join] at tail
    exact .cons first tail

private theorem copyStep (env : p.env.data = f.data)
    (cpu : p.cpu = ⟨3,[0,0,f.data.length],[]⟩) (loaded : image p = d.runtime)
    (paid : copyFee f.data ≤ p.env.gas) :
    Silent p (next p (copyFee f.data) ⟨4,[],f.data⟩ p.journal) := by
  have op : step p = copy p f.data 0 0 f.data.length [] := by
    rw [step,EVM.Storage.step,EVM.step,loaded,cpu]
    change extra p = _
    rw [extra,loaded,cpu,env]; rfl
  refine silentStep (b := ⟨4,[],f.data⟩) ?_ paid (by simp)
  have data : EVM.put [] 0 (EVM.slice f.data 0 f.data.length) = f.data := by
    simp [EVM.slice,EVM.put]
  simp only [op,copy,cpu,Bool.false_eq_true,↓reduceIte,data]
  unfold copyFee at paid
  exact ite_eq_right (Nat.not_lt_of_ge paid)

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

private theorem silentPrepare (loaded : j.ledger.code f.codeAt = d.runtime)
    (paid : prepareFee j f ≤ f.gas) : Silent (start j f) (before d j f) := by
  unfold prepareFee at paid
  have args : EVM.Storage.Plain d.runtime (Pure.input f) (Execution.context j f) {}
      (project j f.owner) 6 ⟨3,[0,0,f.data.length],[]⟩ (project j f.owner) := by
    refine EVM.Storage.first (g := 2) (b := ⟨1,[f.data.length],[]⟩) (t := project j f.owner)
      rfl (by simp) ?_
    refine EVM.Storage.first (g := 2) (b := ⟨2,[0,f.data.length],[]⟩) (t := project j f.owner)
      rfl (by simp) ?_
    exact EVM.Storage.one rfl (by simp)
  let p := next (start j f) 6 ⟨3,[0,0,f.data.length],[]⟩ j
  have first : Silent (start j f) p := by
    have a := silentPath args (start j f) loaded rfl rfl rfl rfl
      (by change 6 ≤ f.gas; omega)
    simpa only [applyStorage,start,p,next,patch_project] using a
  let q := next p (copyFee f.data) ⟨4,[],f.data⟩ j
  have second : Silent p q := copyStep (p := p) (f := f) rfl rfl loaded
    (by change copyFee f.data ≤ f.gas-6; omega)
  let cost := 11 + EVM.Storage.sloadCost (j.warmSlot f.owner 0) + 14
  let r := applyStorage q cost
    ⟨55,[d.word ((project j f.owner).current 0),0,f.data.length,0,32],f.data⟩ (localState j f)
  have third : Silent q r :=
    silentPath (addressPath d (Pure.input f) (Execution.context j f) (project j f.owner))
      q loaded rfl rfl rfl rfl
      (by change cost ≤ f.gas - 6 - copyFee f.data; unfold cost; omega)
  have op : opcode r = 0x5a := by rw [opcode,show image r = d.runtime from loaded]; rfl
  have tail := silentStep (step_gas op)
    (by change 2 ≤ f.gas-6-copyFee f.data-cost; unfold cost; omega)
    (by exact (show 6 ≤ 1024 by decide))
  have all := first.trans (second.trans (third.trans tail))
  simp only [p,q,r,cost,applyStorage,next,start,project,Nat.sub_sub] at all
  exact all

/-- Every nested entry, even under reverted frames, holds the original
    persistent state and enters exactly the delegated implementation. -/
structure Snapshot (d : Addresses) (j : State) (f : Frame)
    (k : State) (g : Frame) (b : Outcome) : Prop where
  state : k = (ticket d j f).entry
  frame : g = child d j f
  slots : k.ledger.state.current = j.ledger.state.current
  leaf : b.observed = []

theorem initialSlots (d : Addresses) (j : State) (f : Frame) :
    (ticket d j f).entry.ledger.state.current = j.ledger.state.current := by
  change (patch j f.owner (localState j f)).ledger.state.current = _
  funext addr
  change (if addr = f.owner then j.ledger.state.current f.owner else j.ledger.state.current addr) = _
  split <;> simp_all

private theorem observedBound (d : Addresses) (j : State) (f : Frame) (image : Bytes) :
    (expectedCode d j f image).observed.length ≤ 1 := by
  unfold expectedCode
  split
  · simp
  split
  · unfold denied; split <;> simp
  dsimp only
  cases (executeCode d j f image).1 with
  | done fail data left =>
    cases fail <;> simp only [settled,accepted,denied] <;> split <;> simp [seen]
  | _ => simp only [settled,denied]; split <;> simp [seen]

theorem isolated {image : Bytes} (loaded : j.ledger.code f.codeAt = d.runtime)
    (trace : Execution.run j f = some a) (result : a = expectedCode d j f image) :
    Watched (Snapshot d j f) j (start j f) a := by
  have tree := (watchRun (protect := fun _ _ _ => True) (images := j.ledger.code)
    (fun _ _ => trivial) rfl trace).2.1
  have small := observedBound d j f image
  rw [←result] at small
  by_cases low : f.gas < prepareFee j f + fee d j f
  · exact tree.quiet (by rw [result,expectedCode,ite_eq_left low]; rfl)
  by_cases deep : 1024 ≤ j.depth
  · apply tree.quiet
    rw [result,expectedCode,ite_eq_right low,ite_eq_left deep,denied]
    split <;> rfl
  have prepared := silentPrepare loaded (by omega)
  have move := delegateStep loaded
  rw [ite_eq_right (by omega : ¬ f.gas - prepareFee j f < fee d j f),ite_eq_right deep] at move
  obtain ⟨b,ran,idle,childProof,rest⟩ :=
    (prepared.watch.mp tree).single (other := Snapshot d j f) move small
  exact prepared.watch.mpr (.enter move ran ⟨rfl,rfl,initialSlots ..,idle⟩ childProof rest)

end Hence.Upgrade.Proxy
