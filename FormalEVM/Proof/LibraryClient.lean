import FormalEVM.Proof.LibraryCall
import FormalEVM.Proof.MemOps
import FormalEVM.Proof.LibraryPaths
import FormalEVM.Proof.Steps
import FormalEVM.World.Gate

/-! Client of a single pure method from a separately installed library.
    The client has its own closed ABI. Other library entry points are
    rejected locally, without observable calls. -/
namespace FormalEVM.Proof.LibraryClient
open World World.Execution
open Steps (push1 push4 push20 conditional)
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

/-- The ABI size sent to the callee can be smaller than the copy used
    to reserve the output buffer. Both widths are literal PUSH1 arguments. -/
structure Widths where
  wire : UInt8
  buffer : UInt8
  deriving DecidableEq, Repr

/-- The short variant is only used after proving an exact return width.
    The general ABI adapter checks the return width on every success. -/
def sized (widths : Widths) (guarded : Bool) (sig : Nat) (a : Address) : Bytes :=
  [0x60,widths.wire,0x36,0x10,0x34,0x17,0x5f,0x35,0x60,224,0x1c,0x63] ++ EVM.write 4 sig ++
  [0x18,0x17,0x60,if guarded then 63 else 58,0x57,0x60,widths.buffer,0x5f,0x5f,0x37,0x60,32,0x5f,0x60,widths.wire,0x5f,0x73] ++
  EVM.write 20 a.val ++ (0x5a :: 0xfa :: if guarded then
    [0x3d,0x60,31,0x10,0x16,0x60,67,0x57,0x5b,0x5f,0x5f,0xfd,0x5b,0x60,32,0x5f,0xf3]
    else [0x60,62,0x57,0x5b,0x5f,0x5f,0xfd,0x5b,0x60,32,0x5f,0xf3])

def pairWidths : Widths := ⟨68,68⟩

abbrev handler := sized pairWidths
abbrev runtime := handler false
abbrev guardedRuntime := handler true

def allowed (widths : Widths) (sig : Nat) (i : EVM.Input) :=
  (i.value = 0 ∧ widths.wire.toNat ≤ i.data.length) ∧ EVM.read 4 i.data = sig

instance (w : Widths) (sig : Nat) (i : EVM.Input) : Decidable (allowed w sig i) := by
  unfold allowed
  infer_instance

def accepts (sig : Nat) (i : EVM.Input) := LibraryABI.allowed i ∧ EVM.read 4 i.data = sig
instance (sig : Nat) (i : EVM.Input) : Decidable (accepts sig i) := by unfold accepts; infer_instance

variable {sig : Nat} {a : Address} {j : State} {f : Frame}
theorem jumps : EVM.jumpdests (runtime sig a) = [62,58] := rfl

variable {guarded : Bool}
theorem guardedJumps : EVM.jumpdests (guardedRuntime sig a) = [67,63] := rfl

variable {w : Widths}
theorem sizedJumps : EVM.jumpdests (sized w true sig a) = [67,63] := rfl

private theorem readID (bound : sig < 2^32) : EVM.read 4 ((sized w guarded sig a).drop 12) = sig := by
  have split : (sized w guarded sig a).drop 12 = EVM.write 4 sig ++ (sized w guarded sig a).drop 16 := rfl
  rw [split,Inline.read_prefix,EVM.read_write,Nat.mod_eq_of_lt bound]

private theorem readLink : EVM.read 20 ((sized w guarded sig a).drop 33) = a.val := by
  have split : (sized w guarded sig a).drop 33 = EVM.write 20 a.val ++ (sized w guarded sig a).drop 53 := rfl
  rw [split,Inline.read_prefix,EVM.read_write,Nat.mod_eq_of_lt a.isLt]

open EVM (read flag)
private theorem gate (i : EVM.Input) (bound : sig < 2^32) :
    EVM.Path (sized w guarded sig a) i {} 46 ⟨if allowed w sig i then 21 else if guarded then 63 else 58,[],[]⟩ := by
  let short := flag (i.data.length < w.wire.toNat)
  let bad := i.value ||| short
  let mismatch := sig ^^^ read 4 i.data
  have eq : mismatch ||| bad = 0 ↔ allowed w sig i := by
    rw [Nat.or_eq_zero_iff]
    have q : bad = 0 ↔ (i.value = 0 ∧ w.wire.toNat ≤ i.data.length) := by
      simp only [bad,short,Nat.or_eq_zero_iff,flag_zero,Nat.not_lt]
    unfold mismatch
    rw [q,xor_zero]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  refine EVM.Path.first (g := 3) (b := ⟨2,[w.wire.toNat],[]⟩) (push1 rfl (by change w.wire.toNat * 1 + 0 = _; simp)) (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨3,[i.data.length,w.wire.toNat],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨4,[short],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨5,[i.value,short],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨6,[bad],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨7,[0,bad],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨8,[read 32 i.data,bad],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨10,[224,read 32 i.data,bad],[]⟩) (push1 rfl rfl) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨11,[read 4 i.data,bad],[]⟩)
    (by rw [← EVM.selector]; rfl) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨16,[sig,read 4 i.data,bad],[]⟩)
    (push4 rfl (readID bound)) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨17,[mismatch,bad],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨18,[mismatch ||| bad],[]⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨20,[if guarded then 63 else 58,mismatch ||| bad],[]⟩)
    (push1 rfl (by cases guarded <;> rfl)) (by simp) ?_
  simp only [← eq]
  have destination : (if guarded then 63 else 58) ∈ EVM.jumpdests (sized w guarded sig a) := by
    cases guarded
    · change 58 ∈ ([62,58] : List Nat)
      decide
    · rw [sizedJumps]
      decide
  exact EVM.Path.first (g := 10) (conditional rfl destination) (by simp) (.refl _)

def prepared (j : State) (f : Frame) (a : Address) : Process :=
  { env := {f with gas := f.gas - 89}, journal := j
    cpu := ⟨54,[f.gas-89,a.val,0,68,0,32],EVM.put [] 0 (EVM.slice f.data 0 68)⟩ }

private theorem load (i : EVM.Input) (m : Bytes) :
    EVM.Path (sized w guarded sig a) i ⟨26,[],m⟩ 13 ⟨53,[a.val,0,w.wire.toNat,0,32],m⟩ := by
  refine EVM.Path.first (g := 3) (b := ⟨28,[32],m⟩) (push1 rfl rfl) (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨29,[0,32],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨31,[w.wire.toNat,0,32],m⟩) (push1 rfl (by change w.wire.toNat * 1 + 0 = _; simp)) (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨32,[0,w.wire.toNat,0,32],m⟩) rfl (by simp) ?_
  exact EVM.Path.first (g := 3) (push20 rfl readLink) (by simp) (.refl _)

def copyCost (w : Widths) : Nat :=
  3 + 3 * EVM.words w.buffer.toNat + EVM.expand [] 0 w.buffer.toNat

def setup (w : Widths) : Nat := 53 + copyCost w + 13

def probe (w : Widths) (j : State) (f : Frame) (a : Address) : Process :=
  { env := {f with gas := f.gas - setup w}, journal := j
    cpu := ⟨53,[a.val,0,w.wire.toNat,0,32],EVM.put [] 0 (EVM.slice f.data 0 w.buffer.toNat)⟩ }

theorem probePath (bound : sig < 2^32) (accepted : allowed w sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = sized w guarded sig a) :
    Gate.Linear (start j f) (setup w) (probe w j f a) := by
  have first : EVM.Path (image (start j f)) (Pure.input f) {} 53 ⟨25,[0,0,w.buffer.toNat],[]⟩ := by
    rw [show image (start j f) = sized w guarded sig a from installed]
    have h := gate (w := w) (guarded := guarded) (a := a) (Pure.input f) bound
    rw [ite_eq_left accepted] at h
    refine EVM.Path.trans h (extra := 7) ?_
    refine EVM.Path.first (g := 3) (b := ⟨23,[w.buffer.toNat],[]⟩) (push1 rfl (by change w.buffer.toNat * 1 + 0 = _; simp)) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨24,[0,w.buffer.toNat],[]⟩) rfl (by simp) ?_
    exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)
  let p := next (start j f) 53 ⟨25,[0,0,w.buffer.toNat],[]⟩ j
  let mem := EVM.put [] 0 (EVM.slice f.data 0 w.buffer.toNat)
  let q := next p (copyCost w) ⟨26,[],mem⟩ j
  have copied : Gate.Linear p (copyCost w) q := by
    have op : step p = copy p f.data 0 0 w.buffer.toNat [] := by
      rw [step,EVM.Storage.step,EVM.step,show image p = sized w guarded sig a from installed]
      change extra p = _
      rw [extra,show image p = sized w guarded sig a from installed]
      rfl
    apply Gate.Linear.step _ (by unfold copyCost; omega) (by simp)
    rw [op,copy]
    rw [show p.cpu.memory = [] by rfl]
    split
    next low => rw [Execution.advance,ite_eq_left (.inl low)]
    next => rfl
  have h := load (w := w) (guarded := guarded) (sig := sig) (a := a) (Pure.input f) mem
  rw [← installed] at h
  have endPath := ((Gate.Linear.pure (p := start j f) first).trans copied).trans
    (Gate.Linear.pure (p := q) h)
  simp only [q,p,next,start,Nat.sub_sub] at endPath
  exact endPath

theorem prepareHandler (bound : sig < 2^32) (accepted : accepts sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = handler guarded sig a) :
    Straight (start j f) 89 (prepared j f a) := by
  have prefixPath := probePath (w := pairWidths) (guarded := guarded) (a := a)
    (f := f) (j := j) bound accepted installed
  let t := probe pairWidths j f a
  have op : opcode t = 0x5a := by rw [opcode,show image t = handler guarded sig a from installed]; rfl
  have endPath := prefixPath.straight.trans (Straight.single (step_gas op) (by decide)
      (show 6 ≤ 1024 by decide))
  simp only [probe,next,Nat.sub_sub] at endPath
  exact endPath

theorem prepare (bound : sig < 2^32) (accepted : accepts sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = runtime sig a) :
    Straight (start j f) 89 (prepared j f a) :=
  prepareHandler bound accepted installed


def refuse (j : State) (gas fee : Nat) (seen : List Observation) : Outcome :=
  if gas < fee then ⟨j,.exception,0,seen⟩ else ⟨j,.reverted [],gas-fee,seen⟩

private theorem deny (m : Bytes) (i : EVM.Input) :
    EVM.Path (runtime sig a) i ⟨58,[],m⟩ 5 ⟨61,[0,0],m⟩ := by
  refine EVM.Path.first (g := 1) (b := ⟨59,[],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨60,[0],m⟩) rfl (by simp) ?_
  exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)

private theorem refused {p : Process} {g : Nat} {m : Bytes}
    (loaded : image p = runtime sig a)
    (path : EVM.Path (runtime sig a) (Pure.input p.env) p.cpu g ⟨61,[0,0],m⟩) :
    eval j p = some (refuse j p.env.gas g p.observations) := by
  rw [← loaded] at path
  have s := Straight.plain (p := p) path
  unfold refuse
  split
  next low => exact s.low low j
  next enough =>
    let q := next p g ⟨61,[0,0],m⟩ p.journal
    have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 true [] := by
      rw [show image q = runtime sig a from loaded]
      rfl
    exact s.path (by omega) j _ (Execution.halt (halt_pure stop (Nat.zero_le _)) j)

theorem invalid (bound : sig < 2^32) (bad : ¬accepts sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = runtime sig a) :
    eval j (start j f) = some (refuse j f.gas 51 []) := by
  have h := gate (w := pairWidths) (guarded := false) (a := a) (Pure.input f) bound
  rw [ite_eq_right (show ¬allowed pairWidths sig (Pure.input f) from bad)] at h
  exact refused (p := start j f) (a := a) (sig := sig) installed (h.trans (deny _ _))

theorem sizedInvalid (bound : sig < 2^32) (bad : ¬ allowed w sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = sized w true sig a) :
    eval j (start j f) = some (refuse j f.gas 51 []) := by
  have h := gate (w := w) (guarded := true) (a := a) (Pure.input f) bound
  rw [ite_eq_right bad] at h
  have path : EVM.Path (sized w true sig a) (Pure.input f) ⟨63,[],[]⟩ 5 ⟨66,[0,0],[]⟩ := by
    refine EVM.Path.first (g := 1) (b := ⟨64,[],[]⟩) rfl (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨65,[0],[]⟩) rfl (by simp) ?_
    exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)
  have full := EVM.Path.trans h path
  rw [← installed] at full
  have s := Straight.plain (p := start j f) full
  unfold refuse
  split
  next low => exact s.low low j
  next enough =>
    let q := next (start j f) 51 ⟨66,[0,0],[]⟩ j
    have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 true [] := by
      rw [show image q = sized w true sig a from installed]
      rfl
    exact s.path (show 51 ≤ f.gas by omega) j _ (Execution.halt (halt_pure stop (Nat.zero_le _)) j)

theorem guardedInvalid (bound : sig < 2^32) (bad : ¬ accepts sig (Pure.input f))
    (installed : j.ledger.code f.codeAt = guardedRuntime sig a) :
    eval j (start j f) = some (refuse j f.gas 51 []) :=
  sizedInvalid (w := pairWidths) bound bad installed

def finish (entry post : State) (gas : Nat) (ok : Bool) (data : Bytes) (seen : List Observation) :
    Outcome :=
  if ok then
    if gas < 19 then ⟨entry,.exception,0,seen⟩ else ⟨post,.returned data,gas-19,seen⟩
  else refuse entry gas 18 seen

private theorem reject (m : Bytes) (i : EVM.Input) :
    EVM.Path (runtime sig a) i ⟨55,[0],m⟩ 18 ⟨61,[0,0],m⟩ := by
  refine EVM.Path.first (g := 3) (b := ⟨57,[62,0],m⟩) (push1 rfl rfl) (by simp) ?_
  exact EVM.Path.first (g := 10) (conditional rfl (by rw [jumps]; decide)) (by simp) (deny _ _)

private theorem accept (m : Bytes) (i : EVM.Input) :
    EVM.Path (runtime sig a) i ⟨55,[1],m⟩ 19 ⟨66,[0,32],m⟩ := by
  refine EVM.Path.first (g := 3) (b := ⟨57,[62,1],m⟩) (push1 rfl rfl) (by simp) ?_
  refine EVM.Path.first (g := 10) (b := ⟨62,[],m⟩) (conditional rfl (by rw [jumps]; decide)) (by simp) ?_
  refine EVM.Path.first (g := 1) (b := ⟨63,[],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨65,[32],m⟩) (push1 rfl rfl) (by simp) ?_
  exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)

theorem echo (m data : Bytes) (size : data.length = 32) :
    EVM.expand (EVM.put m 0 (data.take 32)) 0 32 = 0 ∧
    EVM.slice (EVM.put m 0 (data.take 32)) 0 32 = data := by
  rw [List.take_of_length_le (Nat.le_of_eq size)]
  have ne : data.isEmpty = false := by cases data <;> simp_all
  have len : 0+32 ≤ (EVM.put m 0 data).length := by simp [EVM.put,ne,size,EVM.slice]
  rw [EVM.paidMemory len,EVM.sliceTaken len,List.drop_zero]
  have take : (data ++ m.drop data.length).take 32 = data :=
    by simpa only [size] using (List.take_left (l₁ := data) (l₂ := m.drop data.length))
  simpa [EVM.put,ne,EVM.slice] using take

theorem result {p : Process} {m data : Bytes} {ok : Bool}
    (loaded : image p = runtime sig a)
    (atPc : p.cpu = ⟨55,[if ok then 1 else 0],EVM.put m 0 (data.take 32)⟩)
    (width : ok = true → data.length = 32) :
    eval j p = some (finish j p.journal p.env.gas ok data p.observations) := by
  cases ok
  · apply refused loaded
    rw [atPc]
    exact reject _ _
  · have h := accept (sig := sig) (a := a) (EVM.put m 0 (data.take 32)) (Pure.input p.env)
    simp only [ite_true] at atPc
    rw [← loaded,← atPc] at h
    have s := Straight.plain (p := p) h
    simp only [finish,ite_true]
    split
    next low => exact s.low low j
    next enough =>
      let q := next p 19 ⟨66,[0,32],EVM.put m 0 (data.take 32)⟩ p.journal
      have stop : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 false data := by
        rw [show image q = runtime sig a from loaded]
        change EVM.Action.halt (EVM.expand (EVM.put m 0 (data.take 32)) 0 32) false
          (EVM.slice (EVM.put m 0 (data.take 32)) 0 32) = _
        rw [(echo m _ (width rfl)).1,(echo m _ (width rfl)).2]
      exact s.path (by omega) j _ (Execution.halt (halt_pure stop (Nat.zero_le _)) j)


theorem readTake {n k : Nat} {xs : Bytes} (fit : n ≤ k) :
    read n (xs.take k) = read n xs := by
  induction n generalizing xs k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases xs with
      | nil => rfl
      | cons u us =>
        simp only [List.take_succ_cons,EVM.read,List.headD_cons,List.tail_cons,ih (by omega : n ≤ k)]

variable {lib : DSL.Contract} {init rt : Bytes} {base total : Nat} {early unknown : EVM.Input → Nat}
    {rs : List LibraryABI.Row} {r : LibraryABI.Row}

private theorem truncate (row : LibraryABI.Entry lib rs r) (i : EVM.Input) (hit : accepts r.id i) :
    LibraryABI.invoice rs early unknown (LibraryCall.args i.data) = LibraryABI.charge r i := by
  have cut : (LibraryCall.args i.data).data = i.data.take 68 := by
    unfold LibraryCall.args
    rw [EVM.sliceTaken (show 0 + 68 ≤ i.data.length from hit.1.2),List.drop_zero]
  have valid : LibraryABI.allowed (LibraryCall.args i.data) :=
    ⟨rfl,by rw [LibraryCall.args_length]; exact Nat.le_refl _⟩
  rw [LibraryABI.invoice,ite_eq_left valid,cut,readTake (by decide : 4 ≤ 68),hit.2,row.identified]
  change LibraryABI.charge r (LibraryCall.args i.data) = _
  unfold LibraryABI.charge output x y
  rw [cut,List.drop_take,List.drop_take,readTake (by decide : 32 ≤ 68-4),
    readTake (by decide : 32 ≤ 68-36)]

def report (r : LibraryABI.Row) (a : Address) (j : State) (f : Frame) : Outcome :=
  if accepts r.id (Pure.input f) then
    let p := prepared j f a
    if f.gas < 89 ∨ p.env.gas < LibraryCall.fee p a then ⟨j,.exception,0,[]⟩
    else
      let res := LibraryCall.reply p a f.data (LibraryABI.charge r (Pure.input f))
      finish j (j.touch a) (p.env.gas - res.paid) res.success res.output res.observed
  else refuse j f.gas 51 []

private theorem width (p : Process) (a : Address) (data : Bytes) (i : EVM.Input) :
    let res := LibraryCall.reply p a data (LibraryABI.charge r i)
    res.success = true → res.output.length = 32 := by
  unfold LibraryABI.charge
  cases output r.method i <;> dsimp only [LibraryCall.reply] <;> split <;> simp
  all_goals split <;> simp

theorem execute (cert : LibraryABI.Certified lib init rt base total early unknown rs) (mem : r ∈ rs)
    (ordinary : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = runtime r.id a)
    (native : Calls.precompile a = false) (installed : j.ledger.code a = rt) :
    run j f = some (report r a j f) := by
  have row := cert.checked r mem
  have bound : r.id < 2^32 := row.selectorID ▸ EVM.methodID_lt _
  apply run_of_path ordinary (Path.refl _)
  unfold report
  split
  next hit =>
    have boot := prepare bound hit loaded
    let p := prepared j f a
    have op : (image p)[p.cpu.pc]? = some 0xfa := by
      rw [show image p = runtime r.id a from loaded]
      rfl
    have stk : p.cpu.stack = [p.env.gas,a.val,0,68,0,32] := rfl
    have arg : p.cpu.memory = LibraryCall.mem f.data := rfl
    dsimp only
    split
    next low =>
      rcases low with low | low
      · exact boot.low low j
      · by_cases enough : f.gas < 89
        · exact boot.low enough j
        · exact boot.path (Nat.le_of_not_gt enough) j _ (LibraryCall.short op stk arg low j)
    next paid =>
      have room := Nat.le_of_not_gt (fun h => paid (Or.inl h))
      have fee := Nat.le_of_not_gt (fun h => paid (Or.inr h))
      have sub := LibraryCall.checked cert op stk arg native installed fee
      have bill := truncate (early := early) (unknown := unknown) row (Pure.input f) hit
      change LibraryABI.invoice rs early unknown (LibraryCall.args f.data) = _ at bill
      rw [bill] at sub
      let b := LibraryABI.charge r (Pure.input f)
      let q := LibraryCall.next p a f.data b
      have post : image q = runtime r.id a := loaded
      apply ((boot.path room).trans sub) j
      exact result (p := q) (m := LibraryCall.buffer f.data) (data := (LibraryCall.reply p a f.data b).output)
        (ok := (LibraryCall.reply p a f.data b).success) post rfl (width p a f.data (Pure.input f))
  next miss => exact invalid bound miss loaded

end FormalEVM.Proof.LibraryClient
