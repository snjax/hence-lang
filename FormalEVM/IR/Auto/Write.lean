import FormalEVM.IR.Auto.Suffix
import FormalEVM.IR.Auto.Trace
import FormalEVM.Proof.MemOps
import FormalEVM.Proof.Steps

/-! Replay of local effects after the dispatcher has ruled out reentry.
The lifter supplies a tree of instruction boundaries. Both successors of a
conditional must refine the same postcondition. -/
namespace FormalEVM.IR.Auto.FrameProof
open World World.Execution EVM
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

/-- Journal at an interior point. All effects stay local to the storage owner.
    The modifier is independent of the current code address (delegate calls). -/
def inside (held : Bool) (j : State) (f : World.Frame) (t : Storage.State) :=
  patch (writeTransient j f.owner 0 (if held then 1 else 0)) f.owner t

abbrev LocalPost := Bool → Storage.State → Prop
def observeLocal (j : State) (f : World.Frame) (Q : LocalPost) : Post :=
  fun r k => ∃ t, k = patch j f.owner t ∧ Q r t

variable {held ack : Bool} {j : State} {f : World.Frame} {pc : Nat} {xs : List Nat}
    {t : Storage.State} {Q : LocalPost}

theorem idleSlot (free : j.ledger.state.transient f.owner 0 = 0) :
    writeTransient j f.owner 0 0 = j := by
  have same : (fun a k => if a = f.owner ∧ k = 0 then 0 else
      j.ledger.state.transient a k) = j.ledger.state.transient := by
    funext a k
    split
    · next h => rw [h.1,h.2,free]
    · rfl
  simp only [writeTransient,same]

def At (j : State) (f : World.Frame) (pc : Nat) (xs : List Nat) (t : Storage.State)
    (Q : LocalPost) (held : Bool) (ack : Bool := false) (denial : EVM.Bytes := []) :=
  Suffix j f ⟨pc,xs,[]⟩ (inside held j f t) (observeLocal j f Q) ack denial

theorem At.localOp {next g v : Nat} {ys : List Nat} {u : Storage.State}
    (tail : At j f next ys u Q held ack)
    (op : Storage.step (j.ledger.code f.codeAt) (Pure.input f) (context j f) ⟨pc,xs,[]⟩ t =
      .next g v ⟨next,ys,[]⟩ u)
    (pos : 0 < g) (room : ys.length ≤ 1024) : At j f pc xs t Q held ack := by
  apply Suffix.localStep (j := inside held j f t) (f := f) (s := t) (t := u) _ (project_patch _ _ _) op pos room
  unfold inside
  rw [patch_patch]
  exact tail

theorem At.pureOp {next g : Nat} {ys : List Nat}
    (tail : At j f next ys t Q held ack)
    (op : EVM.step (j.ledger.code f.codeAt) (Pure.input f) ⟨pc,xs,[]⟩ =
      .next g ⟨next,ys,[]⟩)
    (pos : 0 < g) (room : ys.length ≤ 1024) : At j f pc xs t Q held ack :=
  tail.localOp (Storage.step_next op) pos room

theorem At.revert (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (lim : xs.length ≤ 1022) (post : Q true (project j f.owner)) : At j f pc xs t Q held ack := by
  apply Suffix.pure (j := inside held j f t) (f := f) _ (h.path (Pure.input f) xs [] lim)
  apply terminal (r := true)
  · change EVM.step (j.ledger.code f.codeAt) _ _ = _
    simp only [EVM.step,h.revert]
    rfl
  · exact ⟨_,(patch_project _ _).symm,post⟩

def replyOps (ack : Bool) : List Region.Insn :=
  if ack then [.lit 1 1,.op 95,.op 82,.lit 1 32,.op 95,.op 243] else [.op 0]

/-- Return a single true word even when LOG left other data in memory.
The MSTORE pays for expansion. The subsequent RETURN never does. -/
theorem replyLocal {mem : EVM.Bytes}
    (ok : Region.sees (j.ledger.code f.codeAt) pc (replyOps ack) = true)
    (lim : xs.length ≤ 1022) (post : Q false t) :
    Suffix j f ⟨pc,xs,mem⟩ (patch j f.owner t) (observeLocal j f Q) ack := by
  cases ack
  · simp only [replyOps, Bool.false_eq_true, ite_false, Region.sees, and_true,
      Bool.and_eq_true, decide_eq_true_eq] at ok
    apply terminal (r := false)
    · change EVM.step (j.ledger.code f.codeAt) _ _ = _
      simp only [EVM.step,ok]; rfl
    · exact ⟨t,rfl,post⟩
  simp only [replyOps,ite_true,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨⟨one,lit⟩,off,store,⟨size,len⟩,base,ret⟩ := ok
  let m := put mem 0 (EVM.write 32 1)
  have path : EVM.Path (j.ledger.code f.codeAt) (Pure.input f) ⟨pc,xs,mem⟩
      (3+(2+((3+expand mem 0 32)+(3+(2+0))))) ⟨pc+7,0::32::xs,m⟩ := by
    refine .cons (Proof.Steps.push1 one lit) (by simp; omega) ?_
    refine .cons (b := ⟨pc+3,0::1::xs,mem⟩) (by simp only [EVM.step,off]) (by simp; omega) ?_
    refine .cons (b := ⟨pc+4,xs,m⟩) (by simp only [EVM.step,store]; rfl) (by simp; omega) ?_
    refine .cons (Proof.Steps.push1 size len) (by simp; omega) ?_
    exact .cons (b := ⟨pc+7,0::32::xs,m⟩) (by simp only [EVM.step,base]) (by simp; omega) (.refl _)
  apply Suffix.pure (j := patch j f.owner t) (f := f) _ path
  apply terminal (r := false)
  · have written : m = EVM.write 32 1 ++ mem.drop 32 := by
      simp only [m,put,show (EVM.write 32 1).isEmpty = false from rfl,Bool.false_eq_true,ite_false,
        write_length,Nat.zero_add]
      rfl
    have fits : 0 + 32 ≤ m.length := by simp [written,write_length]
    change EVM.step (j.ledger.code f.codeAt) _ _ = _
    simp only [EVM.step,ret,paidMemory fits,sliceTaken fits,List.drop_zero]
    rw [written]
    have take : (EVM.write 32 1 ++ mem.drop 32).take (EVM.write 32 1).length = EVM.write 32 1 := List.take_left
    rw [write_length] at take
    rw [take]
    rfl
  · exact ⟨t,rfl,post⟩

/-- A call-free flow can leave the already free slot untouched. Certificates
    for earlier images still require the release on every successful exit. -/
def finishOps (held : Bool) (ack : Bool := false) : List Region.Insn :=
  if held then .op 95 :: .op 95 :: .op 93 :: replyOps ack else replyOps ack

theorem finishLocal {mem : EVM.Bytes}
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : Region.sees (j.ledger.code f.codeAt) pc (finishOps held ack) = true)
    (lim : xs.length ≤ 1022) (post : Q false t) :
    Suffix j f ⟨pc,xs,mem⟩ (inside held j f t) (observeLocal j f Q) ack := by
  cases held
  · simp only [inside, Bool.false_eq_true, ite_false, idleSlot free]
    exact replyLocal ok lim post
  simp only [finishOps, ite_true, Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  have release : Gate.Release (j.ledger.code f.codeAt) pc := ⟨ok.1,ok.2.1,ok.2.2.1⟩
  let k := writeTransient (inside true j f t) f.owner 0 0
  have restored : k = patch j f.owner t := by
    change patch (writeTransient (writeTransient j f.owner 0 1) f.owner 0 0) f.owner t = _
    rw [Gate.restored free]
  apply Suffix.straight (b := ⟨pc+3,xs,mem⟩) (k := k) (cost := 104)
  · rw [restored]
    exact replyLocal ok.2.2.2 lim post
  · intro gas
    exact Gate.Release.path_rw (p := proc f ⟨pc,xs,mem⟩ (inside true j f t) gas) release lim rw

theorem At.store {key val : Nat} (rw : f.readOnly = false)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 85) (lim : xs.length ≤ 1024)
    (tail : At j f (pc+1) xs (t.store (context j f) key val) Q held ack) :
    At j f pc (key::val::xs) t Q held ack := by
  refine tail.localOp (g := Storage.sstoreCost (t.warm key) ((context j f).original key)
    (t.current key) val) (v := 2301) ?_ ?_ lim
  · simp only [Storage.step,EVM.step,op]
    change (if f.readOnly then _ else _) = _
    rw [ite_eq_right (by simp [rw])]
  · unfold Storage.sstoreCost
    repeat' first | split | decide

theorem At.clock (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 66)
    (lim : xs.length < 1024)
    (tail : At j f (pc+1) (j.ledger.state.timestamp.val::xs) t Q held ack) : At j f pc xs t Q held ack := by
  apply Suffix.single (cost := 2) (guard := 0) tail
  · intro gas
    exact step_timestamp op
  · decide
  · exact Nat.succ_le_iff.mpr lim

end FormalEVM.IR.Auto.FrameProof
