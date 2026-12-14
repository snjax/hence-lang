import FormalEVM.IR.Auto.Write

/-! Memory represented by the exact sequence of ABI words written so far.
No serialization happens in the symbolic evaluator until a log is appended.
All rules include the all-gas rollback semantics of FrameProof.Suffix. -/
namespace FormalEVM.IR.Auto.FrameProof
open World World.Execution EVM
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def payload (ws : List Nat) := ws.flatMap (EVM.write 32)

@[simp] theorem payload_size (ws : List Nat) : (payload ws).length = 32*ws.length := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    simp only [payload,List.flatMap_cons,List.length_append,write_length,List.length_cons] at *
    omega

theorem payload_store (ws : List Nat) (v : Nat) :
    put (payload ws) (32*ws.length) (EVM.write 32 v) = payload (ws++[v]) := by
  have full : (EVM.write 32 v).isEmpty = false := rfl
  have emit : payload (ws++[v]) = payload ws ++ EVM.write 32 v := by simp [payload]
  rw [put,full,emit,← payload_size ws]
  generalize payload ws = p
  simp [slice]

def AtMem (j : State) (f : World.Frame) (pc : Nat) (xs : List Nat) (t : Storage.State)
    (ws : List Nat) (Q : LocalPost) :=
  Suffix j f ⟨pc,xs,payload ws⟩ (inside j f t) (observeLocal j f Q)

variable {j : State} {f : World.Frame} {pc : Nat} {xs ws : List Nat}
    {t : Storage.State} {Q : LocalPost}

theorem AtMem.localOp {next g v : Nat} {ys zs : List Nat} {u : Storage.State}
    (tail : AtMem j f next ys u zs Q)
    (op : Storage.step (j.ledger.code f.codeAt) (Pure.input f) (context j f) ⟨pc,xs,payload ws⟩ t =
      .next g v ⟨next,ys,payload zs⟩ u)
    (pos : 0 < g) (room : ys.length ≤ 1024) : AtMem j f pc xs t ws Q := by
  apply Suffix.localStep (j := inside j f t) (f := f) (s := t) (t := u) _ (project_patch _ _ _) op pos room
  unfold inside
  rw [patch_patch]
  exact tail

theorem AtMem.pureOp {next g : Nat} {ys zs : List Nat}
    (tail : AtMem j f next ys t zs Q)
    (op : EVM.step (j.ledger.code f.codeAt) (Pure.input f) ⟨pc,xs,payload ws⟩ =
      .next g ⟨next,ys,payload zs⟩)
    (pos : 0 < g) (room : ys.length ≤ 1024) : AtMem j f pc xs t ws Q :=
  tail.localOp (Storage.step_next op) pos room

theorem AtMem.mstore {val : Nat} (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 82)
    (room : xs.length ≤ 1024) (tail : AtMem j f (pc+1) xs t (ws++[val]) Q) :
    AtMem j f pc (32*ws.length::val::xs) t ws Q := by
  refine tail.pureOp (g := 3 + expand (payload ws) (32*ws.length) 32) ?_ (by omega) room
  simp only [EVM.step,op,payload_store]

def recordLog (t : Storage.State) (e : Storage.Env) (topics ws : List Nat) : Storage.State :=
  { t with logs := t.logs ++ [⟨e.self,topics,payload ws⟩] }

private theorem log_step {img : EVM.Bytes} {e : Storage.Env} {i : Input} {k : Nat}
    (op : (img[pc]?.getD 0).toNat = 160+k) (limit : k ≤ 4)
    (room : k ≤ xs.length) (rw : e.static = false) :
    Storage.step img i e ⟨pc,0::(32*ws.length)::xs,payload ws⟩ t =
      .next (375+375*k+8*(32*ws.length)) 0 ⟨pc+1,xs.drop k,payload ws⟩
        (recordLog t e (xs.take k) ws) := by
  have extra : ∀ a : EVM.Frame, a.pc = pc →
      Storage.step img i e a t = Storage.extra (160+k) e a t := by
    intro a p
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with h|h|h|h|h <;> simp only [Storage.step,EVM.step,p,op,h] <;> rfl
  rw [extra _ rfl,Nat.add_comm 160,← payload_size ws]
  have size : ∀ m : EVM.Bytes, EVM.slice m 0 m.length = m := by intro m; simp [slice]
  simp only [Storage.extra,show 160 ≤ k+160 by omega,show k+160 ≤ 164 by omega,
    and_self,ite_true,Nat.add_sub_cancel,rw,Nat.not_lt.mpr room,decide_false,Bool.or_false,
    Bool.false_eq_true,ite_false,recordLog,size]
  simp [Storage.extend,expand]

theorem AtMem.log {k : Nat} (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 160+k)
    (limit : k ≤ 4) (present : k ≤ xs.length) (room : (xs.drop k).length ≤ 1024)
    (rw : f.readOnly = false)
    (tail : AtMem j f (pc+1) (xs.drop k) (recordLog t (context j f) (xs.take k) ws) ws Q) :
    AtMem j f pc (0::(32*ws.length)::xs) t ws Q :=
  tail.localOp (log_step op limit present rw) (by omega) room

theorem AtMem.store {key val : Nat} (rw : f.readOnly = false)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 85) (room : xs.length ≤ 1024)
    (tail : AtMem j f (pc+1) xs (t.store (context j f) key val) ws Q) :
    AtMem j f pc (key::val::xs) t ws Q := by
  refine tail.localOp (g := Storage.sstoreCost (t.warm key) ((context j f).original key)
    (t.current key) val) (v := 2301) ?_ ?_ room
  · simp only [Storage.step,EVM.step,op]
    change (if f.readOnly then _ else _) = _
    rw [ite_eq_right (by simp [rw])]
  · unfold Storage.sstoreCost
    repeat' first | split | decide

theorem AtMem.clock (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 66)
    (room : (j.ledger.state.timestamp.val::xs).length ≤ 1024)
    (tail : AtMem j f (pc+1) (j.ledger.state.timestamp.val::xs) t ws Q) : AtMem j f pc xs t ws Q := by
  apply Suffix.single (cost := 2) (guard := 0) tail
  · intro gas
    exact step_timestamp op
  · decide
  · exact room

theorem AtMem.revert (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (lim : xs.length ≤ 1022) (post : Q true (project j f.owner)) : AtMem j f pc xs t ws Q := by
  apply Suffix.pure (j := inside j f t) (f := f) _ (h.path (Pure.input f) xs (payload ws) lim)
  apply terminal (r := true)
  · change EVM.step (j.ledger.code f.codeAt) _ _ = _
    simp [EVM.step,h.revert,expand,slice]
  · exact ⟨_,(patch_project _ _).symm,post⟩

theorem AtMem.done (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (release : Gate.Release (j.ledger.code f.codeAt) pc)
    (stop : ((j.ledger.code f.codeAt)[pc+3]?.getD 0).toNat = 0)
    (lim : xs.length ≤ 1022) (post : Q false t) : AtMem j f pc xs t ws Q := by
  let k := writeTransient (inside j f t) f.owner 0 0
  have restored : k = patch j f.owner t := by
    change patch (writeTransient (writeTransient j f.owner 0 1) f.owner 0 0) f.owner t = _
    rw [Gate.restored free]
  apply Suffix.straight (b := ⟨pc+3,xs,payload ws⟩) (k := k) (cost := 104)
  · apply terminal (r := false)
    · change EVM.step (j.ledger.code f.codeAt) _ _ = _
      simp only [EVM.step,stop]
    · exact ⟨t,restored,post⟩
  · intro gas
    exact Gate.Release.path_rw (p := proc f ⟨pc,xs,payload ws⟩ (inside j f t) gas) release lim rw

end FormalEVM.IR.Auto.FrameProof
