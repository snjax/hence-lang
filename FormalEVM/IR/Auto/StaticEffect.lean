import FormalEVM.IR.Auto.Flow

/-! A local method can omit its transient write probe when the checked
instruction path forces a static violation before any normal exit or REVERT.
Use the same image check and stack model as writable replay, including
literal widths, hashes, memory, and concrete jump destinations. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM World.Execution WP
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def EmitOp.writes : EmitOp → Bool
  | .store | .log _ | .logFrom _ _ => true
  | _ => false

def MemoryPath.forcesWrite : MemoryPath → Bool
  | .step op :: ops => op.writes || forcesWrite ops
  | _ => false

def Flow.forcesWrite : Flow → Bool
  | .store _ => true
  | .next _ t | .clock t | .xor t | .go _ t => t.forcesWrite
  | .pre op t => op.writes || t.forcesWrite
  | .emit ops => ops.any EmitOp.writes
  | .memory ops => MemoryPath.forcesWrite ops
  | _ => false

private def Fault (j : State) (f : World.Frame) (pc : Nat) (xs : List Nat)
    (t : Storage.State) (ws : List Nat) :=
  ∀ gas, eval j (proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas) = some ⟨j,.exception,0,[]⟩

variable {ack : Bool} {j : State} {f : World.Frame} {pc : Nat} {xs ws : List Nat}
    {t : Storage.State} {Q : LocalPost}

private theorem Fault.linear {next g : Nat} {ys zs : List Nat} {u : Storage.State}
    (tail : Fault j f next ys u zs)
    (path : ∀ gas, Gate.Linear (proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas) g
      (proc f ⟨next,ys,payload zs⟩ (patch j f.owner u) (gas-g))) :
    Fault j f pc xs t ws := by
  intro gas
  by_cases low : gas < g
  · exact (path gas).low low j
  exact ((path gas).paid (Nat.le_of_not_gt low) j).trans (tail _)

private theorem Fault.localOp {next g : Nat} {ys zs : List Nat} {u : Storage.State}
    (tail : Fault j f next ys u zs)
    (op : Storage.step (j.ledger.code f.codeAt) (World.Pure.input f) (context j f) ⟨pc,xs,payload ws⟩ t =
      .next g 0 ⟨next,ys,payload zs⟩ u)
    (pos : 0 < g) (room : ys.length ≤ 1024) : Fault j f pc xs t ws := by
  apply tail.linear (g := g)
  intro gas
  have advance := step_local (p := proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas)
    (project_patch j f.owner t) op
  simp only [proc,patch_patch] at advance
  exact Gate.Linear.step advance pos room

private theorem Fault.pureOp {next g : Nat} {ys zs : List Nat}
    (tail : Fault j f next ys t zs)
    (op : EVM.step (j.ledger.code f.codeAt) (World.Pure.input f) ⟨pc,xs,payload ws⟩ =
      .next g ⟨next,ys,payload zs⟩)
    (pos : 0 < g) (room : ys.length ≤ 1024) : Fault j f pc xs t ws :=
  tail.localOp (Storage.step_next op) pos room

private theorem Fault.exception
    (op : Storage.step (j.ledger.code f.codeAt) (World.Pure.input f) (context j f)
      ⟨pc,xs,payload ws⟩ t = .exception) : Fault j f pc xs t ws := by
  intro gas
  refine halt (e := .exception) (left := 0)
    (p := proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas) ?_ j
  have h : Storage.step (image (proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas))
      (World.Pure.input { f with gas }) (context (patch j f.owner t) { f with gas })
      ⟨pc,xs,payload ws⟩ (project (patch j f.owner t) f.owner) = .exception := by
    rw [project_patch]; exact op
  simp only [World.Execution.step,proc] at h ⊢
  rw [h]

private theorem Fault.write {k v : Nat}
    (ro : f.readOnly = true)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 85) :
    Fault j f pc (k::v::xs) t ws := by
  have h : Storage.step (j.ledger.code f.codeAt) (World.Pure.input f) (context j f)
      ⟨pc,k::v::xs,payload ws⟩ t = .exception := by
    simp only [Storage.step,EVM.step,op]
    change (if f.readOnly then _ else _) = _
    rw [ite_eq_left ro]
  exact Fault.exception h

private theorem Fault.log {off n k : Nat}
    (ro : f.readOnly = true)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 160+k) (limit : k ≤ 4) :
    Fault j f pc (off::n::xs) t ws := by
  have h : Storage.step (j.ledger.code f.codeAt) (World.Pure.input f) (context j f)
      ⟨pc,off::n::xs,payload ws⟩ t = .exception := by
    have extra : ∀ a : EVM.Frame, a.pc = pc →
        Storage.step (j.ledger.code f.codeAt) (World.Pure.input f) (context j f) a t =
          Storage.extra (160+k) (context j f) a t := by
      intro a p
      have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases cases with h|h|h|h|h <;> simp only [Storage.step,EVM.step,p,op,h] <;> rfl
    rw [extra _ rfl,Nat.add_comm 160]
    simp only [Storage.extra,show 160 ≤ k+160 by omega,show k+160 ≤ 164 by omega,
      and_self,ite_true,context,ro,Bool.true_or]
  exact Fault.exception h

private theorem EmitOp.staticFault {op : EmitOp} {tail : List Nat → Storage.State → List Nat → Prop}
    (ro : f.readOnly = true)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : op.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val tail xs t ws)
    (cont : op.writes = false → ∀ ys u zs, tail ys u zs → Fault j f (op.after pc) ys u zs) :
    Fault j f pc xs t ws := by
  cases op
  case store =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    exact Fault.write ro ok
  case log k | logFrom k =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    exact Fault.log ro ok.1 ok.2
  all_goals specialize cont rfl
  case next op =>
    rw [eval] at proof
    split at proof <;> try contradiction
    next ys u eq =>
      split at proof <;> try contradiction
      next lim =>
        obtain ⟨g,pos,step⟩ := Op.simulateAt (payload ws) (op := op) ok eq
        exact (cont _ _ _ proof).localOp step pos lim
  all_goals
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    simp only [after] at cont
  case clock =>
    rw [eval] at proof
    split at proof <;> try contradiction
    apply (cont _ _ _ proof).linear (g := 2)
    intro gas
    exact Gate.Linear.step (step_timestamp ok) (by decide) (by simp; omega)
  case xor | bor | shl | inv =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    all_goals
      rw [eval] at proof
      split at proof <;> try contradiction
      refine (cont _ _ _ proof).pureOp (g := 3) ?_ (by decide) (by assumption)
      simp only [EVM.step,ok]
  case msize =>
    rw [eval] at proof
    split at proof <;> try contradiction
    exact (cont _ _ _ proof).pureOp (payload_msize ok) (by decide) (by simp; omega)
  case hashPair =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    rcases ws with _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ <;> try contradiction
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,room⟩ := h
      refine (cont _ _ _ proof).localOp (g := 42) ?_ (by decide) (by simp; omega)
      simp only [payload,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact Storage.hashPair ok
  case dup n =>
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      have op := Checked.duplicate (c := j.ledger.code f.codeAt) (i := World.Pure.input f)
        (m := payload ws) (xs := xs) (tail := []) ok.1 ok.2.2 h.1
      simp only [List.append_nil] at op
      exact (cont _ _ _ proof).pureOp op (by decide) (by simp; omega)
  case swap n =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        have op := Checked.permute (c := j.ledger.code f.codeAt) (i := World.Pure.input f)
          (m := payload ws) (x := x) (xs := xs) (tail := []) ok.1 ok.2 h.1
        simp only [List.append_nil] at op
        exact (cont _ _ _ proof).pureOp op (by decide) (by rw [List.length_set]; exact h.2)
  case mstore =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,lim⟩ := h
      refine (cont _ _ _ proof).pureOp (g := 3 + expand (payload ws) (32*ws.length) 32) ?_ (by omega) lim
      simp only [EVM.step,ok,payload_store]
  case go d =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,lim⟩ := h
        apply (cont _ _ _ proof).linear (g := 8)
        intro gas
        exact Gate.Linear.pure (Checked.jump lim ok.1 ok.2)

private theorem Emit.staticFault {ops : Emit}
    (ro : f.readOnly = true)
    (ok : ops.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) false ack pc = true)
    (proof : ops.evalFrom (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val Q xs t ws)
    (forced : ops.any EmitOp.writes = true) : Fault j f pc xs t ws := by
  induction ops generalizing pc xs t ws with
  | nil => contradiction
  | cons op ops ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    refine EmitOp.staticFault (op := op) ro first proof ?_
    intro no _ _ _ h
    exact ih last h (by simpa only [List.any_cons,no,Bool.false_or] using forced)

private theorem MemoryPath.staticFault {ops : MemoryPath}
    (ro : f.readOnly = true)
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) false ack ops pc = true)
    (proof : eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q ops xs t ws)
    (forced : forcesWrite ops = true) : Fault j f pc xs t ws := by
  induction ops generalizing pc xs t ws with
  | nil => contradiction
  | cons op ops ih =>
    cases op <;> try contradiction
    case step op =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
      refine EmitOp.staticFault (op := op) ro first proof ?_
      intro no _ _ _ h
      exact ih last h (by simpa only [forcesWrite,no,Bool.false_or] using forced)

private theorem Flow.fault {tr : Flow}
    (ro : f.readOnly = true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) false ack pc = true)
    (proof : Models j f Q tr xs t) (forced : tr.forcesWrite = true) : Fault j f pc xs t [] := by
  induction tr generalizing pc xs t with
  | done | revert | invoke | «calc» | branch => contradiction
  | emit ops => exact Emit.staticFault ro ok proof forced
  | memory ops => exact MemoryPath.staticFault ro ok proof forced
  | store tail =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    exact Fault.write ro ok.1
  | pre op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    let rest := fun ys u ws => ws = ([] : List Nat) ∧ Models j f Q tail ys u
    refine EmitOp.staticFault (op := op) (tail := rest) ro first proof ?_
    rintro no ys u ws ⟨rfl,h⟩
    exact ih last h (by simpa only [forcesWrite,no,Bool.false_or] using forced)
  | next op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    unfold Models at proof
    rw [eval] at proof
    split at proof <;> try contradiction
    next ys u eq =>
      split at proof <;> try contradiction
      next lim =>
        obtain ⟨g,pos,step⟩ := Op.simulate first eq
        exact (ih last proof forced).localOp step pos lim
  | go d tail ih =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      unfold Models at proof
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,room⟩ := h
        apply (ih ok.2 proof forced).linear (g := 8)
        intro gas
        exact Gate.Linear.pure (Checked.jump room ok.1.1 ok.1.2)
  | xor tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    unfold Models at proof
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof forced).pureOp (g := 3) ?_ (by decide) (by assumption)
    simp only [EVM.step,ok.1]
  | clock tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    unfold Models at proof
    rw [eval] at proof
    split at proof <;> try contradiction
    apply (ih ok.2 proof forced).linear (g := 2)
    intro gas
    exact Gate.Linear.step (step_timestamp ok.1) (by decide) (by simp; omega)

theorem Flow.staticFault {tr : Flow} {c : Bytes} {labels : List Nat}
    (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels) (ro : f.readOnly = true)
    (ok : tr.check c labels false ack pc = true)
    (proof : Models j f Q tr [] (project j f.owner)) (forced : tr.forcesWrite = true) (gas : Nat) :
    World.Execution.eval j (proc f ⟨pc,[],[]⟩ j gas) = some ⟨j,.exception,0,[]⟩ := by
  subst c labels
  have err := Flow.fault ro ok proof forced gas
  rw [patch_project] at err
  exact err

end FormalEVM.IR.Auto.FrameProof
