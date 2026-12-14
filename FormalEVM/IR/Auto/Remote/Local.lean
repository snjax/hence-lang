import FormalEVM.IR.Auto.Remote.Core
import FormalEVM.IR.Auto.Emit

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed WP
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {p : Process} {pc after g guard : Nat} {xs ws ys zs : List Nat}
  {t u : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

private theorem patch_congr {j k : State} (h : j.ledger = k.ledger) (s : Address)
    (u : Storage.State) : (patch j s u).ledger = (patch k s u).ledger := by simp only [patch,h]

theorem Point.patchNext (h : Point j f held pc xs ws t p) :
    Point j f held after ys zs u
      (next p g ⟨after,ys,payload zs⟩ (patch p.journal p.env.owner u)) := by
  constructor
  · unfold next
    rw [h.env]
  · exact h.depth
  · change (patch p.journal p.env.owner u).ledger = _
    rw [h.owner,patch_congr h.ledger,patch_patch]
  · change project (patch p.journal p.env.owner u) _ = _
    rw [h.owner,project_patch]
  · rfl


/-- Local opcode lifting only needs an out-of-gas rule. Its rollback
    snapshot may differ from the ledger at entry to the current segment. -/
structure Transport where
  entry : State
  post : List Observation → Option Outcome → Prop
  low : ∀ obs, post obs (some ⟨entry,.exception,0,obs⟩)

def Through (j : State) (f : World.Frame) (held : Bool) (transport : Transport)
    (pc : Nat) (xs ws : List Nat) (t : Storage.State) :=
  ∀ p, Point j f held pc xs ws t p → Staged j held p →
    transport.post p.observations (eval transport.entry p)

variable {transport : Transport}

theorem At.revert (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (lim : xs.length ≤ 1022) (denied : prog = .fail) : At j f held Q pc xs ws t prog := by
  intro p pt _
  rw [←pt.code] at h
  have path : EVM.Path (image p) (Pure.input p.env) p.cpu 0 ⟨pc,xs,payload ws⟩ := by
    rw [pt.cpu];exact .refl _
  rw [h.eval path lim]
  exact Handles.rejected denied _

private theorem stable {op : Op} {i : Input} {e : Storage.Env}
    (eq : op.exec (words i) i e xs t = some (ys,u)) : u = {t with warm := u.warm} := by
  cases op <;> rcases xs with _|⟨_,_|⟨_,_⟩⟩ <;> simp only [Op.exec] at eq <;>
    (try split at eq) <;> cases eq <;> rfl

theorem Through.localOp (tail : Through j f held transport after ys zs u)
    (op : Storage.step (j.ledger.code f.codeAt) (Pure.input f) (context j f) ⟨pc,xs,payload ws⟩ t =
      .next g guard ⟨after,ys,payload zs⟩ u)
    (stable : held = false → u = {t with warm := u.warm})
    (pos : 0 < g) (room : ys.length ≤ 1024) : Through j f held transport pc xs ws t := by
  intro p h staged
  have eq := step_local (p:=p) (s:=t) (t:=u) (cost:=g) (guard:=guard)
    (b:=⟨after,ys,payload zs⟩) (by rw [h.owner,h.slots]) (by rw [h.code,h.input,h.ctx,h.cpu];exact op)
  by_cases paid : g ≤ p.env.gas ∧ guard ≤ p.env.gas
  · rw [eval_advance eq pos paid.1 paid.2 room]
    refine tail _ h.patchNext ?_
    intro free
    change (patch p.journal p.env.owner u).ledger = _
    rw [h.owner,stable free,←h.slots]
    change (patch p.journal f.owner (project p.journal f.owner)).ledger = _
    rw [patch_project];exact staged free
  · rw [advance,ite_eq_left (by omega)] at eq
    rw [halt eq];exact transport.low _

theorem Through.pureOp (tail : Through j f held transport after ys zs t)
    (op : EVM.step (j.ledger.code f.codeAt) (Pure.input f) ⟨pc,xs,payload ws⟩ =
      .next g ⟨after,ys,payload zs⟩)
    (pos : 0 < g) (room : ys.length ≤ 1024) : Through j f held transport pc xs ws t :=
  tail.localOp (Storage.step_next op) (fun _ => rfl) pos room

theorem Through.envOp (tail : Through j f held transport after ys zs t)
    (op : ∀ p, Point j f held pc xs ws t p →
      Execution.step p = advance p g 0 ⟨after,ys,payload zs⟩ p.journal)
    (pos : 0 < g) (room : ys.length ≤ 1024) : Through j f held transport pc xs ws t := by
  intro p h staged
  have path := Gate.Linear.step (op p h) pos room
  by_cases paid : g ≤ p.env.gas
  · rw [path.paid paid]
    refine tail (next p g ⟨after,ys,payload zs⟩ p.journal) ⟨?_,h.depth,h.ledger,h.slots,rfl⟩ staged
    unfold next
    rw [h.env]
  · rw [path.low (Nat.lt_of_not_le paid)]
    exact transport.low _

theorem Through.self (tail : Through j f held transport (pc+1) (f.owner.val::xs) ws t)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x30) (room : xs.length < 1024) :
    Through j f held transport pc xs ws t := by
  refine tail.envOp (g:=2) ?_ (by decide) room
  intro p h
  have step := step_address (p:=p) (by rw [opcode,h.code,h.cpu]; exact op)
  rw [h.cpu,h.owner] at step
  exact step

theorem Through.mstore {v k : Nat}
    (tail : Through j f held transport (pc+1) xs (putWord ws k v) t)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x52)
    (bound : k ≤ ws.length) (room : xs.length ≤ 1024) :
    Through j f held transport pc (32*k::v::xs) ws t := by
  refine tail.pureOp (g := 3 + expand (payload ws) (32*k) 32) ?_ (by omega) room
  simp only [EVM.step,op,put_word ws k v bound]

theorem Through.emitOp {op : EmitOp} {tail : List Nat → Storage.State → List Nat → Prop}
    (ready : Ready j f held)
    (safe : match op with | .store => held = true | .log _ => False | _ => True)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : op.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val tail xs t ws)
    (cont : ∀ ys u zs, tail ys u zs → Through j f held transport (op.after pc) ys zs u) :
    Through j f held transport pc xs ws t := by
  cases op
  case next op =>
    rw [EmitOp.eval] at proof
    split at proof <;> try contradiction
    next ys u eq =>
      split at proof <;> try contradiction
      next lim =>
        obtain ⟨g,pos,step⟩ := Op.simulateAt (payload ws) (op := op) ok eq
        exact (cont _ _ _ proof).localOp step (fun _ => stable eq) pos lim
  all_goals
    simp only [EmitOp.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    simp only [EmitOp.after] at cont
  case store =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    rw [EmitOp.eval] at proof
    split at proof <;> try contradiction
    have rw := ready.writable safe
    refine (cont _ _ _ proof).localOp (g := Storage.sstoreCost (t.warm k)
      ((context j f).original k) (t.current k) v) (guard := 2301) ?_
      (fun free => by simp [free] at safe) ?_ (by assumption)
    · simp only [Storage.step,EVM.step,ok]
      change (if f.readOnly then _ else _) = _
      rw [ite_eq_right (by simp [rw])]
    · unfold Storage.sstoreCost
      repeat' first | split | decide
  case clock =>
    rw [EmitOp.eval] at proof
    split at proof <;> try contradiction
    refine (cont _ _ _ proof).envOp (g:=2) ?_ (by decide) (by simp;omega)
    intro p h
    have step := step_timestamp (p:=p) (by rw [opcode,h.code,h.cpu];exact ok)
    have tm : p.journal.ledger.state.timestamp = j.ledger.state.timestamp := by
      rw [h.ledger];unfold base;split <;> rfl
    rw [tm,h.cpu] at step
    exact step
  case xor =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    rw [EmitOp.eval] at proof
    split at proof <;> try contradiction
    refine (cont _ _ _ proof).pureOp (g := 3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok]
  case dup n =>
    rw [EmitOp.eval] at proof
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
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      next h =>
        have op := Checked.permute (c := j.ledger.code f.codeAt) (i := World.Pure.input f)
          (m := payload ws) (x := x) (xs := xs) (tail := []) ok.1 ok.2 h.1
        simp only [List.append_nil] at op
        exact (cont _ _ _ proof).pureOp op (by decide) (by rw [List.length_set]; exact h.2)
  case log => contradiction
  case mstore =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    rw [EmitOp.eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,lim⟩ := h
      refine (cont _ _ _ proof).pureOp (g := 3 + expand (payload ws) (32*ws.length) 32) ?_ (by omega) lim
      simp only [EVM.step,ok,payload_store]
  case go d =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,lim⟩ := h
        refine (cont _ _ _ proof).pureOp (g:=8) ?_ (by decide) lim
        simp only [EVM.step,ok.1,ite_eq_left ok.2]



private def action (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Transport :=
  ⟨j,fun obs out => Handles j f held Q obs prog out,fun _ => .exhausted⟩

theorem At.localOp (tail : At j f held Q after ys zs u prog)
    (op : Storage.step (j.ledger.code f.codeAt) (Pure.input f) (context j f) ⟨pc,xs,payload ws⟩ t =
      .next g guard ⟨after,ys,payload zs⟩ u)
    (stable : held = false → u = {t with warm := u.warm})
    (pos : 0 < g) (room : ys.length ≤ 1024) : At j f held Q pc xs ws t prog :=
  Through.localOp (transport:=action j f held Q prog) tail op stable pos room

theorem At.pureOp (tail : At j f held Q after ys zs t prog)
    (op : EVM.step (j.ledger.code f.codeAt) (Pure.input f) ⟨pc,xs,payload ws⟩ =
      .next g ⟨after,ys,payload zs⟩)
    (pos : 0 < g) (room : ys.length ≤ 1024) : At j f held Q pc xs ws t prog :=
  Through.pureOp (transport:=action j f held Q prog) tail op pos room

theorem At.envOp (tail : At j f held Q after ys zs t prog)
    (op : ∀ p, Point j f held pc xs ws t p →
      Execution.step p = advance p g 0 ⟨after,ys,payload zs⟩ p.journal)
    (pos : 0 < g) (room : ys.length ≤ 1024) : At j f held Q pc xs ws t prog :=
  Through.envOp (transport:=action j f held Q prog) tail op pos room

theorem At.self (tail : At j f held Q (pc+1) (f.owner.val::xs) ws t prog)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x30) (room : xs.length < 1024) :
    At j f held Q pc xs ws t prog :=
  Through.self (transport:=action j f held Q prog) tail op room

theorem At.mstore {v k : Nat}
    (tail : At j f held Q (pc+1) xs (putWord ws k v) t prog)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x52)
    (bound : k ≤ ws.length) (room : xs.length ≤ 1024) :
    At j f held Q pc (32*k::v::xs) ws t prog :=
  Through.mstore (transport:=action j f held Q prog) tail op bound room

theorem At.emitOp {op : EmitOp} {tail : List Nat → Storage.State → List Nat → Prop}
    (ready : Ready j f held)
    (safe : match op with | .store => held = true | .log _ => False | _ => True)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : op.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val tail xs t ws)
    (cont : ∀ ys u zs, tail ys u zs → At j f held Q (op.after pc) ys zs u prog) :
    At j f held Q pc xs ws t prog :=
  Through.emitOp (transport:=action j f held Q prog) ready safe ok proof cont

end FormalEVM.IR.Auto.FrameProof.Remote
