import Hence.IR.Auto.EmitMemory

/-! Replay a linear, possibly shared event path. The scanner validates each
instruction and jump destination against the image. The evaluator never scans
code and defers serialization of symbolic words until the LOG instruction. -/
namespace Hence.IR.Auto.FrameProof
open EVM World.Execution WP

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

inductive EmitOp where
  | next (op : Op)
  | store | clock | xor | bor | inv | shl | hashPair | msize
  | dup (n : Nat) | swap (n : Nat)
  | mstore | log (topics : Nat) | logFrom (topics start : Nat)
  | go (dest : Nat)
  deriving Repr

abbrev Emit := List EmitOp

def EmitOp.check (c : Bytes) (labels : List Nat) (pc : Nat) : EmitOp → Bool
  | .next op => Region.sees c pc [op.insn]
  | .store => Region.sees c pc [.op 85]
  | .clock => Region.sees c pc [.op 66]
  | .inv => Region.sees c pc [.op 25]
  | .xor => Region.sees c pc [.op 24]
  | .bor => Region.sees c pc [.op 23]
  | .shl => Region.sees c pc [.op 27]
  | .msize => Region.sees c pc [.op 89]
  | .hashPair => Region.sees c pc [.op 32]
  | .dup n => Region.sees c pc [.op (n-1+128)] && decide (1 ≤ n ∧ n ≤ 16)
  | .swap n => Region.sees c pc [.op (n+143)] && decide (1 ≤ n ∧ n ≤ 16)
  | .mstore => Region.sees c pc [.op 82]
  | .log k | .logFrom k _ => Region.sees c pc [.op (160+k)] && decide (k ≤ 4)
  | .go d => Region.sees c pc [.op 86] && decide (d ∈ labels)

def EmitOp.after (pc : Nat) : EmitOp → Nat
  | .next op => pc+op.bytes
  | .go dest => dest
  | _ => pc+1

def Emit.check (c : Bytes) (labels : List Nat) (held ack : Bool) : Emit → Nat → Bool
  | [], pc => Region.sees c pc (finishOps held ack)
  | op::ops, pc => op.check c labels pc && Emit.check c labels held ack ops (op.after pc)

def EmitOp.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (tail : List Nat → Storage.State → List Nat → Prop) :
    EmitOp → List Nat → Storage.State → List Nat → Prop
  | .next op, xs, t, ws =>
    match op.exec data i e xs t with
    | some (ys,u) => if ys.length ≤ 1024 then tail ys u ws else False
    | none => False
  | .store, k::v::xs, t, ws =>
    if xs.length ≤ 1024 then tail xs (t.store e k v) ws else False
  | .clock, xs, t, ws =>
    if xs.length < 1024 then tail (time::xs) t ws else False
  | .inv, x::xs, t, ws =>
    if xs.length < 1024 then tail ((modulus-1-x)::xs) t ws else False
  | .xor, x::y::xs, t, ws =>
    if xs.length < 1024 then tail ((x ^^^ y)::xs) t ws else False
  | .bor, x::y::xs, t, ws =>
    if xs.length < 1024 then tail ((x ||| y)::xs) t ws else False
  | .shl, x::y::xs, t, ws =>
    if xs.length < 1024 then tail ((if x < 256 then (y <<< x)%modulus else 0)::xs) t ws else False
  | .msize, xs, t, ws =>
    if xs.length < 1024 then tail (32*ws.length::xs) t ws else False
  | .hashPair, off::n::xs, t, [a,b] =>
    if off = 0 ∧ n = 64 ∧ xs.length < 1024 then
      tail (keccak (EVM.write 32 a ++ EVM.write 32 b)::xs) t [a,b]
    else False
  | .dup n, xs, t, ws =>
    if n-1 < xs.length ∧ xs.length < 1024 then tail (xs[n-1]?.getD 0::xs) t ws else False
  | .swap n, x::xs, t, ws =>
    if n < (x::xs).length ∧ (x::xs).length ≤ 1024 then
      tail (((x::xs)[n]?.getD 0::xs).set n x) t ws
    else False
  | .mstore, off::v::xs, t, ws =>
    if off = 32*ws.length ∧ xs.length ≤ 1024 then tail xs t (ws++[v]) else False
  | .log k, off::n::xs, t, ws =>
    if off = 0 ∧ n = 32*ws.length ∧ k ≤ xs.length ∧ (xs.drop k).length ≤ 1024 then
      tail (xs.drop k) (recordLog t e (xs.take k) ws) ws
    else False
  | .logFrom k start, off::n::xs, t, ws =>
    if off = 32*(ws.take start).length ∧ n = 32*(ws.drop start).length ∧
        k ≤ xs.length ∧ (xs.drop k).length ≤ 1024 then
      tail (xs.drop k) (recordLog t e (xs.take k) (ws.drop start)) ws
    else False
  | .go d, k::xs, t, ws =>
    if k = d ∧ xs.length ≤ 1024 then tail xs t ws else False
  | _, _, _, _ => False

def Emit.evalFrom (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat) (Q : LocalPost) :
    Emit → List Nat → Storage.State → List Nat → Prop
  | [], xs, t, _ => if xs.length ≤ 1022 then Q false t else False
  | op::ops, xs, t, ws =>
    op.eval data i e time (Emit.evalFrom data i e time Q ops) xs t ws

def Emit.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat) (Q : LocalPost)
    (ops : Emit) (xs : List Nat) (t : Storage.State) :=
  ops.evalFrom data i e time Q xs t []

variable {held ack : Bool} {denial : EVM.Bytes} {j : State} {f : World.Frame} {pc : Nat} {xs ws : List Nat}
    {t : Storage.State} {Q : LocalPost} {ops : Emit}

theorem payload_msize {c : Bytes} {i : Input} {ws xs : List Nat} {pc : Nat}
    (seen : (c[pc]?.getD 0).toNat = 89) :
    EVM.step c i ⟨pc,xs,payload ws⟩ = .next 2 ⟨pc+1,32*ws.length::xs,payload ws⟩ := by
  simp only [EVM.step,seen,payload_size,show EVM.words (32*ws.length) = ws.length by
    unfold EVM.words; omega]

def EmitOp.writes : EmitOp → Bool
  | .store | .log _ | .logFrom _ _ => true
  | _ => false

theorem EmitOp.soundWhen {op : EmitOp} {tail : List Nat → Storage.State → List Nat → Prop}
    (rw : op.writes = true → f.readOnly = false)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : op.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val tail xs t ws)
    (cont : ∀ ys u zs, tail ys u zs → AtMem j f (op.after pc) ys u zs Q held ack denial) :
    AtMem j f pc xs t ws Q held ack denial := by
  cases op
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
  case store =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    rw [eval] at proof
    split at proof <;> try contradiction
    exact AtMem.store (rw rfl) ok (by assumption) (cont _ _ _ proof)
  case clock =>
    rw [eval] at proof
    split at proof <;> try contradiction
    exact AtMem.clock ok (by simp; omega) (cont _ _ _ proof)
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
      exact AtMem.hashPair ok room (cont _ _ _ proof)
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
      exact AtMem.mstore ok lim (cont _ _ _ proof)
  case log k =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,present,lim⟩ := h
      exact AtMem.log (front := []) (ws := ws) ok.1 ok.2 present lim (rw rfl) (cont _ _ _ proof)
  case logFrom k start =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,present,lim⟩ := h
      have tail := cont _ _ _ proof
      have eq := List.take_append_drop start ws
      have ret := AtMem.log (front := ws.take start) (ws := ws.drop start) ok.1 ok.2
        present lim (rw rfl) (by rw [eq]; exact tail : AtMem j f _ _ _ _ Q held ack denial)
      rw [eq] at ret
      exact ret
  case go d =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,lim⟩ := h
        exact Suffix.pure (j := inside held j f t) (f := f) (cont _ _ _ proof)
          (Checked.jump lim ok.1 ok.2)

theorem EmitOp.sound {op : EmitOp} {tail : List Nat → Storage.State → List Nat → Prop}
    (rw : f.readOnly = false)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : op.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val tail xs t ws)
    (cont : ∀ ys u zs, tail ys u zs → AtMem j f (op.after pc) ys u zs Q held ack denial) :
    AtMem j f pc xs t ws Q held ack denial :=
  EmitOp.soundWhen (fun _ => rw) ok proof cont

theorem Emit.soundFrom
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : ops.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) held ack pc = true)
    (proof : ops.evalFrom (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val Q xs t ws) : AtMem j f pc xs t ws Q held ack := by
  induction ops generalizing pc xs t ws with
  | nil =>
    rw [check] at ok
    rw [evalFrom] at proof
    split at proof <;> try contradiction
    exact finishLocal free rw ok (by assumption) proof
  | cons op ops ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact EmitOp.sound rw first proof (fun _ _ _ h => ih last h)

theorem Emit.sound
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : ops.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) held ack pc = true)
    (proof : ops.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val Q xs t) : At j f pc xs t Q held ack :=
  Emit.soundFrom (ws := []) free rw ok proof

end Hence.IR.Auto.FrameProof
