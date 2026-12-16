import FormalEVM.IR.Auto.Write
import FormalEVM.IR.Checked.Program

/-! Reuse the checked arithmetic backend inside effectful traces. The
instructions, failure destination and continuation are read from the
linked image. A failed check rolls back earlier writes. -/
namespace FormalEVM.IR.Auto.FrameProof.Arithmetic
open EVM World.Execution
set_option maxHeartbeats 640000

def check (c : Bytes) (labels : List Nat) (pc reject : Nat) (op : Checked.Bin) :=
  decide (reject ∈ labels) && Region.sees c reject [.op 91,.op 95,.op 95,.op 253] &&
  (Checked.Op.bin op).check c reject pc 2

def nextPC (pc reject : Nat) (op : Checked.Bin) := (Checked.Op.bin op).next reject pc

def eval (op : Checked.Bin) (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :=
  x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024 ∧
    (op.eval x y = none → bad) ∧
    ∀ z, op.eval x y = some z → z < modulus → next (z::xs)

theorem pricedPaths {c : Bytes} {pc reject x y : Nat} {op : Checked.Bin}
    {xs : List Nat} {bad P : Prop} {next : List Nat → Prop} (i : Input) (m : Bytes)
    (ok : check c (jumpdests c) pc reject op = true)
    (model : eval op x y xs bad next)
    (failed : ∀ {ys}, Path c i ⟨pc,x::y::xs,m⟩ ((Checked.Op.bin op).fee reject) ⟨reject,ys,m⟩ →
      Gate.Deny c reject → ys.length ≤ 1022 → bad → P)
    (success : ∀ {ys}, Path c i ⟨pc,x::y::xs,m⟩ ((Checked.Op.bin op).fee reject) ⟨nextPC pc reject op,ys,m⟩ →
      next ys → P) : P := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨⟨valid,deny⟩,scan⟩ := ok
  obtain ⟨wx,wy,room,fail,pass⟩ := model
  have run := Checked.Op.path (i := i) (m := m) (xs := [x,y])
    (.bin op) valid room (by simp) (by simp [wx,wy]) scan
  simp only [Checked.Op.exec,Checked.Op.run] at run
  cases h : op.eval x y with
  | none =>
    rw [h] at run
    obtain ⟨ys,limit,path⟩ := run
    exact failed path ⟨deny.1,deny.2.1,deny.2.2.1,deny.2.2.2⟩ limit (fail h)
  | some z =>
    rw [h] at run
    change Checked.Runs _ _ _ _ _ _ _ _ _ (some [z]) at run
    obtain ⟨words,path⟩ := run
    exact success path (pass z h (Checked.words_cons.mp words).1)

theorem paths {c : Bytes} {pc reject x y : Nat} {op : Checked.Bin}
    {xs : List Nat} {bad P : Prop} {next : List Nat → Prop} (i : Input) (m : Bytes)
    (ok : check c (jumpdests c) pc reject op = true)
    (model : eval op x y xs bad next)
    (failed : ∀ {paid ys}, Path c i ⟨pc,x::y::xs,m⟩ paid ⟨reject,ys,m⟩ →
      Gate.Deny c reject → ys.length ≤ 1022 → bad → P)
    (success : ∀ {paid ys}, Path c i ⟨pc,x::y::xs,m⟩ paid ⟨nextPC pc reject op,ys,m⟩ →
      next ys → P) : P := by
  apply pricedPaths i m ok model
  · exact fun h => failed h
  · exact fun h => success h

theorem resume {held ack : Bool} {j : State} {f : World.Frame} {pc reject x y : Nat} {op : Checked.Bin}
    {xs : List Nat} {t : Storage.State} {Q : LocalPost} {next : List Nat → Prop}
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc reject op = true)
    (model : eval op x y xs (Q true (project j f.owner)) next)
    (cont : ∀ ys, next ys → At j f (nextPC pc reject op) ys t Q held ack) :
    At j f pc (x::y::xs) t Q held ack := by
  apply paths (World.Pure.input f) [] ok model
  · intro paid ys path guard limit refused
    exact Suffix.pure (j := inside held j f t) (f := f) (At.revert guard limit refused) path
  · intro paid ys path value
    exact Suffix.pure (j := inside held j f t) (f := f) (cont _ value) path

end FormalEVM.IR.Auto.FrameProof.Arithmetic

