import Hence.Proof.Account.Proxy.Prepare
import Hence.IR.Auto.ProxyLength

/-! Check the ordinary relay prefix in the supplied runtime, up to the
    DELEGATECALL instruction. With a gate, base denotes its continuation,
    and f.gas is the remaining gas at that PC. Admin code and both return
    paths need their own certificates. -/
namespace Hence.Proof.Account.Proxy.Prepare
open World World.Execution Steps IR Region IR.Auto.ProxyWidths

abbrev Mode := Option Table

def joinPC (base : Nat) : Mode → Nat
  | none => base+22
  | some t => base+17+Block.size t+4

def adminPC (base : Nat) (mode : Mode) := joinPC base mode + 61
def delegatePC (base : Nat) (mode : Mode) := joinPC base mode + 49

def payload (raw : Bytes) : Mode → Bytes
  | none => raw
  | some t => t.forward raw

def price (j : State) (f : Frame) : Mode → Nat
  | none => prepareFee j f
  | some t => charge j f (t.forward f.data) (35 + Block.fee t + 7) 0

def header (c : Bytes) (base dest : Nat) :=
  sees c base [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c,.lit 4 selector,
    .op 0x14,.lit 1 dest,.op 0x57] && decide (dest ∈ EVM.jumpdests c)

def bounded (d : Config) (t : Table) (c : Bytes) (base : Nat) :=
  sees c (base+14) [.lit 1 d.width,.op 0x5f] && Block.check t c (base+17) &&
  sees c (base+17+Block.size t) [.op 0x80,.op 0x5f,.op 0x5f,.op 0x37] &&
  tail d c (joinPC base (some t))

/-- The block price and effect do not depend on ABI validity. Table.check
    links its width to both interfaces for the suffix theorem below. -/
def check (d : Config) (mode : Mode) (c : Bytes) (base := 0) :=
  header c base (adminPC base mode) &&
  match mode with
  | none => fullCheck d c (base+14)
  | some t => bounded d t c base

variable {d : Config} {j : State} {f : Frame} {base dest : Nat} {c : Bytes} {mode : Mode}
  {t : Table}

theorem delegate (ok : check d mode c base = true) :
    (c[delegatePC base mode]?.getD 0).toNat = 0xf4 := by
  have checked : tail d c (joinPC base mode) = true := by
    have body := (Bool.and_eq_true_iff.mp ok).2
    cases mode with
    | none => exact (Bool.and_eq_true_iff.mp body).2
    | some _ => exact (Bool.and_eq_true_iff.mp body).2
  simp only [tail,sees,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨_,_,_,_,_,_,_,_,_,op,_⟩ := checked
  exact op

/-- The administrative branch still precedes all calldata reduction. -/
theorem route (ok : header c base dest = true) (i : EVM.Input) :
    EVM.Path c i ⟨base,[],[]⟩ 30
      ⟨if EVM.read 4 i.data = selector then dest else base+14,[],[]⟩ := by
  simp only [header,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨z,x,⟨p,a⟩,shift,⟨q,b⟩,eq,⟨r,u⟩,jump,_⟩,dst⟩ := ok
  refine EVM.Path.first (Entry.op5f z) (by simp) ?_
  refine EVM.Path.first (Entry.op35 x) (by simp) ?_
  refine EVM.Path.first (push1 p a) (by simp) ?_
  refine EVM.Path.first (Entry.op1c shift) (by simp) ?_
  refine EVM.Path.first (push4 q b) (by simp) ?_
  refine EVM.Path.first (Entry.op14 eq) (by simp) ?_
  refine EVM.Path.first (push1 r u) (by simp) ?_
  refine EVM.Path.first (conditional jump dst) (by simp) ?_
  rw [List.drop_zero,EVM.selector]
  by_cases h : EVM.read 4 i.data = selector
  · simp only [h,EVM.flag,↓reduceIte,Nat.one_ne_zero]; exact .refl _
  · simp only [h,Ne.symm h,EVM.flag,↓reduceIte]; exact .refl _

private theorem reduced (loaded : j.ledger.code f.codeAt = c)
    (routed : EVM.Path c (Pure.input f) ⟨base,[],[]⟩ 30 ⟨base+14,[],[]⟩)
    (ok : bounded d t c base = true) :
    Straight (entry j f base) (price j f (some t))
      (result d j f (delegatePC base (some t)) (price j f (some t)) (t.forward f.data)) := by
  simp only [bounded,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨p,w⟩,z,_⟩,block⟩,dup,z',z'',op,_⟩,last⟩ := ok
  have lead : EVM.Path c (Pure.input f) ⟨base,[],[]⟩ 35 ⟨base+17,[0,d.width],[]⟩ := by
    refine routed.trans (extra := 5) ?_
    refine EVM.Path.first (push1 p w) (by simp) ?_
    exact EVM.Path.first (Entry.op5f z) (by simp) (.refl _)
  have length := lead.trans (Block.path block (by simp) (Pure.input f))
  have src : EVM.slice f.data 0 (t.forward f.data).length = t.forward f.data := by
    rw [Table.length,Table.copy]
  refine assemble (mark := joinPC base (some t)) (data := t.forward f.data)
    (pc := base+17+Block.size t+3) (pre := 35 + Block.fee t + 7) (post := 0)
    (stk := [(t.forward f.data).length,0,d.width])
    loaded (length.trans (extra := 7) ?_) op src (by simp) (.refl _) last
  refine EVM.Path.first (Entry.op80 dup) (by simp) ?_
  refine EVM.Path.first (Entry.op5f z') (by simp) ?_
  exact EVM.Path.first (Entry.op5f z'') (by simp) (.refl _)

theorem certify (ok : check d mode c base = true) (loaded : j.ledger.code f.codeAt = c)
    (ordinary : EVM.read 4 f.data ≠ selector) :
    Straight (entry j f base) (price j f mode)
      (result d j f (delegatePC base mode) (price j f mode) (payload f.data mode)) := by
  obtain ⟨head,body⟩ := Bool.and_eq_true_iff.mp ok
  have split := route head (Pure.input f)
  simp only [Pure.input,ordinary,↓reduceIte] at split
  cases mode with
  | none => exact legacy loaded split body
  | some t => exact reduced loaded split body

/-- All trailing bytes of a complete known method leave the same CPU,
    copy price and journal. The parent environment retains its input. -/
theorem suffix {a b : DSL.Contract} {m : DSL.Method}
    (ok : check d (some t) c base = true) (loaded : j.ledger.code f.codeAt = c)
    (valid : t.check a b = true) (mem : m ∈ a.methods ∨ m ∈ b.methods)
    (hit : EVM.read 4 f.data = EVM.methodID m.toSignature.canonical)
    (full : IR.StaticABI.size m ≤ f.data.length) (ys : Bytes) :
    let g := {f with data := f.data ++ ys}
    Straight (entry j g base) (price j f (some t))
      (result d j g (delegatePC base (some t)) (price j f (some t)) (t.forward f.data)) := by
  let g := {f with data := f.data ++ ys}
  have ordinary : EVM.read 4 g.data ≠ selector := by
    rw [show g.data = f.data ++ ys from rfl,
        Region.readAppend ys (by unfold IR.StaticABI.size at full; omega),hit]
    exact (Table.covers valid mem).2.1
  have run := certify (f := g) ok loaded ordinary
  simp only [g,entry,payload,price,charge,Table.complete valid mem hit full ys] at run
  exact run

end Hence.Proof.Account.Proxy.Prepare
