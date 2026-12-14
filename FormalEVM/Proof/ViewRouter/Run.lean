import FormalEVM.Proof.ViewRouter.Tail
import FormalEVM.Proof.StaticForward.Package
import FormalEVM.DSL.ViewRouter

namespace FormalEVM.Proof.ViewRouter
open World World.Execution LibraryClient
open Steps (push1 push20)
open StaticForward (widths result body wireSize bufferSize)
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {c : Bytes} {pc offset n sig : Nat} {a : Address} {j : State} {f : Frame} {w : Widths}

def send (c : Bytes) (pc : Nat) (a : Address) (w : Widths) : Bool :=
  IR.Region.sees c pc [.op 0x50,.lit 1 w.buffer.toNat,.op 0x5f,.op 0x5f,.op 0x37,
    .lit 1 32,.op 0x5f,.lit 1 w.wire.toNat,.op 0x5f,.lit 20 a.val,.op 0x5a] &&
  decide (c[pc+34]? = some 0xfa)

def debit (offset : Nat) (f : Frame) : Frame := {f with gas := f.gas - offset}

def atGas (pc : Nat) (w : Widths) (j : State) (f : Frame) (a : Address) :=
  let p := probe w j f a
  {p with cpu := {p.cpu with pc := pc+33}}

theorem prepare {cost x : Nat} (h : send c pc a w = true) (loaded : j.ledger.code f.codeAt = c)
    (path : EVM.Path c (Pure.input f) {} cost ⟨pc,[x],[]⟩)
    (price : cost + 9 = offset + 53) :
    Gate.Linear (Execution.start j f) (offset + setup w) (atGas pc w j (debit offset f) a) := by
  simp only [send,IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨pop,⟨n,v⟩,z,y,d,⟨u,l⟩,zero,⟨o,k⟩,s,⟨g,t⟩,gas,_⟩,_⟩ := h
  have first : EVM.Path (image (Execution.start j f)) (Pure.input f) {} (cost+9)
      ⟨pc+5,[0,0,w.buffer.toNat],[]⟩ := by
    rw [show image (Execution.start j f) = c from loaded]
    refine path.trans ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+1,[],[]⟩) (by simp only [EVM.step,pop]) (by simp) ?_
    refine EVM.Path.first (push1 n v) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+4,[0,w.buffer.toNat],[]⟩) (Gate.pushZero z) (by simp) ?_
    exact EVM.Path.first (g := 2) (Gate.pushZero y) (by simp) (.refl _)
  let p := next (Execution.start j f) (cost+9) ⟨pc+5,[0,0,w.buffer.toNat],[]⟩ j
  let m := EVM.put [] 0 (EVM.slice f.data 0 w.buffer.toNat)
  let q := next p (copyCost w) ⟨pc+6,[],m⟩ j
  have copied : Gate.Linear p (copyCost w) q := by
    have op : step p = copy p f.data 0 0 w.buffer.toNat [] := by
      rw [step,EVM.Storage.step,EVM.step,show image p = c from loaded]
      simp only [show p.cpu.pc = pc+5 by rfl,d]
      change extra p = _
      rw [extra,show image p = c from loaded]
      simp only [show p.cpu.pc = pc+5 by rfl,d]
      rfl
    apply Gate.Linear.step _ (by unfold copyCost; omega) (by simp)
    rw [op,copy,show p.cpu.memory = [] by rfl]
    split
    next low => rw [Execution.advance,ite_eq_left (.inl low)]
    next => rfl
  have tail : EVM.Path c (Pure.input f) ⟨pc+6,[],m⟩ 13 ⟨pc+33,[a.val,0,w.wire.toNat,0,32],m⟩ := by
    refine EVM.Path.first (push1 u l) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+9,[0,32],m⟩) (Gate.pushZero zero) (by simp) ?_
    refine EVM.Path.first (push1 o k) (by simp) ?_
    refine EVM.Path.first (g := 2) (b := ⟨pc+12,[0,w.wire.toNat,0,32],m⟩) (Gate.pushZero s) (by simp) ?_
    exact EVM.Path.first (g := 3) (push20 g t) (by simp) (.refl _)
  rw [← loaded] at tail
  have prefixPath := ((Gate.Linear.pure (p := Execution.start j f) first).trans copied).trans
    (Gate.Linear.pure (p := q) tail)
  simp only [q,p,next,Execution.start,Nat.sub_sub,price,Nat.add_assoc] at prefixPath
  simpa only [setup,atGas,probe,debit,Execution.start,Nat.sub_sub,Nat.add_assoc] using prefixPath

theorem site (small : n ≤ 7) (accepted : allowed (widths n) sig (Pure.input f))
    (h : send c pc a (widths n) = true) (installed : j.ledger.code f.codeAt = c) :
    StaticRead.Site (atGas pc (widths n) j f a) a (f.data.take (4+32*n)) [] := by
  let p := atGas pc (widths n) j f a
  have img : image p = c := installed
  simp only [send,IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,gas,_⟩,op⟩ := h
  have fits : (widths n).wire.toNat ≤ f.data.length := accepted.1.2
  rw [wireSize small] at fits
  have size : (f.data.take (4+32*n)).length = 4+32*n := by
    rw [List.length_take,Nat.min_eq_left fits]
  have layout := StaticForward.mem f.data _ fits
  rw [←bufferSize small] at layout
  refine ⟨?_,?_,?_,?_,layout.2,by decide⟩
  · change opcode p = _
    rw [opcode,img]
    exact gas
  · change (image p)[p.cpu.pc+1]? = _
    rw [img]
    exact op
  · rw [size,←wireSize small]
    rfl
  · rw [size]
    exact layout.1

theorem perform {cost x : Nat} (small : n ≤ 7)
    (h : send c pc a (widths n) = true) (done : resume c (pc+35) = true)
    (installed : j.ledger.code f.codeAt = c)
    (path : EVM.Path c (Pure.input f) {} cost ⟨pc,[x],[]⟩)
    (price : cost+9 = offset+53)
    (hit : allowed (widths n) sig (Pure.input f)) :
    let g := debit offset f
    eval j (Execution.start j f) = result n sig a j g (body n a j g) := by
  let g := debit offset f
  let p := atGas pc (widths n) j g a
  let args := g.data.take (4+32*n)
  have front := prepare h installed path price
  have call := site (f := g) small hit h installed
  change eval j _ = result n sig a j g _
  rw [StaticForward.result,ite_eq_left (show allowed _ _ (Pure.input g) from hit)]
  have gas : g.gas < setup (widths n) ↔ f.gas < offset + setup (widths n) := by
    change f.gas-offset < _ ↔ _
    unfold setup
    omega
  dsimp only
  split
  next short =>
    by_cases low : g.gas < setup (widths n)
    · exact front.low (gas.mp low) j
    rw [front.paid (Nat.le_of_not_lt (mt gas.mpr low))]
    exact call.low (short.resolve_left low) j
  next funded =>
    have setupPaid := Nat.le_of_not_lt (mt gas.mpr (not_or.mp funded).1)
    have paid := Nat.le_of_not_lt (not_or.mp funded).2
    rw [front.paid setupPaid]
    split
    next deep =>
      rw [call.refusal paid deep]
      exact tail (p := StaticRead.declined p a []) (m := StaticRead.buffer p) (data := [])
        (ok := false) done installed rfl rfl
    next depth =>
      rw [call.entered paid (Nat.le_of_not_lt depth)]
      change (body n a j g).bind _ = _
      cases child : body n a j g with
      | none => rfl
      | some b =>
        have ran : run (StaticRead.entry p a) (StaticRead.child p a args) = some b := child
        have loaded : image (StaticRead.finish p a args [] b) = c :=
          (StaticRead.image_eq ran []).trans installed
        exact tail (m := StaticRead.buffer p)
          (data := Calls.data b.exit) (ok := b.exit.success) done loaded rfl rfl

end FormalEVM.Proof.ViewRouter
