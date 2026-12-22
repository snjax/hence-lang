import Hence.EVM.TailCheck
import Hence.EVM.Tail
import Hence.IR.Auto.World

namespace Hence.IR.Auto.Extension
open EVM

variable {code : Bytes} {i : Input} {bs : Bytes} {size fuel cost : Nat} {f g a b : Frame}
  {m : DSL.Method}

def append (i : Input) (bs : Bytes) : Input := {i with data := i.data ++ bs}

theorem load (i : Input) (bs : Bytes) (off : Nat) (fits : off + 32 ≤ i.data.length) :
    read 32 ((append i bs).data.drop off) = read 32 (i.data.drop off) := by
  unfold append
  rw [List.drop_append_of_le_length (by omega : off ≤ i.data.length),
      Region.readAppend bs (by rw [List.length_drop]; omega)]

theorem decode (h : StaticABI.Decodes m i) (bs : Bytes) :
    StaticABI.Decodes m (append i bs) ∧ StaticABI.args m (append i bs) = StaticABI.args m i := by
  obtain ⟨sig,⟨z,len⟩,ok⟩ := h
  unfold StaticABI.size at len
  have eq : StaticABI.args m (append i bs) = StaticABI.args m i := by
    apply List.map_congr_left
    intro x mem
    have := List.mem_range.mp mem
    exact load i bs _ (by omega)
  refine ⟨⟨?_,⟨z,?_⟩,by rw [eq,ok]⟩,eq⟩
  · exact (Region.readAppend bs (by omega : 4 ≤ i.data.length)).trans sig
  · simp only [append,StaticABI.size,List.length_append]
    omega

/-- Prefix instructions can temporarily hold different calldata lengths or
    padded words. Pair them up to a common cutpoint at identical frame gas. -/
def Sync (code : Bytes) (i : Input) (bs : Bytes) (f g : Frame) : Prop :=
  ∀ e s fuel gas t, Storage.drive code (append i bs) e s fuel gas g t =
    Storage.drive code i e s fuel gas f t

theorem advance (x : step code i f = .next cost a)
    (y : step code (append i bs) g = .next cost b) (height : a.stack.length = b.stack.length)
    (tail : Sync code i bs a b) : Sync code i bs f g := by
  rintro e s (_|n) gas t
  · rfl
  simp only [Storage.drive, Storage.step_next x, Storage.step_next y, height, tail e s n]

private theorem one (h : step code i f = .next cost a)
    (length : (code[f.pc]?.getD 0).toNat ≠ 0x36)
    (bound : ∀ x xs, (code[f.pc]?.getD 0).toNat = 0x35 → f.stack = x :: xs →
      x+32 ≤ i.data.length) (tail : Sync code i bs a a) : Sync code i bs f f :=
  advance h ((step_append code i f bs length bound).trans h) rfl tail

theorem tick (pc next fee : Nat) (xs ys : List Nat)
    (ordinary : (code[pc]?.getD 0).toNat ≠ 0x36 ∧ (code[pc]?.getD 0).toNat ≠ 0x35)
    (h : step code i ⟨pc,xs,[]⟩ = .next fee ⟨next,ys,[]⟩)
    (tail : Sync code i bs ⟨next,ys,[]⟩ ⟨next,ys,[]⟩) :
    Sync code i bs ⟨pc,xs,[]⟩ ⟨pc,xs,[]⟩ :=
  one h ordinary.1 (fun _ _ op => (ordinary.2 op).elim) tail

theorem value {pc : Nat} {xs : List Nat} (op : (code[pc]?.getD 0).toNat = 0x34)
    (v : i.value = 0) (tail : Sync code i bs ⟨pc+1,0::xs,[]⟩ ⟨pc+1,0::xs,[]⟩) :
    Sync code i bs ⟨pc,xs,[]⟩ ⟨pc,xs,[]⟩ := by
  apply one (cost := 2) _ (by change (code[pc]?.getD 0).toNat ≠ _; rw [op]; decide) _ tail
  · simp only [step,op,v]
  · intro _ _ h; change (code[pc]?.getD 0).toNat = _ at h; rw [op] at h; contradiction

theorem preload {pc x : Nat} {xs : List Nat} (op : (code[pc]?.getD 0).toNat = 0x35)
    (bound : x+32 ≤ i.data.length)
    (tail : Sync code i bs ⟨pc+1,read 32 (i.data.drop x)::xs,[]⟩
      ⟨pc+1,read 32 (i.data.drop x)::xs,[]⟩) :
    Sync code i bs ⟨pc,x::xs,[]⟩ ⟨pc,x::xs,[]⟩ := by
  apply one (cost := 3) _ (by change (code[pc]?.getD 0).toNat ≠ _; rw [op]; decide) _ tail
  · simp only [step,op]
  · intro y ys _ eq
    cases eq
    exact bound

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem selector {pc tag : Nat} {xs : List Nat}
    (h : Region.sees code pc [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c] = true)
    (width : 4 ≤ i.data.length) (hit : Region.sig i = tag)
    (tail : Sync code i bs ⟨pc+5,tag::xs,[]⟩ ⟨pc+5,tag::xs,[]⟩) :
    Sync code i bs ⟨pc,xs,[]⟩ ⟨pc,xs,[]⟩ := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,⟨d,v⟩,z,_⟩ := h
  let u := append i bs
  refine advance (cost := 2) (a := ⟨pc+1,0::xs,[]⟩) (b := ⟨pc+1,0::xs,[]⟩)
    (by simp only [step,a]) (by simp only [step,a]) rfl ?_
  refine advance (cost := 3) (a := ⟨pc+2,read 32 i.data::xs,[]⟩) (b := ⟨pc+2,read 32 u.data::xs,[]⟩)
    (by simp only [step,b,List.drop_zero]) (by simp only [step,b,List.drop_zero,u]) (by simp only [List.length_cons]) ?_
  refine advance (cost := 3) (a := ⟨pc+4,224::read 32 i.data::xs,[]⟩) (b := ⟨pc+4,224::read 32 u.data::xs,[]⟩)
    (Proof.Steps.push1 d v) (Proof.Steps.push1 d v) (by simp only [List.length_cons]) ?_
  refine advance (cost := 3) ?_ ?_ rfl tail
  · simp only [step,z,EVM.selector]
    rw [← hit]; rfl
  · have sig : read 4 u.data = tag := (Region.readAppend bs width).trans hit
    simp only [step,z,EVM.selector]
    rw [← sig]

theorem lengthTest {pc x : Nat} {xs : List Nat} {gt : Bool}
    (op : (code[pc]?.getD 0).toNat = 0x36)
    (cmp : (code[pc+1]?.getD 0).toNat = if gt then 0x11 else 0x10)
    (limit : x + gt.toNat ≤ i.data.length)
    (tail : Sync code i bs ⟨pc+2,gt.toNat::xs,[]⟩ ⟨pc+2,gt.toNat::xs,[]⟩) :
    Sync code i bs ⟨pc,x::xs,[]⟩ ⟨pc,x::xs,[]⟩ := by
  refine advance (cost := 2) (a := ⟨pc+1,i.data.length::x::xs,[]⟩)
    (b := ⟨pc+1,(append i bs).data.length::x::xs,[]⟩)
    (by simp only [step,op]) (by simp only [step,op]) rfl ?_
  refine advance (cost := 3) ?_ ?_ rfl tail
  all_goals
    cases gt <;>
      simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true] at cmp limit ⊢ <;>
      simp only [step,cmp,append,List.length_append,flag] <;> split <;> first | omega | rfl

theorem checked (size_ok : size ≤ i.data.length)
    (ok : TailCheck.check code size fuel f.pc [] = true) : Sync code i bs f f := by
  have general : ∀ xs, TailCheck.check code size fuel f.pc xs = true →
      TailCheck.Fits xs f.stack → Sync code i bs f f := by
    clear ok
    induction fuel generalizing f with
    | zero => intros; contradiction
    | succ n ih =>
      rintro xs h fit e s (_|budget) gas t
      · rfl
      obtain ⟨noSize,_,reads⟩ := TailCheck.safe h fit
      have same := Storage.step_append code i e f t bs noSize
        (fun x ys op stack => Nat.le_trans (reads x ys op stack) size_ok)
      simp only [Storage.drive, append, same]
      cases move : Storage.step code i e f t <;> try rfl
      obtain ⟨ys,next,matchStack⟩ := TailCheck.next h fit move
      dsimp only
      split
      · rfl
      exact ih ys next matchStack e s budget _ _
  exact general [] ok (by intro x y; simp)

def Transparent (d : DSL.Contract) (code : Bytes) :=
  ∀ m ∈ d.methods, ∀ i, StaticABI.Decodes m i → ∀ bs, Sync code i bs {} {}

open World.Execution

theorem settled {i : Input} {e : Storage.Env} {s t : Storage.State} {r errors entries}
    (paid : Settles code i e s m r t errors entries) (gas : Nat) :
    (Storage.run code i e gas s).1 ≠ .unsupported := by
  cases r with
  | success =>
    obtain ⟨_,_,_,_,_,_,_,all⟩ := paid
    rw [Storage.run, all]; split <;> simp
  | failure err =>
    cases err with
    | staticViolation =>
      rw [paid.2.2]; simp
    | empty =>
      obtain ⟨_,_,_,_,_,_,all⟩ := paid
      rw [Storage.run, all]; split <;> simp
    | typed =>
      obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := paid
      rw [Storage.run, all]; split <;> simp

/-- A deployed method has an actual storage-machine receipt on every
    budget. This discharges the supported-fragment premise of run_storage. -/
private theorem supported {d : DSL.Contract} {l : Layout} {j : State} {frame : World.Frame}
    (cert : Runtime d l code) (ready : WorldReady d l code j frame)
    (mem : m ∈ d.methods) (dec : StaticABI.Decodes m (World.Pure.input frame)) :
    (localRun j frame).1 ≠ .unsupported := by
  rcases cert _ (World.Execution.context j frame) _ ⟨frame.sender.isLt,frame.owner.isLt,ready.original⟩
      ready.good with
    ⟨miss,_⟩ | ⟨_,_,_,_,r,_,_,_,_,_,paid,_⟩
  · exact (miss m mem dec).elim
  unfold localRun
  rw [ready.installed]
  exact settled paid frame.gas

def SameReceipt (d : DSL.Contract) (j : State) (frame : World.Frame) :=
  ∀ m ∈ d.methods, StaticABI.Decodes m (World.Pure.input frame) → ∀ bs : Bytes,
    StaticABI.Decodes m (append (World.Pure.input frame) bs) ∧
    StaticABI.args m (append (World.Pure.input frame) bs) = StaticABI.args m (World.Pure.input frame) ∧
    World.Execution.run j {frame with data := frame.data ++ bs} = World.Execution.run j frame

theorem Transparent.receiptOf {d : DSL.Contract} {l : Layout} {j : State} {frame : World.Frame}
    (proof : Transparent d code) (ready : WorldReady d l code j frame)
    (available : ∀ a ∈ d.methods, StaticABI.Decodes a (World.Pure.input frame) →
      (localRun j frame).1 ≠ .unsupported) :
    SameReceipt d j frame := by
  intro a mem dec tail
  obtain ⟨dec',args⟩ := decode dec tail
  refine ⟨dec',args,?_⟩
  let next := {frame with data := frame.data ++ tail}
  have eq : localRun j next = localRun j frame := by
    unfold localRun
    dsimp only [next]
    rw [ready.installed]
    exact proof _ mem _ dec tail _ _ _ _ _
  have ok := available a mem dec
  rw [run_storage (f := next) ready.ordinary (by rw [eq]; exact ok),eq,run_storage ready.ordinary ok]

theorem Transparent.receipt {d : DSL.Contract} {l : Layout} {j : State} {frame : World.Frame}
    (proof : Transparent d code) (cert : Runtime d l code) (ready : WorldReady d l code j frame) :
    SameReceipt d j frame := by
  exact proof.receiptOf ready (fun _ mem dec => supported cert ready mem dec)

end Hence.IR.Auto.Extension
