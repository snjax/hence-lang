import FormalEVM.IR.CompactDispatch
import FormalEVM.Proof.Inventory.Split
import FormalEVM.Proof.Inventory.Meaning

namespace FormalEVM.Proof.Inventory.Split
open EVM IR.Region DSL.Inventory

def wiring (r : Split) (c : Bytes) :=
  Compact.entry c r.fail && reject c r.fail &&
  Compact.size c 9 r.readPC &&
  Compact.chain selectorOf r.pc c r.readPC 16 r.moves &&
  Compact.chain selectorOf r.pc c r.lastPC (r.readPC+1) r.reads &&
  Compact.finish selectorOf r.pc c r.lastPC r.fail r.last

variable {r : Split} {d : Scheme} {c : Bytes} {i : Input}

theorem parts (h : r.wiring c = true) :
    Compact.entry c r.fail = true ∧ reject c r.fail = true ∧
    Compact.size c 9 r.readPC = true ∧
    Compact.chain selectorOf r.pc c r.readPC 16 r.moves = true ∧
    Compact.chain selectorOf r.pc c r.lastPC (r.readPC+1) r.reads = true ∧
    Compact.finish selectorOf r.pc c r.lastPC r.fail r.last = true := by
  simpa only [wiring,Bool.and_eq_true,and_assoc] using h

private theorem lookupAppend (x : Nat) (a b : List Entry) :
    lookup selectorOf x (a ++ b) = (lookup selectorOf x a).or (lookup selectorOf x b) :=
  List.find?_append

private theorem readsPath (h : r.wiring c = true) {gas : Nat}
    (p : Path c i {} gas ⟨r.readPC,[sig i],[]⟩) :
    ∃ fee, Path c i {} fee
      ⟨((lookup selectorOf (sig i) r.views).map r.pc).getD r.fail,[sig i],[]⟩ := by
  obtain ⟨_,_,size,_,reads,last⟩ := parts h
  obtain ⟨k,first⟩ := Compact.route (x := sig i) (i := i) selectorOf r.pc r.reads reads
  have path := (Compact.arrive size p).trans first
  rw [views,lookupAppend]
  cases eq : lookup selectorOf (sig i) r.reads with
  | some m =>
    rw [eq] at path
    exact ⟨_,path⟩
  | none =>
    rw [eq] at path
    have tail := Compact.terminal (x := sig i) (i := i) selectorOf r.pc last
    have all := path.trans tail
    refine ⟨gas+1+k+22,?_⟩
    by_cases same : sig i = selectorOf r.last <;> simpa [lookup,same] using all

theorem path (h : r.wiring c = true) (free : i.value = 0) :
    ∃ fee, Path c i {} fee ⟨((r.select i).map r.pc).getD r.fail,[sig i],[]⟩ := by
  obtain ⟨head,bad,size,moves,_⟩ := parts h
  have p := Compact.sized size (Compact.entered head bad free)
  unfold select
  by_cases short : i.data.length < 36
  · rw [ite_eq_left short] at p ⊢
    exact readsPath h p
  · rw [ite_eq_right short] at p ⊢
    rw [lookupAppend]
    obtain ⟨k,first⟩ := Compact.route (x := sig i) (i := i) selectorOf r.pc r.moves moves
    have long := p.trans first
    cases eq : lookup selectorOf (sig i) r.moves with
    | some m =>
      rw [eq] at long
      exact ⟨_,long⟩
    | none =>
      rw [eq] at long
      exact readsPath h long

theorem refines {rep : Representation} (ok : r.valid d = true) (wire : r.wiring c = true)
    (handler : ∀ m i, Accepts d i m → ∀ paid, Path c i {} paid ⟨r.pc m,[sig i],[]⟩ →
      Handles d rep c i m) :
    Refines d rep c := by
  intro i e s st good model
  obtain ⟨head,bad,_⟩ := parts wire
  by_cases free : i.value = 0
  · obtain ⟨fee,p⟩ := path wire free
    cases eq : r.select i with
    | none =>
      rw [eq] at p
      refine .inl ⟨?_,fee+5,abort bad (by simp) (Storage.Path.ofPure p)⟩
      intro m a
      have hit := (classify ok free).mpr a
      rw [eq] at hit
      contradiction
    | some m =>
      rw [eq] at p
      have accepted := (classify ok free).mp eq
      exact .inr ⟨m,accepted,fun _ a => Option.some.inj (((classify ok free).mpr a).symm.trans eq),
        handler m i accepted fee p e s st good model⟩
  · exact .inl ⟨fun _ a => free a.2.2.1,20,Compact.nonpayable head bad free e s⟩

end FormalEVM.Proof.Inventory.Split
