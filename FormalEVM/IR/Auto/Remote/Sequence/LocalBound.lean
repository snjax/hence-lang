import FormalEVM.IR.Auto.Remote.LocalBound
import FormalEVM.IR.Auto.Remote.Sequence.Trace

/-! Checkpoint analysis for the locked, mutable client. The common instruction
    and segment rules retain the actual debit (including the SSTORE stipend
    condition). Only fixed-index word writes are needed to encode calls. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed WP
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def Trace.localLimit : Trace → Option Nat
  | .op inst tail => do
    let cost ← localOpLimit inst
    return cost + (← tail.localLimit)
  | .branch _ no yes => do
    let a ← no.localLimit
    let b ← yes.localLimit
    return 10 + max a b
  | .self tail | .msize tail => tail.localLimit.map (2 + ·)
  | .word k tail => tail.localLimit.map (3 + memCost (32*k+32) + ·)
  | .calc binOp reject tail => tail.localLimit.map ((Checked.Op.bin binOp).fee reject + ·)
  | .mul tail => tail.localLimit.map (5 + ·)
  | .shl tail | .shr tail => tail.localLimit.map (3 + ·)
  | .move .. | .done | .revert => some 0
  | _ => none

def Trace.frontier : Trace → List Trace
  | .op _ tail | .self tail | .msize tail | .word _ tail | .mul tail | .shl tail | .shr tail => tail.frontier
  | .branch _ no yes => no.frontier ++ yes.frontier
  | .calc _ _ tail => .revert :: tail.frontier
  | edge => [edge]

variable {σ : Type} {j entry : State} {f : World.Frame}
  {Q : Postcondition σ} {pc : Nat} {xs ws : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} {tr : Trace}
  {limit budget : Nat} {K : Process → Prop}

private theorem Trace.within
    (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f Q tr xs t ws prog)
    (bound : tr.localLimit = some limit)
    (finish : ∀ edge ∈ tr.frontier, ∀ pc xs ws t p,
      edge.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true →
      Models j f Q edge xs t ws prog → Point j f true pc xs ws t p → Staged j true p → K p) :
    Within j f true entry K limit pc xs ws t := by
  unfold Models at proof
  induction tr generalizing pc xs t ws limit with
  | op step tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    simp only [localLimit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨n,hn,m,rest,rfl⟩ := bound
    rw [← localOpLimit_eq hn ws.length]
    exact Within.emitOp ready proof.1 first proof.2
      (fun _ _ _ h => ih last h rest finish)
  | mul tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest finish).pureOp (g:=5) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shl tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest finish).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shr tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest finish).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | msize tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest finish).pureOp (g:=2) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1,payload_size,show EVM.words (32*ws.length) = ws.length by
      unfold EVM.words; omega]
  | self tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact Within.self (ih ok.2 proof rest finish) ok.1 (by assumption)
  | word k tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      refine ((ih ok.2 proof rest finish).pureOp
        (g:=3 + expand (payload ws) (32*k) 32) ?_ (by omega) room).weaken ?_
      · simp only [EVM.step,ok.1,Sparse.put_payload]
      · have := expand_le (payload ws) (32*k); omega
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [localLimit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨a,ha,b,hb,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := x) (mem := payload ws) ok.1.1.1 ok.1.1.2
      by_cases eq : x = 0
      · rw [ite_eq_left eq] at path
        have arm := ih ok.1.2 (proof.1 eq) ha
          (fun e he => finish e (List.mem_append_left _ he))
        exact (arm.pureOp path (by decide) room).weaken (by omega)
      rw [ite_eq_right eq] at path
      have arm := jh ok.2 (proof.2 eq) hb
        (fun e he => finish e (List.mem_append_right _ he))
      exact (arm.pureOp path (by decide) room).weaken (by omega)
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rw [eval] at proof
    apply Within.checkedBin first proof
    · intro ys deny lim bad
      apply Within.stop
      intro p pt staged
      apply finish .revert (by simp [frontier]) _ _ _ _ p _ _ pt staged
      · exact deny
      · unfold Models
        rw [eval]
        exact ⟨lim,bad⟩
    · intro ys pass
      exact ih last pass rest (fun e mem => finish e (List.mem_cons_of_mem _ mem))
  | kernel | mstore | mload | log | reason | invoke | direct => contradiction
  | move | done | revert =>
    simp only [localLimit,Option.some.injEq] at bound
    subst limit
    exact Within.stop (fun p pt s => finish _ (by simp [frontier]) _ _ _ _ _ ok proof pt s)

/-- At an actual boundary the same frame, continuation, and proof of byte
    coverage are available. In particular the continuation does not have to
    assume a successful peer invocation or guess the next local state. -/
def Trace.AtEdge (tr : Trace) (j : State) (f : World.Frame)
    (Q : Postcondition σ) (prog : DSL.Fixed.Flow (Result σ)) (p : Process) :=
  ∃ edge ∈ tr.frontier, ∃ pc xs ws t,
    edge.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true ∧
    Models j f Q edge xs t ws prog ∧ Point j f true pc xs ws t p ∧ Staged j true p

theorem Trace.segment (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f Q tr xs t ws prog) (computed : tr.localLimit = some limit) :
    Within j f true entry (tr.AtEdge j f Q prog) limit pc xs ws t :=
  tr.within ready ok proof computed
    (fun edge he pc xs ws t _ chk model pt stage => ⟨edge,he,pc,xs,ws,t,chk,model,pt,stage⟩)

variable {p : Process}
/-- Backward composition. The caller provides funding for possible
    continuations only. The local price is computed from the checked trace. -/
theorem Trace.runs {R : Outcome → Prop} (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f Q tr xs t ws prog) (computed : tr.localLimit = some limit)
    (pt : Point j f true pc xs ws t p) (stage : Staged j true p)
    (cont : ∀ r, tr.AtEdge j f Q prog r → Reserve.Runs (payment entry r) budget R) :
    Reserve.Runs (payment entry p) (limit + budget) R := by
  obtain ⟨r,path,atEdge⟩ := tr.segment (entry:=entry) ready ok proof computed p pt stage
  exact path.runs (cont r atEdge)

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
