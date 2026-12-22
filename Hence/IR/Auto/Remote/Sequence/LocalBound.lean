import Hence.IR.Auto.Remote.LocalBound
import Hence.IR.Auto.Remote.Sequence.Trace

/-! Checkpoint analysis for the locked, mutable client. The common instruction
    and segment rules retain the actual debit (including the SSTORE stipend
    condition). Literal offsets also cover inline read continuations. -/
namespace Hence.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed WP
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Track the last two literal pushes for memory offsets and LOG payloads. The upper bound for
    memory expansion charges the entire expansion from empty memory. Dynamic
    offsets without a proof of boundedness are not assigned a price. -/
def Trace.quoteLocal : Trace → Option Nat → Option Nat → Option Nat
  | .op inst tail, top, _ => do
    let cost ← localOpLimit inst
    return cost + (← tail.quoteLocal (constant inst) (previous inst top))
  | .branch _ no yes, _, _ => do
    let a ← no.quoteLocal none none
    let b ← yes.quoteLocal none none
    return 10 + max a b
  | .self tail, _, _ | .msize tail, _, _ => (tail.quoteLocal none none).map (2 + ·)
  | .word k tail, _, _ => (tail.quoteLocal none none).map (3 + memCost (32*k+32) + ·)
  | .boundedLoad k tail, _, _ => (tail.quoteLocal none none).map (3 + memCost (32*k+32) + ·)
  | .mload tail, some off, _ | .mstore tail, some off, _ =>
    (tail.quoteLocal none none).map (3 + memCost (off+32) + ·)
  | .log k tail, some off, some n =>
    (tail.quoteLocal none none).map (375 + 375*k + 8*n + memCost (off+n) + ·)
  | .kernel k _ tail, _, _ => do
    let cost ← k.limit
    return cost + (← tail.quoteLocal none none)
  | .calc binOp reject tail, _, _ => (tail.quoteLocal none none).map ((Checked.Op.bin binOp).fee reject + ·)
  | .mul tail, _, _ => (tail.quoteLocal none none).map (5 + ·)
  | .shl tail, _, _ | .shr tail, _, _ => (tail.quoteLocal none none).map (3 + ·)
  | .invoke .., _, _ | .direct .., _, _ | .move .., _, _
  | .done, _, _ | .reply, _, _ | .revert, _, _ | .reason, _, _ => some 0
  | _, _, _ => none

def Trace.localLimit (tr : Trace) : Option Nat := tr.quoteLocal none none

/-- All possible continuations of this segment. A branch costs the maximum
    of its arms, with duplicate continuations harmless. -/
def Trace.frontier : Trace → List Trace
  | .op _ tail | .self tail | .word _ tail | .boundedLoad _ tail | .mload tail | .mstore tail
  | .log _ tail | .msize tail | .mul tail | .shl tail | .shr tail => tail.frontier
  | .branch _ no yes => no.frontier ++ yes.frontier
  | .kernel _ _ tail | .calc _ _ tail => .revert :: tail.frontier
  | edge => [edge]

variable {σ : Type} {j entry : State} {f : World.Frame}
  {Q : Postcondition σ} {pc : Nat} {xs ws : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} {tr : Trace}
  {limit budget : Nat} {K : Process → Prop}

private theorem Trace.within {top second : Option Nat}
    (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f Q tr xs t ws prog)
    (bound : tr.quoteLocal top second = some limit) (known : Known top xs)
    (prior : Known second xs.tail)
    (finish : ∀ edge ∈ tr.frontier, ∀ pc xs ws t p,
      edge.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true →
      Models j f Q edge xs t ws prog → Point j f true pc xs ws t p → Staged j true p → K p) :
    Within j f true entry K limit pc xs ws t := by
  unfold Models at proof
  induction tr generalizing pc xs t ws top second limit with
  | op step tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    simp only [quoteLocal,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨n,hn,m,rest,rfl⟩ := bound
    rw [← localOpLimit_eq hn ws.length]
    exact Within.emitOp ready proof.1 first (marked known proof.2)
      (fun _ _ _ h => ih last h.2.2 rest h.1 h.2.1 finish)
  | mul tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown unknown finish).pureOp (g:=5) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shl tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown unknown finish).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shr tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown unknown finish).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | self tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact Within.self (ih ok.2 proof rest unknown unknown finish) ok.1 (by assumption)
  | word k tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      refine ((ih ok.2 proof rest unknown unknown finish).pureOp
        (g:=3 + expand (payload ws) (32*k) 32) ?_ (by omega) room).weaken ?_
      · simp only [EVM.step,ok.1,Sparse.put_payload]
      · have := expand_le (payload ws) (32*k); omega
  | msize tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown unknown finish).pureOp (g:=2) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1,payload_size,show EVM.words (32*ws.length) = ws.length by
      unfold EVM.words; omega]
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [quoteLocal,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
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
        have arm := ih ok.1.2 (proof.1 eq) ha unknown unknown
          (fun e he => finish e (List.mem_append_left _ he))
        exact (arm.pureOp path (by decide) room).weaken (by omega)
      rw [ite_eq_right eq] at path
      have arm := jh ok.2 (proof.2 eq) hb unknown unknown
        (fun e he => finish e (List.mem_append_right _ he))
      exact (arm.pureOp path (by decide) room).weaken (by omega)
  | mload tail ih =>
    rcases xs with _|⟨off,xs⟩ <;> try contradiction
    cases top with
    | none => contradiction
    | some n =>
      have eq := Option.some.inj (known n rfl)
      change off = n at eq
      subst n
      simp only [quoteLocal,Option.map_eq_some_iff] at bound
      obtain ⟨n,rest,rfl⟩ := bound
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        refine ((ih ok.2 proof rest unknown unknown finish).pureOp
          (g:=3 + expand (payload ws) off 32) ?_ (by omega) h.2).weaken ?_
        · obtain ⟨read,mem⟩ := Sparse.load_payload ws (off/32)
          rw [show 32 * (off/32) = off by omega] at read mem
          simp only [EVM.step,ok.1,read,mem]
        · have := expand_le (payload ws) off; omega
  | boundedLoad k tail ih =>
    rcases xs with _|⟨off,xs⟩ <;> try contradiction
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      refine ((ih ok.2 proof rest unknown unknown finish).pureOp
        (g:=3 + expand (payload ws) off 32) ?_ (by omega) h.2.1).weaken ?_
      · obtain ⟨read,mem⟩ := Sparse.load_payload ws (off/32)
        rw [show 32 * (off/32) = off by omega] at read mem
        simp only [EVM.step,ok.1,read,mem]
      · have le : EVM.words (off+32) ≤ EVM.words (32*k+32) := by unfold EVM.words; omega
        have cost : memCost (off+32) ≤ memCost (32*k+32) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ le)
            (Nat.div_le_div_right (Nat.pow_le_pow_left le 2))
        have := expand_le (payload ws) off
        omega
  | mstore tail ih =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    cases top with
    | none => contradiction
    | some n =>
      have eq := Option.some.inj (known n rfl)
      change off = n at eq
      subst n
      simp only [quoteLocal,Option.map_eq_some_iff] at bound
      obtain ⟨n,rest,rfl⟩ := bound
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        refine ((ih ok.2 proof rest unknown unknown finish).pureOp
          (g:=3 + expand (payload ws) off 32) ?_ (by omega) h.2).weaken ?_
        · have put := Sparse.put_payload ws (off/32) v
          rw [show 32 * (off/32) = off by omega] at put
          simp only [EVM.step,ok.1,put]
        · have := expand_le (payload ws) off; omega
  | kernel k ret tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    simp only [quoteLocal,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨cap,priced,n,rest,rfl⟩ := bound
    rw [eval] at proof
    apply Within.checkedKernel first proof priced
    · intro ys deny lim bad
      apply Within.stop
      intro p pt staged
      apply finish .revert (by simp [frontier]) _ _ _ _ p _ _ pt staged
      · exact deny
      · unfold Models
        rw [eval]
        exact ⟨lim,bad⟩
    · intro ys pass
      exact ih last pass rest unknown unknown (fun e mem => finish e (List.mem_cons_of_mem _ mem))
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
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
      exact ih last pass rest unknown unknown (fun e mem => finish e (List.mem_cons_of_mem _ mem))
  | log k tail ih =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    rcases top with _|o <;> try contradiction
    rcases second with _|len <;> try contradiction
    have ho : off = o := Option.some.inj (known o rfl)
    have hn : n = len := Option.some.inj (prior len rfl)
    subst o len
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨cost,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      refine (Within.log (ih ok.2 proof rest unknown unknown finish) ready ok.1.2
        ok.1.1 h.1 h.2.1 h.2.2).weaken ?_
      unfold Journal.price expand
      split <;> omega
  | invoke | direct | move | done | reply | revert | reason =>
    simp only [quoteLocal,Option.some.injEq] at bound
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
  tr.within ready ok proof computed unknown unknown
    (fun edge he pc xs ws t _ chk model pt stage => ⟨edge,he,pc,xs,ws,t,chk,model,pt,stage⟩)

variable {p : Process}
/-- Backward composition. The caller provides funding for possible
    continuations only. The local price is computed from the checked trace. -/
theorem Trace.runs {success : Bool} {R : Outcome → Prop} (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f Q tr xs t ws prog) (computed : tr.localLimit = some limit)
    (pt : Point j f true pc xs ws t p) (stage : Staged j true p)
    (cont : ∀ r, tr.AtEdge j f Q prog r → Reserve.Runs (payment entry r) budget R success) :
    Reserve.Runs (payment entry p) (limit + budget) R success := by
  obtain ⟨r,path,atEdge⟩ := tr.segment (entry:=entry) ready ok proof computed p pt stage
  exact path.runs (cont r atEdge)

end Hence.IR.Auto.FrameProof.Remote.Sequence
