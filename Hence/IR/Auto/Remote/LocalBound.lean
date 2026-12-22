import Hence.IR.Auto.Remote.Reserve
import Hence.IR.Auto.Remote.Trace

/-! Gas limits for stretches between external reads. The checker computes a
    limit from the same trace checked by the lifter. There is no user-supplied
    price for a stretch. The cap deliberately stops at GAS or the terminal
    instruction, whose cost is accounted for by the call or terminal rule. -/
namespace Hence.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed WP

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def constant : EmitOp → Option Nat
  | .next .zero => some 0
  | .next (.push _ n) => some n
  | _ => none

def localOpLimit : EmitOp → Option Nat
  | .log _ | .logFrom .. | .mstore => none
  | op => some (emitLimit 0 op)

/-- `top` tracks only the immediately preceding literal. The upper bound for
    memory expansion charges the entire expansion from empty memory. Dynamic
    offsets without a proof of boundedness are not assigned a price. -/
def Trace.quoteLocal : Trace → Option Nat → Option Nat
  | .op inst tail, _ => do
    let cost ← localOpLimit inst
    return cost + (← tail.quoteLocal (constant inst))
  | .branch _ no yes, _ => do
    let a ← no.quoteLocal none
    let b ← yes.quoteLocal none
    return 10 + max a b
  | .self tail, _ | .msize tail, _ => (tail.quoteLocal none).map (2 + ·)
  | .word k tail, _ => (tail.quoteLocal none).map (3 + memCost (32*k+32) + ·)
  | .boundedLoad k tail, _ =>
    (tail.quoteLocal none).map (3 + memCost (32*k+32) + ·)
  | .mload tail, some off | .mstore tail, some off =>
    (tail.quoteLocal none).map (3 + memCost (off+32) + ·)
  | .kernel k _ tail, _ => do
    let cost ← k.limit
    return cost + (← tail.quoteLocal none)
  | .calc binOp reject tail, _ => (tail.quoteLocal none).map ((Checked.Op.bin binOp).fee reject + ·)
  | .mul tail, _ => (tail.quoteLocal none).map (5 + ·)
  | .shl tail, _ | .shr tail, _ => (tail.quoteLocal none).map (3 + ·)
  | .invoke .., _ | .direct .., _ | .reply, _ | .done, _ | .revert, _ => some 0
  | _, _ => none

def Trace.localLimit (tr : Trace) : Option Nat := tr.quoteLocal none

/-- All possible continuations of this segment. A branch costs the maximum
    of its arms, with duplicate continuations harmless. -/
def Trace.frontier : Trace → List Trace
  | .op _ tail | .self tail | .word _ tail | .boundedLoad _ tail | .mload tail | .mstore tail
  | .msize tail | .mul tail | .shl tail | .shr tail => tail.frontier
  | .branch _ no yes => no.frontier ++ yes.frontier
  | .kernel _ _ tail | .calc _ _ tail => .revert :: tail.frontier
  | edge => [edge]

variable {σ : Type} {j entry : State} {f : World.Frame} {held locked : Bool}
  {Q : Postcondition σ} {pc : Nat} {xs ws : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} {tr : Trace}
  {limit budget : Nat} {K : Process → Prop}

/-- Pure blocks already have exact prices. Retain them as a single segment
    without replaying or summing individual instructions again. -/

private theorem Within.checkedPath {after paid : Nat} {ys : List Nat}
    (tail : Within j f held entry K budget after ys ws t locked)
    (steps : EVM.Path (j.ledger.code f.codeAt) (World.Pure.input f)
      ⟨pc,xs,payload ws⟩ paid ⟨after,ys,payload ws⟩) :
    Within j f held entry K (paid+budget) pc xs ws t locked := by
  intro p h staged
  have path : EVM.Path (image p) (World.Pure.input p.env) p.cpu paid ⟨after,ys,payload ws⟩ :=
    by rw [h.code,h.input,h.cpu]; exact steps
  let q := next p paid ⟨after,ys,payload ws⟩ p.journal
  have point : Point j f locked after ys ws t q := by
    refine ⟨?_,h.depth,h.ledger,h.slots,rfl⟩
    unfold q next
    rw [h.env]
  obtain ⟨r,segment,k⟩ := tail q point staged
  exact ⟨r,(Segment.linear (q:=q) (a:=paid)
    (fun n => Gate.Linear.pure (p:=fund p n) path) rfl rfl).join segment,k⟩

/-- The budget and the return or denial path come from one certificate
over this image. An unpriced subroutine cannot discharge this rule. -/
theorem Within.checkedKernel {k : Kernel} {ret cap : Nat}
    {bad : Prop} {cont : List Nat → Prop}
    (ok : k.check (j.ledger.code f.codeAt)
      (jumpdests (j.ledger.code f.codeAt)) pc ret = true)
    (model : k.eval ret xs bad cont)
    (priced : k.limit = some cap)
    (deny : ∀ ys : List Nat, Region.sees (j.ledger.code f.codeAt) k.reject
      [.op 91,.op 95,.op 95,.op 253] = true → ys.length ≤ 1022 → bad →
      Within j f held entry K 0 k.reject ys ws t locked)
    (next : ∀ ys, cont ys → Within j f held entry K budget ret ys ws t locked) :
    Within j f held entry K (cap + budget) pc xs ws t locked := by
  apply Kernel.resumePriced (Pure.input f) (payload ws) ok model
  · intro paid ys fit path bytes lim failed
    have seen : Region.sees (j.ledger.code f.codeAt) k.reject
        [.op 91,.op 95,.op 95,.op 253] = true := by
      simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true]
      exact ⟨bytes.label,bytes.offset,bytes.size,bytes.revert⟩
    exact ((deny ys seen lim failed).checkedPath path).weaken
      (Nat.add_le_add (fit cap priced) (Nat.zero_le _))
  · intro paid ys fit path pass
    exact ((next ys pass).checkedPath path).weaken (Nat.add_le_add_right (fit cap priced) _)

/-- The same checked arithmetic block precedes a continuation on success
    and a verified rejection boundary on overflow, underflow or zero divisor.
    Its exact price comes from the ordinary checked-instruction certificate. -/
theorem Within.checkedBin {op : Checked.Bin} {reject x y : Nat}
    {bad : Prop} {cont : List Nat → Prop}
    (ok : Arithmetic.check (j.ledger.code f.codeAt)
      (jumpdests (j.ledger.code f.codeAt)) pc reject op = true)
    (model : Arithmetic.eval op x y xs bad cont)
    (deny : ∀ ys : List Nat, Region.sees (j.ledger.code f.codeAt) reject
      [.op 91,.op 95,.op 95,.op 253] = true → ys.length ≤ 1022 → bad →
      Within j f held entry K 0 reject ys ws t locked)
    (next : ∀ ys, cont ys → Within j f held entry K budget (Arithmetic.nextPC pc reject op) ys ws t locked) :
    Within j f held entry K ((Checked.Op.bin op).fee reject + budget) pc (x::y::xs) ws t locked := by
  simp only [Arithmetic.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨wx,wy,room,fail,pass⟩ := model
  have path := Checked.Op.path (i := Pure.input f) (m := payload ws) (xs := [x,y])
    (.bin op) ok.1.1 room (by simp) (by simp [wx,wy]) ok.2
  simp only [Checked.Op.exec,Checked.Op.run] at path
  cases h : op.eval x y with
  | none =>
    rw [h] at path
    obtain ⟨ys,lim,path⟩ := path
    exact ((deny ys ok.1.2 lim (fail h)).weaken (Nat.zero_le budget)).checkedPath path
  | some z =>
    rw [h] at path
    change Checked.Runs _ _ _ _ _ _ _ _ _ (some [z]) at path
    obtain ⟨words,path⟩ := path
    exact (next _ (pass z h (Checked.words_cons.mp words).1)).checkedPath path

def Known (top : Option Nat) (xs : List Nat) :=
  ∀ n, top = some n → xs.head? = some n

theorem unknown {ys : List Nat} : Known none ys := by intro _ h; contradiction

/-- At a literal push the previous top is still known one position down.
    All other instructions discard both facts. -/
def previous (step : EmitOp) (top : Option Nat) :=
  if (constant step).isSome then top else none

theorem marked {top : Option Nat} {step : EmitOp} {tail : List Nat → Storage.State → List Nat → Prop}
    {data : Nat → Nat} {i : Input} {e : Storage.Env} {time : Nat}
    (before : Known top xs)
    (h : step.eval data i e time tail xs t ws) :
    step.eval data i e time (fun ys u zs =>
      Known (constant step) ys ∧ Known (previous step top) ys.tail ∧ tail ys u zs) xs t ws := by
  suffices step = .next .zero ∨ (∃ w n, step = .next (.push w n)) ∨ constant step = none by
    rcases this with rfl|⟨w,n,rfl⟩|eq
    · simp [EmitOp.eval,Op.exec,Known,constant,previous] at h ⊢; exact ⟨h.1,before,h.2⟩
    · by_cases yes : 1 ≤ w ∧ w ≤ 32
      · simp [EmitOp.eval,Op.exec,Known,constant,previous,yes] at h ⊢; exact ⟨h.1,before,h.2⟩
      · simp [EmitOp.eval,Op.exec,yes] at h
    · rw [previous,eq,ite_eq_right (by decide)]
      simpa only [show ∀ ys, Known none ys from fun _ => unknown,true_and] using h
  cases step
  case next op => cases op <;> simp [constant]
  all_goals exact Or.inr (Or.inr rfl)

theorem localOpLimit_eq {step : EmitOp} {n : Nat} (ok : localOpLimit step = some n)
    (size : Nat) : emitLimit size step = n := by
  cases step <;> simp [localOpLimit,emitLimit] at ok ⊢ <;> exact ok

theorem expand_le (m : EVM.Bytes) (off : Nat) : expand m off 32 ≤ memCost (off+32) := by
  unfold expand
  split <;> omega

private theorem Trace.within {top : Option Nat}
    (ready : Ready j f held)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f held Q tr xs t ws prog)
    (bound : tr.quoteLocal top = some limit) (known : Known top xs)
    (finish : ∀ edge ∈ tr.frontier, ∀ pc xs ws t p,
      edge.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true →
      Models j f held Q edge xs t ws prog → Point j f held pc xs ws t p → Staged j held p → K p) :
    Within j f held entry K limit pc xs ws t := by
  unfold Models at proof
  induction tr generalizing pc xs t ws top limit with
  | op step tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    simp only [quoteLocal,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨n,hn,m,rest,rfl⟩ := bound
    rw [← localOpLimit_eq hn ws.length]
    exact Within.emitOp ready proof.1 first (marked known proof.2)
      (fun _ _ _ h => ih last h.2.2 rest h.1 finish)
  | mul tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown finish).pureOp (g:=5) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shl tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown finish).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shr tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown finish).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | self tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact Within.self (ih ok.2 proof rest unknown finish) ok.1 (by assumption)
  | word k tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      refine ((ih ok.2 proof rest unknown finish).pureOp
        (g:=3 + expand (payload ws) (32*k) 32) ?_ (by omega) room).weaken ?_
      · simp only [EVM.step,ok.1,Sparse.put_payload]
      · have := expand_le (payload ws) (32*k); omega
  | msize tail ih =>
    simp only [quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih ok.2 proof rest unknown finish).pureOp (g:=2) ?_ (by decide) (by simp; omega)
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
        have arm := ih ok.1.2 (proof.1 eq) ha unknown
          (fun e he => finish e (List.mem_append_left _ he))
        exact (arm.pureOp path (by decide) room).weaken (by omega)
      rw [ite_eq_right eq] at path
      have arm := jh ok.2 (proof.2 eq) hb unknown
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
        refine ((ih ok.2 proof rest unknown finish).pureOp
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
      refine ((ih ok.2 proof rest unknown finish).pureOp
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
        refine ((ih ok.2 proof rest unknown finish).pureOp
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
      exact ih last pass rest unknown (fun e mem => finish e (List.mem_cons_of_mem _ mem))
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
      exact ih last pass rest unknown (fun e mem => finish e (List.mem_cons_of_mem _ mem))
  | invoke | direct | reply | done | revert =>
    simp only [quoteLocal,Option.some.injEq] at bound
    subst limit
    exact Within.stop (fun p pt s => finish _ (by simp [frontier]) _ _ _ _ _ ok proof pt s)

/-- At an actual boundary the same frame, continuation, and proof of byte
    coverage are available. In particular the continuation does not have to
    assume a successful peer invocation or guess the next local state. -/
def Trace.AtEdge (tr : Trace) (j : State) (f : World.Frame) (held : Bool)
    (Q : Postcondition σ) (prog : DSL.Fixed.Flow (Result σ)) (p : Process) :=
  ∃ edge ∈ tr.frontier, ∃ pc xs ws t,
    edge.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true ∧
    Models j f held Q edge xs t ws prog ∧ Point j f held pc xs ws t p ∧ Staged j held p

theorem Trace.segment (ready : Ready j f held)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f held Q tr xs t ws prog) (computed : tr.localLimit = some limit) :
    Within j f held entry (tr.AtEdge j f held Q prog) limit pc xs ws t :=
  tr.within ready ok proof computed unknown
    (fun edge he pc xs ws t _ chk model pt stage => ⟨edge,he,pc,xs,ws,t,chk,model,pt,stage⟩)

variable {p q : Process} {a b : Nat}
theorem Segment.runs {success : Bool} {Q : Outcome → Prop} (h : Segment entry p q a)
    (tail : Reserve.Runs (payment entry q) b Q success) : Reserve.Runs (payment entry p) (a+b) Q success := by
  obtain ⟨cost,need,ok,cap,_,_,eq⟩ := h
  rw [eq]
  exact tail.prepend.weaken (by unfold Reserve.localCost; omega)

/-- Backward composition. The caller provides funding for possible
    continuations only. The local price is computed from the checked trace. -/
theorem Trace.runs {success : Bool} {R : Outcome → Prop} (ready : Ready j f held)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (proof : Models j f held Q tr xs t ws prog) (computed : tr.localLimit = some limit)
    (pt : Point j f held pc xs ws t p) (stage : Staged j held p)
    (cont : ∀ r, tr.AtEdge j f held Q prog r → Reserve.Runs (payment entry r) budget R success) :
    Reserve.Runs (payment entry p) (limit + budget) R success := by
  obtain ⟨r,path,atEdge⟩ := tr.segment (entry:=entry) ready ok proof computed p pt stage
  exact path.runs (cont r atEdge)

end Hence.IR.Auto.FrameProof.Remote
