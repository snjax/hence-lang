import FormalEVM.IR.Auto.Remote.LocalBound
import FormalEVM.IR.Auto.Remote.Meter
import FormalEVM.IR.Auto.Remote.Link

/-! Derive the maximum required gas of locked, locally executing actions from
their checked code. The all-gas receipt remains the source of exact semantics.
We bound its threshold by proving the same execution cannot fault at the cap. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM World World.Execution WP Remote
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-- Emit's MSTORE appends a word, so log sizes are known even for multiple events. -/
def Emit.limit : Nat → Emit → Nat
  | _, [] => 0
  | n, op::ops => emitLimit n op + Emit.limit (emitWords n op) ops

/-- Price up to, but excluding, the terminal release or denial. A kernel
without a checked bound and unsupported memory traces remain unpriced. -/
def Flow.localLimit : Flow → Option Nat
  | .next op tail => tail.localLimit.map (op.maxGas + ·)
  | .go _ tail => tail.localLimit.map (8 + ·)
  | .store tail => tail.localLimit.map (emitLimit 0 .store + ·)
  | .xor tail => tail.localLimit.map (emitLimit 0 .xor + ·)
  | .clock tail => tail.localLimit.map (emitLimit 0 .clock + ·)
  | .pre op tail => tail.localLimit.map (emitLimit 0 op + ·)
  | .branch _ no yes => do
    let a ← no.localLimit
    let b ← yes.localLimit
    return 10 + max a b
  | .invoke k _ tail => do
    let cap ← k.limit
    return cap + (← tail.localLimit)
  | .calc op reject tail => tail.localLimit.map ((Checked.Op.bin op).fee reject + ·)
  | .done | .revert => some 0
  | .emit ops => some (Emit.limit 0 ops)
  | .memory _ => none

variable {j : State} {f : World.Frame} {pc cap : Nat} {xs ws : List Nat}
    {Q : LocalPost} {t : Storage.State} {tr : Flow}

private def Terminal (j : State) (q : Process) : Prop :=
  ∀ gas, 104 ≤ gas → payment j q gas ≠ some ⟨j,.exception,0,[]⟩

private theorem rejected (ok : Region.sees (j.ledger.code f.codeAt) pc
    [.op 91,.op 95,.op 95,.op 253] = true) (lim : xs.length ≤ 1022) :
    Within j f true j (Terminal j) 0 pc xs ws t := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  apply Within.stop
  intro p pt _ gas high
  rw [pt.billRevert j ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ lim,debit,ite_eq_right (by omega)]
  simp

private theorem released (ready : Ready j f true)
    (ok : Region.sees (j.ledger.code f.codeAt) pc (finishOps true false) = true)
    (lim : xs.length ≤ 1022) :
    Within j f true j (Terminal j) 0 pc xs ws t := by
  simp only [finishOps,replyOps,↓reduceIte,Bool.false_eq_true,Region.sees,
    Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  apply Within.stop
  intro p pt _ gas high
  rw [pt.billDone j ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ ok.2.2.2 lim,debit,ite_eq_right (by omega)]
  simp

private theorem Emit.within {ops : Emit} (ready : Ready j f true)
    (ok : ops.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) true false pc = true)
    (proof : ops.evalFrom (words (Pure.input f)) (Pure.input f) (context j f)
      j.ledger.state.timestamp.val Q xs t ws) :
    Within j f true j (Terminal j) (ops.limit ws.length) pc xs ws t := by
  induction ops generalizing pc xs ws t with
  | nil =>
    rw [evalFrom] at proof
    split at proof <;> try contradiction
    exact released ready ok (by assumption)
  | cons op ops ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [limit]
    refine Within.emitScoped (op:=op) (tail:=Emit.evalFrom _ _ _ _ Q ops)
      ready (by cases op <;> trivial) first proof ?_
    intro ys u zs h eq
    rw [← eq]
    exact ih last h

private theorem simple {op : EmitOp} {tail : Flow}
    (ready : Ready j f true)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (empty : emitWords 0 op = 0)
    (step : op.eval (words (Pure.input f)) (Pure.input f) (context j f)
      j.ledger.state.timestamp.val (fun ys u _ => FrameProof.Models j f Q tail ys u) xs t [])
    (ih : ∀ ys u, FrameProof.Models j f Q tail ys u →
      Within j f true j (Terminal j) cap (op.after pc) ys [] u) :
    Within j f true j (Terminal j) (emitLimit 0 op + cap) pc xs [] t := by
  refine Within.emitScoped ready (by cases op <;> trivial) ok step ?_
  intro ys u zs h eq
  change zs.length = emitWords 0 op at eq
  rw [empty] at eq
  rw [List.eq_nil_of_length_eq_zero eq]
  exact ih _ _ h

private theorem Flow.within (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) true false pc = true)
    (proof : FrameProof.Models j f Q tr xs t)
    (bound : tr.localLimit = some cap) :
    Within j f true j (Terminal j) cap pc xs [] t := by
  unfold FrameProof.Models at proof
  induction tr generalizing pc xs t cap with
  | emit ops =>
    simp only [localLimit,Option.some.injEq] at bound
    subst cap
    exact Emit.within ready ok proof
  | memory => contradiction
  | done | revert =>
    simp only [localLimit,Option.some.injEq] at bound
    subst cap
    rw [eval] at proof
    split at proof <;> try contradiction
    first | exact released ready ok (by assumption) | exact rejected ok (by assumption)
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [localLimit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨a,ha,b,hb,rfl⟩ := bound
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := Pure.input f)
        (s := xs) (x := x) (mem := payload []) ok.1.1.1 ok.1.1.2
      by_cases eq : x = 0
      · rw [ite_eq_left eq] at path
        exact ((ih ok.1.2 (proof.1 eq) ha).pureOp path (by decide) room).weaken (by omega)
      rw [ite_eq_right eq] at path
      exact ((jh ok.2 (proof.2 eq) hb).pureOp path (by decide) room).weaken (by omega)
  | invoke k ret tail ih =>
    simp only [localLimit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨a,ha,b,hb,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    exact Within.checkedKernel first proof ha (fun _ h lim _ => rejected h lim)
      (fun _ h => ih last h hb)
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    exact Within.checkedBin first proof (fun _ h lim _ => rejected h lim) (fun _ h => ih last h rest)
  | pre op tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    refine Within.emitScoped (op:=op) ready (by cases op <;> trivial) first proof ?_
    rintro ys u zs ⟨rfl,h⟩ _
    exact ih last h rest
  | next op tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact simple (op:=.next op) (tail:=tail) (Q:=Q) (cap:=n) ready first rfl proof
      (fun _ _ h => ih last h rest)
  | go d tail ih =>
    rcases xs with _|⟨x,xs⟩ <;> try contradiction
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact simple (op:=.go d) (tail:=tail) (Q:=Q) (cap:=n) ready first rfl proof
      (fun _ _ h => ih last h rest)
  | store tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact simple (op:=.store) (tail:=tail) (Q:=Q) (cap:=n) ready first rfl proof
      (fun _ _ h => ih last h rest)
  | xor tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact simple (op:=.xor) (tail:=tail) (Q:=Q) (cap:=n) ready first rfl proof
      (fun _ _ h => ih last h rest)
  | clock tail ih =>
    simp only [localLimit,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact simple (op:=.clock) (tail:=tail) (Q:=Q) (cap:=n) ready first rfl proof
      (fun _ _ h => ih last h rest)

/-- The numerical estimate bounds both consumption and the required gas,
on successful and reverting paths alike. -/
def BoundedReceipt (j : State) (f : World.Frame) (Q : LocalPost) (budget : Nat) : Prop :=
  ∃ cost need rev t, cost ≤ need ∧ need ≤ budget ∧ Q rev t ∧ ∀ gas,
    run j {f with gas} = result j (patch j f.owner t) rev cost need gas

/-- At or above the reported ceiling, the semantic result (possibly a
deliberate rejection) determines the exit and the complete final journal. -/
theorem BoundedReceipt.runs {budget gas : Nat}
    (receipt : BoundedReceipt j f Q budget) (enough : budget ≤ gas) :
    ∃ cost rev t, cost ≤ budget ∧ Q rev t ∧ run j {f with gas} =
      some ⟨patch j f.owner t, if rev then .reverted [] else .returned [],gas-cost,[]⟩ := by
  obtain ⟨cost,need,rev,t,price,upper,post,proof⟩ := receipt
  refine ⟨cost,rev,t,Nat.le_trans price upper,post,?_⟩
  rw [proof,result,ite_eq_right (by omega)]
  rfl

theorem Prefix.bounded {p : Bucket.Plan} {h : DSL.Fixed.Header} {extra budget : Nat}
    (path : Prefix p h pc j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (ready : Ready j f true)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) true false (pc+4) = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (priced : tr.localLimit = some cap)
    (upper : FixedEntry.fee p f h + extra + 105 + cap + 104 ≤ budget) :
    BoundedReceipt j f Q budget := by
  have rw := ready.writable rfl
  obtain ⟨cost,need,rev,t,price,post,proof⟩ :=
    path.acquire lock native rw (Flow.sound rfl rfl ready.free rw ok model)
  refine ⟨cost,need,rev,t,price,?_,post,proof⟩
  let start := Gate.acquire (proc f ⟨pc,[],[]⟩ j 0)
  obtain ⟨q,⟨g,n,le,cap',_,_,invoice⟩,final⟩ :=
    Flow.within ready ok model priced start
      ⟨rfl,rfl,(congrArg (·.ledger)
        (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩
      (fun bad => by contradiction)
  apply Nat.le_of_not_gt
  intro low
  have bad := proof budget
  change (fun gas => run j {f with gas}) budget = _ at bad
  rw [result,ite_eq_left low,Remote.invoice path native,acquireBill lock rw,invoice,
    debit,ite_eq_right (by omega),debit,ite_eq_right (by omega),
    debit,ite_eq_right (by omega)] at bad
  exact final _ (by omega) bad

end FormalEVM.IR.Auto.FrameProof
