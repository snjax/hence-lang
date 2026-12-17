import FormalEVM.IR.Auto.Remote.LocalBound
import FormalEVM.IR.Auto.Remote.Meter
import FormalEVM.IR.Auto.Remote.Link

/-! Derive the maximum required gas of locally executing actions from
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

mutual
/-- Checked arithmetic and conditional reverts preserve the memory built by
earlier steps. Include the full continuation even if an earlier guard fails. -/
def MemoryPath.limit : Nat → MemoryPath → Nat
  | _, [] => 0
  | n, .step op :: ops => emitLimit n op + MemoryPath.limit (emitWords n op) ops
  | n, .calc op reject :: ops => (Checked.Op.bin op).fee reject + MemoryPath.limit n ops
  | n, .deny _ :: ops => 10 + MemoryPath.limit n ops

  | n, b :: ops => 10 + max (MemoryPath.limit n ops) (MemoryPath.branchLimit n b)
termination_by structural _ ops => ops

def MemoryPath.branchLimit : Nat → MemoryOp → Nat
  | n, .branch _ yes => MemoryPath.limit n yes
  | _, _ => 0
termination_by structural _ op => op
end

/-- Price up to, but excluding, the terminal release or denial. A kernel
without a checked bound remains unpriced. -/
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
  | .memory ops => some (MemoryPath.limit 0 ops)

variable {j : State} {f : World.Frame} {pc cap : Nat} {xs ws : List Nat}
    {Q : LocalPost} {t : Storage.State} {tr : Flow} {locked ack : Bool}

/-- A true ABI word costs 13 gas plus at most one new word of memory.
Reserve the release on either path, just as for a STOP-only entry. -/
def exitCap (ack : Bool) : Nat := 104 + if ack then 16 else 0

def Terminal (j : State) (ack : Bool) (q : Process) : Prop :=
  ∀ gas, exitCap ack ≤ gas → payment j q gas ≠ some ⟨j,.exception,0,[]⟩

private theorem rejected (ok : Region.sees (j.ledger.code f.codeAt) pc
    [.op 91,.op 95,.op 95,.op 253] = true) (lim : xs.length ≤ 1022) :
    Within (locked := locked) j f true j (Terminal j ack) 0 pc xs ws t := by
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  apply Within.stop
  intro p pt _ gas high
  unfold exitCap at high
  rw [pt.billRevert j ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ lim,debit,ite_eq_right (by omega)]
  simp

private theorem paidReply {p : Process}
    (ok : Region.sees (image p) p.cpu.pc (replyOps ack) = true)
    (lim : p.cpu.stack.length ≤ 1022) (high : (if ack then 16 else 0) ≤ p.env.gas) :
    eval j p ≠ some ⟨j,.exception,0,[]⟩ := by
  cases ack
  · simp only [replyOps,Bool.false_eq_true,ite_false,Region.sees,Bool.and_eq_true,
      decide_eq_true_eq,and_true] at ok
    have stop : EVM.step (image p) (Pure.input p.env) p.cpu = .halt 0 false [] := by
      simp only [EVM.step,ok]
    rw [halt (halt_pure stop (Nat.zero_le _)) j]
    simp [World.Execution.close]
  let pc := p.cpu.pc
  let xs := p.cpu.stack
  let mem := p.cpu.memory
  change xs.length ≤ 1022 at lim
  change 16 ≤ p.env.gas at high
  change Region.sees (image p) pc (replyOps true) = true at ok
  simp only [replyOps,ite_true,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  obtain ⟨⟨one,lit⟩,off,store,⟨size,len⟩,base,ret⟩ := ok
  let m := put mem 0 (EVM.write 32 1)
  have path : EVM.Path (image p) (Pure.input p.env) ⟨pc,xs,mem⟩
      (3+(2+((3+expand mem 0 32)+(3+(2+0))))) ⟨pc+7,0::32::xs,m⟩ := by
    refine .cons (Proof.Steps.push1 one lit) (by simp; omega) ?_
    refine .cons (b := ⟨pc+3,0::1::xs,mem⟩) (by simp only [EVM.step,off]) (by simp; omega) ?_
    refine .cons (b := ⟨pc+4,xs,m⟩) (by simp only [EVM.step,store]; rfl) (by simp; omega) ?_
    refine .cons (Proof.Steps.push1 size len) (by simp; omega) ?_
    exact .cons (b := ⟨pc+7,0::32::xs,m⟩) (by simp only [EVM.step,base]) (by simp; omega) (.refl _)
  have extra : expand mem 0 32 ≤ 3 := expand_le mem 0
  have fits : 0 + 32 ≤ m.length := by
    simp [m,put,show (EVM.write 32 1).isEmpty = false from rfl,write_length]
    omega
  rw [(Gate.Linear.pure (p:=p) path).paid (by omega) j]
  rw [halt (halt_pure (cost:=0) (revert:=false) (data:=EVM.slice m 0 32) ?_ (Nat.zero_le _)) j]
  · simp [World.Execution.close]
  change EVM.step (image p) (Pure.input p.env) ⟨pc+7,0::32::xs,m⟩ = _
  simp only [EVM.step,ret,paidMemory fits]

private theorem released (ready : Ready j f true)
    (ok : Region.sees (j.ledger.code f.codeAt) pc (finishOps locked ack) = true)
    (lim : xs.length ≤ 1022) :
    Within (locked := locked) j f true j (Terminal j ack) 0 pc xs ws t := by
  apply Within.stop
  intro p pt _ gas high
  unfold exitCap at high
  unfold payment
  have k := pt.fund gas
  cases locked
  · apply paidReply (ack:=ack)
    · rw [k.code,k.cpu]; exact ok
    · rw [k.cpu]; exact lim
    · change _ ≤ gas; omega
  simp only [finishOps, ite_true, Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  let q := Remote.fund p gas
  have release : Gate.Release (image q) q.cpu.pc := by
    rw [k.code,k.cpu]; exact ⟨ok.1,ok.2.1,ok.2.2.1⟩
  have path := release.path_rw (p:=q) (by rw [k.cpu]; exact lim)
    (by rw [k.env]; exact ready.writable rfl)
  rw [path.paid (show 104 ≤ gas by omega)]
  apply paidReply (ack:=ack)
  · change Region.sees (image q) (q.cpu.pc+3) (replyOps ack) = true
    rw [k.code,k.cpu]; exact ok.2.2.2
  · change q.cpu.stack.length ≤ 1022
    rw [k.cpu]; exact lim
  · change _ ≤ gas - 104; omega

private theorem Emit.within {ops : Emit} (ready : Ready j f true)
    (ok : ops.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) locked ack pc = true)
    (proof : ops.evalFrom (words (Pure.input f)) (Pure.input f) (context j f)
      j.ledger.state.timestamp.val Q xs t ws) :
    Within (locked := locked) j f true j (Terminal j ack) (ops.limit ws.length) pc xs ws t := by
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

theorem MemoryPath.within {ops : MemoryPath} (ready : Ready j f true)
    (ok : ops.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) locked ack pc = true)
    (proof : ops.eval (words (Pure.input f)) (Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q xs t ws) :
    Within (locked := locked) j f true j (Terminal j ack) (ops.limit ws.length) pc xs ws t := by
  induction ops using MemoryPath.induct generalizing pc xs ws t with
  | nil =>
    rw [eval] at proof
    split at proof <;> try contradiction
    exact released ready ok (by assumption)
  | step op ops ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [limit]
    refine Within.emitScoped (op:=op) (tail:=MemoryPath.eval _ _ _ _ _ Q ops)
      ready (by cases op <;> trivial) first proof ?_
    intro ys u zs h eq
    rw [← eq]
    exact ih last h
  | calcOp op reject ops ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    rw [limit]
    exact Within.checkedBin first proof (fun _ h lim _ => rejected h lim) (fun _ h => ih last h)
  | deny d ops ih =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨first,denial⟩ := Bool.and_eq_true_iff.mp first
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at first
    rw [limit]
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := Pure.input f)
        (s := xs) (x := v) (mem := payload ws) first.1 first.2
      by_cases eq : v = 0
      · rw [ite_eq_left eq] at path
        exact (ih last (proof.1 eq)).pureOp path (by decide) (by omega)
      rw [ite_eq_right eq] at path
      exact ((rejected (j:=j) (f:=f) (ws:=ws) (t:=t) denial room).pureOp path (by decide) (by omega)).weaken
        (Nat.add_le_add_left (Nat.zero_le _) _)
  | branch d yes no ih jh =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check, checkBranch, Region.sees, Bool.and_eq_true, decide_eq_true_eq, and_true] at ok
    simp only [limit, branchLimit]
    simp only [eval, evalBranch] at proof
    split at proof <;> try contradiction
    next room =>
      obtain ⟨fall,rfl,jump⟩ := proof
      have path := Proof.Steps.conditional (i := Pure.input f)
        (s := xs) (x := v) (mem := payload ws) ok.1.1 ok.2.1
      by_cases eq : v = 0
      · rw [ite_eq_left eq] at path
        exact ((ih ok.1.2 (fall eq)).pureOp path (by decide) room).weaken (by omega)
      rw [ite_eq_right eq] at path
      exact ((jh ok.2.2 (jump eq)).pureOp path (by decide) room).weaken (by omega)

private theorem simple {op : EmitOp} {tail : Flow}
    (ready : Ready j f true)
    (ok : op.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc = true)
    (empty : emitWords 0 op = 0)
    (step : op.eval (words (Pure.input f)) (Pure.input f) (context j f)
      j.ledger.state.timestamp.val (fun ys u _ => FrameProof.Models j f Q tail ys u) xs t [])
    (ih : ∀ ys u, FrameProof.Models j f Q tail ys u →
      Within (locked := locked) j f true j (Terminal j ack) cap (op.after pc) ys [] u) :
    Within (locked := locked) j f true j (Terminal j ack) (emitLimit 0 op + cap) pc xs [] t := by
  refine Within.emitScoped ready (by cases op <;> trivial) ok step ?_
  intro ys u zs h eq
  change zs.length = emitWords 0 op at eq
  rw [empty] at eq
  rw [List.eq_nil_of_length_eq_zero eq]
  exact ih _ _ h

private theorem Flow.within (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) locked ack pc = true)
    (proof : FrameProof.Models j f Q tr xs t)
    (bound : tr.localLimit = some cap) :
    Within (locked := locked) j f true j (Terminal j ack) cap pc xs [] t := by
  unfold FrameProof.Models at proof
  induction tr generalizing pc xs t cap with
  | emit ops =>
    simp only [localLimit,Option.some.injEq] at bound
    subst cap
    exact Emit.within ready ok proof
  | memory ops =>
    simp only [localLimit,Option.some.injEq] at bound
    subst cap
    exact MemoryPath.within ready ok proof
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
def BoundedReceipt (j : State) (f : World.Frame) (Q : LocalPost) (budget : Nat) (ack : Bool := false)
    (denial : EVM.Bytes := []) : Prop :=
  ∃ cost need rev t, cost ≤ need ∧ need ≤ budget ∧ Q rev t ∧ ∀ gas,
    run j {f with gas} = result j (patch j f.owner t) rev cost need gas ack denial

/-- At or above the reported ceiling, the semantic result (possibly a
deliberate rejection) determines the exit and the complete final journal. -/
theorem BoundedReceipt.runs {budget gas : Nat} {denial : EVM.Bytes}
    (receipt : BoundedReceipt j f Q budget ack denial) (enough : budget ≤ gas) :
    ∃ cost rev t, cost ≤ budget ∧ Q rev t ∧ run j {f with gas} =
      some ⟨patch j f.owner t, if rev then .reverted denial else .returned (successBytes ack),gas-cost,[]⟩ := by
  obtain ⟨cost,need,rev,t,price,upper,post,proof⟩ := receipt
  refine ⟨cost,rev,t,Nat.le_trans price upper,post,?_⟩
  rw [proof,result,ite_eq_right (by omega)]

/-- Reuse the all-gas execution receipt. A certified segment to a terminal
    supplies a cap on its non-exceptional threshold, independent of the DSL. -/
theorem Prefix.boundTail {p : Bucket.Plan} {h : DSL.Fixed.Header}
    {extra budget fee after : Nat} {start : Process} {denial : EVM.Bytes}
    (path : Prefix p h pc j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (receipt : Receipt j f Q ack denial)
    (pt : Point j f locked after [] [] (project j f.owner) start)
    (bill : payment j (proc f ⟨pc,[],[]⟩ j 0) = debit j [] fee fee (payment j start))
    (within : Within (locked := locked) j f true j (Terminal j ack) cap after [] [] (project j f.owner))
    (upper : FixedEntry.fee p f h + extra + fee + cap + exitCap ack ≤ budget) :
    BoundedReceipt j f Q budget ack denial := by
  obtain ⟨cost,need,rev,t,price,post,proof⟩ := receipt
  refine ⟨cost,need,rev,t,price,?_,post,proof⟩
  obtain ⟨q,⟨g,n,le,cap',_,_,invoice⟩,final⟩ :=
    within start pt (fun bad => by contradiction)
  apply Nat.le_of_not_gt
  intro low
  have bad := proof budget
  change (fun gas => run j {f with gas}) budget = _ at bad
  rw [result,ite_eq_left low,Remote.invoice path native,bill,invoice,
    debit,ite_eq_right (by omega),debit,ite_eq_right (by omega),
    debit,ite_eq_right (by omega)] at bad
  exact final _ (by omega) bad

theorem Prefix.bounded {p : Bucket.Plan} {h : DSL.Fixed.Header} {extra budget : Nat}
    (path : Prefix p h pc j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (ready : Ready j f true)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) true ack (pc+4) = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (priced : tr.localLimit = some cap)
    (upper : FixedEntry.fee p f h + extra + 105 + cap + exitCap ack ≤ budget) :
    BoundedReceipt j f Q budget ack := by
  have rw := ready.writable rfl
  refine path.boundTail native
    (path.acquire lock native rw (Flow.sound rfl rfl ready.free rw ok model))
    ?_ (acquireBill lock rw) (Flow.within ready ok model priced) upper
  exact ⟨rfl,rfl,(congrArg (·.ledger)
    (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩

theorem probeBill (probe : Gate.Release (j.ledger.code f.codeAt) pc)
    (rw : f.readOnly = false) :
    let start := proc f ⟨pc,[],[]⟩ j
    payment j (start 0) = debit j [] 104 104 (payment j (Gate.release (start 0))) := by
  intro start
  funext gas
  have hp := Gate.Release.path_rw (p:=start gas) probe (by simp [start,proc]) rw
  simp only [debit]
  split
  · exact hp.low (by assumption) _
  · exact hp.paid (Nat.le_of_not_lt (by assumption)) _

/-- Writable local code may keep the transient slot at zero. The same
segment bound applies and the terminal reply needs no lock release. -/
theorem Prefix.boundedProbe {p : Bucket.Plan} {h : DSL.Fixed.Header} {extra budget : Nat}
    (path : Prefix p h pc j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (ready : Ready j f true)
    (probe : Gate.Release (j.ledger.code f.codeAt) pc)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) false ack (pc+3) = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (priced : tr.localLimit = some cap)
    (upper : FixedEntry.fee p f h + extra + 104 + cap + exitCap ack ≤ budget) :
    BoundedReceipt j f Q budget ack := by
  have rw := ready.writable rfl
  refine path.boundTail native
    (path.probe probe native rw ready.free (Flow.sound rfl rfl ready.free rw ok model))
    ?_ (probeBill probe rw) (Flow.within ready ok model priced) upper
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  change (writeTransient j f.owner 0 0).ledger = (patch j f.owner (project j f.owner)).ledger
  rw [idleSlot ready.free,patch_project]

/-- Direct local actions need no transient-prefix debit. The time budget
only assumes writable execution, as in the other two entry modes. -/
theorem Prefix.boundedDirect {p : Bucket.Plan} {h : DSL.Fixed.Header} {extra budget : Nat}
    (path : Prefix p h pc j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (ready : Ready j f true)
    (ok : tr.check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) false ack pc = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (priced : tr.localLimit = some cap)
    (upper : FixedEntry.fee p f h + extra + cap + exitCap ack ≤ budget) :
    BoundedReceipt j f Q budget ack := by
  have rw := ready.writable rfl
  refine path.boundTail (fee := 0) (start := proc f ⟨pc,[],[]⟩ j 0) native
    (path.direct native ready.free (Flow.sound rfl rfl ready.free rw ok model))
    ?_ debit.zero.symm (Flow.within ready ok model priced) upper
  exact ⟨rfl,rfl,(congrArg (·.ledger) (patch_project j f.owner)).symm,rfl,rfl⟩

end FormalEVM.IR.Auto.FrameProof
