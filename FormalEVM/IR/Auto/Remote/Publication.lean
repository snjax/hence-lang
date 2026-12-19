import FormalEVM.IR.Auto.Remote.Sequence.Table
import FormalEVM.IR.Auto.Remote.Sequence.LocalBound
import FormalEVM.IR.Auto.HistoryBounds
import FormalEVM.World.WriteSet
import FormalEVM.IR.Auto.ProjectionWidths

/-! A single publication, optionally after a sequence of closed strict calls.
    The local linearization point precedes the child. All budgets, all child
    outcomes and their complete journals are retained, including self-calls.
    No gate at the callee, token postcondition or callback bound is assumed. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Publication
open EVM World World.Execution DSL.Fixed WP AbiCall
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

abbrev Peers := List (Address × EVM.Bytes)

variable {init : State} {peers : Peers}
variable {σ : Type} {j : State} {f : World.Frame} {tr : Sequence.Trace} {p q : Process}
  {xs ws : List Nat} {pc ret : Nat} {t : Storage.State} {c : EVM.Bytes}
  {prog : DSL.Fixed.Flow (Result σ)} {Q : Postcondition σ} {limit : Nat}

/-- Only the actual post-child journal can be returned. On rejection the
    transaction rolls back to the parent entry, keeping attempted observations. -/
def respond (mode : Ack) (j : State) (q : Process) (ex : Exit) : Option Outcome :=
  if mode.allowed ex then
    if q.env.gas < mode.price ex then some ⟨j,.exception,0,q.observations⟩
    else some ⟨q.journal,.returned [],q.env.gas - mode.price ex,q.observations⟩
  else Gate.rejected j q (mode.price ex + 5)

theorem settled (stop : ((image q)[ret]?.getD 0).toNat = 0) (mode : Ack)
    (entry : State) (rest : List Nat) (ex : Exit) :
    mode.settle entry q ret rest ex = respond mode entry q ex := by
  unfold Ack.settle respond
  split <;> try rfl
  split <;> try rfl
  let v := skip q (mode.price ex) ret rest
  have last : EVM.step (image v) (Pure.input v.env) v.cpu = .halt 0 false [] := by
    change EVM.step (image q) _ ⟨ret,rest,q.cpu.memory⟩ = _
    simp only [EVM.step,stop]
  exact halt (halt_pure last (Nat.zero_le _)) entry

/-- This is the entire continuation. In particular it cannot use an
    entry-time balance to overwrite a nested operation. -/
def interaction (j : State) (q : Process) (target : Address) (args : EVM.Bytes)
    (mode : Ack) (rest : List Nat) : Option Outcome :=
  if q.env.gas < fee q target then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then respond mode j (declined q target rest) .refused
  else (run (entry q target) (child q target args)).bind
    (fun a => respond mode j (AbiCall.finish q target args rest a) a.exit)

/-- The same concrete call site witnesses the DSL request and the
    storage postcondition. The postcondition holds before control leaves. -/
def Published (init j : State) (f : World.Frame) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) (p : Process) :=
  ∃ (req : Request) (mode : Ack) (ret : Nat) (xs : List Nat) (res : Result σ) (bound : req.target < 2^160),
    prog = .call req (Token.resume mode.compat (.done res)) ∧
    Token.valid req = true ∧ Q res (project p.journal f.owner) [] ∧
    p.env.owner = f.owner ∧ p.journal.ledger.state.logs = j.ledger.state.logs ∧
    p.env = {f with gas := p.env.gas} ∧ p.journal.depth = j.depth ∧
    p.journal.ledger = (patch j f.owner (project p.journal f.owner)).ledger ∧
    res.logs = [] ∧ mode.compat = false ∧
    (∃ pc d scratch, Token.Site p req mode pc d ret xs scratch) ∧
    ∀ gas, payment init p gas = interaction init (fund p gas) ⟨req.target,bound⟩
      (calldata req) mode (mode.rest req.target ret xs)

private theorem atCall {mode : Ack} {d : Nat}
    (site : Token.check mode (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (stop : ((j.ledger.code f.codeAt)[ret]?.getD 0).toNat = 0)
    (strict : mode.compat = false)
    (proof : Sequence.Models j f Q (.move mode d ret .done) xs t ws prog)
    (pt : Point j f false pc xs ws t p) : Published init j f Q prog p := by
  cases prog <;> try contradiction
  rename_i req resume
  rw [Sequence.Models,Sequence.Trace.eval] at proof
  obtain ⟨logs,valid,stack,memory,room,reply,ok⟩ := proof
  specialize ok 0 0 t.warm t.refund t.logs
  cases result : resume (.returned [1]) <;> rw [result] at ok <;> try contradiction
  rename_i res
  rw [Sequence.Trace.eval] at ok
  split at ok <;> try contradiction
  let rest := xs.drop mode.consumed
  let scratch := ws.drop (req.args.length+1)
  have msg : Token.Site p req mode pc d ret rest scratch := by
    refine ⟨by rw [pt.code]; exact site,valid,?_,room⟩
    rw [pt.cpu]
    exact (congrArg (fun s => (⟨pc,s,payload ws⟩ : EVM.Frame)) stack).trans (congrArg (fun m => (⟨pc,Token.stack req mode ret rest,payload m⟩ : EVM.Frame)) memory)
  refine ⟨req,mode,ret,rest,res,msg.bound,?_,valid,?_,pt.owner,?_,pt.env,pt.depth,?_,?_,strict,⟨_,_,_,msg⟩,?_⟩
  · rw [result] at reply
    exact congrArg (DSL.Fixed.Flow.call req) reply
  · rw [pt.slots]
    exact ok.2
  · rw [←pt.slots] at logs
    exact logs
  · rw [pt.slots]
    exact pt.ledger
  · have ev := ok.1
    simpa using ev
  intro gas
  have funded : Token.Site (fund p gas) req mode pc d ret rest scratch :=
    ⟨msg.code,msg.typed,msg.cpu,msg.room⟩
  rw [payment,funded.execute]
  unfold interaction
  have haltAt : ((image (fund p gas))[ret]?.getD 0).toNat = 0 := by
    change ((image p)[ret]?.getD 0).toNat = 0
    rw [pt.code]; exact stop
  split <;> try rfl
  split
  · exact settled (q:=declined (fund p gas) _ _) haltAt mode init rest .refused
  generalize childEq : World.Execution.run _ _ = outcome
  cases outcome with
  | none => rfl
  | some a => exact settled (q:=AbiCall.finish (fund p gas) ⟨req.target,msg.bound⟩ (calldata req) (mode.rest req.target ret rest) a) (by rw [image_eq childEq]; exact haltAt) mode init rest a.exit

/-- The empty catalog requires no environment assumption. For a linked
    client the checks are replayed once, including every peer and edge. -/
structure Bound (peers : Peers) (j : State) (f : World.Frame) : Prop where
  closed : World.Execution.Coverage.Direct.closed peers = true
  installed : World.Execution.Coverage.Direct.Installed peers j
  apart : f.owner ∉ peers.map Prod.fst

theorem abiOnly : Bound [] j f := ⟨rfl,by simp [World.Execution.Coverage.Direct.Installed],by simp⟩

mutual
/-- A closed edge before publication. The continuation has to work for
    every actual accepted reply, in its real journal. A future rollback
    always refers to the original invocation, not the current segment. -/
inductive Boundary (peers : Peers) (init : State) (f : World.Frame)
    (Q : Postcondition σ) : State → DSL.Fixed.Flow (Result σ) → Process → Prop where
  | publish {j prog p : _} (last : Published init j f Q prog p) : Boundary peers init f Q j prog p
  | next {j : State} {req : Request} {tail p mode pc d ret xs scratch : _}
      (site : Token.Site p req mode pc d ret xs scratch)
      (strict : mode.compat = false)
      (env : p.env = {f with gas := p.env.gas})
      (depth : p.journal.depth = j.depth)
      (state : p.journal.ledger = (patch j f.owner (project p.journal f.owner)).ledger)
      (noLogs : p.journal.ledger.state.logs = j.ledger.state.logs)
      (target : (⟨req.target,site.bound⟩ : Address) ∈ peers.map Prod.fst)
      (closed : ∀ gas, World.Execution.Coverage.Excludes f.owner
        (entry (fund p gas) ⟨req.target,site.bound⟩)
        (child (fund p gas) ⟨req.target,site.bound⟩ (calldata req)))
      (resume : ∀ gas a,
        let r := fund p gas
        let dst : Address := ⟨req.target,site.bound⟩
        let b := AbiCall.finish r dst (calldata req) (mode.rest req.target ret xs) a
        let next := skip b (mode.price a.exit) ret xs
        run (entry r dst) (child r dst (calldata req)) = some a →
        mode.allowed a.exit = true →
        Continuation peers init f Q p next tail) :
      Boundary peers init f Q j (.call req (Token.resume mode.compat tail)) p

inductive Continuation (peers : Peers) (init : State) (f : World.Frame)
    (Q : Postcondition σ) : Process → Process → DSL.Fixed.Flow (Result σ) → Prop where
  | checked {p next tail : _}
      (frame : Gate.Intact f.owner p.journal.ledger next.journal.ledger)
      (q : Process) (cost need : Nat) (budget : cost ≤ need)
      (observed : q.observations = next.observations)
      (bill : payment init next = debit init next.observations cost need (payment init q))
      (rest : Boundary peers init f Q next.journal tail q) :
      Continuation peers init f Q p next tail
end

/-- The immediate target is checked against the literal tracked by
    quoteLocal. No promise from the emitter about SLOAD or caller input. -/
def member (peers : Peers) (top : Option Nat) :=
  peers.any (fun x => some x.1.val == top)

def terminal : Sequence.Trace → Bool
  | .done => true
  | _ => false

def path (peers : Peers) (c : EVM.Bytes) (labels : List Nat) :
    Sequence.Trace → Nat → Option Nat → Bool
  | .op inst tail, pc, _ => inst.check c labels pc &&
      path peers c labels tail (inst.after pc) (constant inst)
  | .word _ tail, pc, _ => Region.sees c pc [.op 82] && path peers c labels tail (pc+1) none
  | .msize tail, pc, _ => Region.sees c pc [.op 89] && path peers c labels tail (pc+1) none
  | .self tail, pc, _ => Region.sees c pc [.op 48] && path peers c labels tail (pc+1) none
  | .move mode d ret tail, pc, top => Token.check mode c labels pc d ret && !mode.compat &&
      (if terminal tail then decide ((c[ret]?.getD 0).toNat = 0)
       else member peers top && tail.localLimit.isSome && path peers c labels tail ret none)
  | _, _, _ => false

/-- A static invocation faults on the dominating effect, before any call. -/
def forces : Sequence.Trace → Bool
  | .op op tail => op.writes || forces tail
  | _ => false

private theorem denied {top : Option Nat} (ro : f.readOnly = true)
    (ok : path peers (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) tr pc top = true)
    (proof : Sequence.Models j f Q tr xs t ws prog) (write : forces tr = true) :
    Fault j f pc xs t ws := by
  induction tr generalizing pc xs t ws top <;> try contradiction
  case op op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [Sequence.Models,Sequence.Trace.eval] at proof
    apply EmitOp.staticFault ro first proof.2
    intro notYet ys u zs h
    exact ih last h (by simpa [forces,notYet] using write)

private theorem segment {top second : Option Nat} (links : Bound peers j f) (rw : f.readOnly = false)
    (ok : path peers (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) tr pc top = true)
    (proof : Sequence.Models j f Q tr xs t ws prog)
    (bound : tr.quoteLocal top second = some limit) (known : Known top xs)
    (prior : Known second xs.tail) :
    Within j f true init (Boundary peers init f Q j prog) limit pc xs ws t false := by
  unfold Sequence.Models at proof
  induction tr generalizing j prog pc xs t ws top second limit <;> try contradiction
  case op step tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [Sequence.Trace.eval] at proof
    simp only [Sequence.Trace.quoteLocal,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at bound
    obtain ⟨n,hn,m,rest,rfl⟩ := bound
    rw [← localOpLimit_eq hn ws.length]
    refine Within.emitWritable (fun _ => rw) ?_ first (marked known proof.2)
      (fun _ _ _ h _ => ih links last h.2.2 rest h.1 h.2.1)
    cases step <;> trivial
  case move mode d ret tail ih =>
    simp only [Sequence.Trace.quoteLocal,Option.some.injEq] at bound
    subst limit
    simp only [path,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨check,strict⟩,more⟩ := ok
    split at more
    next done =>
      cases tail <;> try contradiction
      exact Within.stop fun _ pt _ => .publish (atCall check (of_decide_eq_true more) strict proof pt)
    next =>
      simp only [Bool.and_eq_true,Option.isSome_iff_exists] at more
      obtain ⟨⟨tag,cap,lim⟩,ok⟩ := more
      cases prog <;> try contradiction
      rename_i req resume
      rw [Sequence.Trace.eval] at proof
      obtain ⟨logs,valid,stack,mem,room,reply,cont⟩ := proof
      let rest := xs.drop mode.consumed
      let scratch := ws.drop (req.args.length+1)
      apply Within.stop
      intro p pt _
      have site : Token.Site p req mode pc d ret rest scratch := by
        refine ⟨by rw [pt.code]; exact check,valid,?_,room⟩
        rw [pt.cpu]
        exact (congrArg (fun s => (⟨pc,s,payload ws⟩ : EVM.Frame)) stack).trans
          (congrArg (fun m => (⟨pc,Token.stack req mode ret rest,payload m⟩ : EVM.Frame)) mem)
      let dst : Address := ⟨req.target,site.bound⟩
      have key : dst ∈ peers.map Prod.fst := by
        obtain ⟨x,h,eq⟩ := List.any_eq_true.mp tag
        have hd := known _ (beq_iff_eq.mp eq).symm
        rw [stack] at hd
        exact List.mem_map.mpr ⟨x,h,Fin.ext (Option.some.inj hd).symm⟩
      have apart : dst ≠ f.owner := fun eq => links.apart (eq ▸ key)
      have installed : ∀ gas, World.Execution.Coverage.Direct.Installed peers (entry (fund p gas) dst) := by
        intro gas x h
        change p.journal.ledger.code x.1 = _
        rw [pt.ledger]
        exact links.installed _ h
      refine (congrArg (fun m => Boundary peers init f Q j (.call req m) p) reply).mpr ?_
      refine .next site strict pt.env pt.depth (by rw [pt.slots]; exact pt.ledger)
        (by rw [←pt.slots] at logs; exact logs) key ?_ ?_
      · intro gas
        exact World.Execution.Coverage.Direct.excludes links.closed (installed gas) links.apart key apart
      intro gas a r addr b next ran yes
      have intact : Gate.Intact f.owner p.journal.ledger next.journal.ledger := by
        have good := (Bool.and_eq_true_iff.mp yes).1
        have keep := World.Execution.Coverage.Direct.intact links.closed links.apart (installed gas)
          (f:=child r dst (calldata req)) apart key ran
        change Gate.Intact f.owner p.journal.ledger (a.finish _).ledger
        rw [Attempt.finish,ite_eq_left good]
        exact keep
      have restored : next.journal.ledger.code = j.ledger.code := by
        change b.journal.ledger.code = _
        rw [show b.journal.ledger.code = r.journal.ledger.code from keepsCode ran _]
        change p.journal.ledger.code = _
        rw [pt.ledger]; rfl
      have nextLinks : Bound peers next.journal f := ⟨links.closed,by
        intro x h; rw [restored]; exact links.installed _ h,links.apart⟩
      let u := project next.journal f.owner
      have eq : {t with warm:=u.warm,refund:=u.refund,logs:=u.logs} = u := by
        have cur : u.current = t.current := by
          change next.journal.ledger.state.current f.owner = _
          rw [intact.persistent,←pt.slots]; rfl
        exact congrArg (fun current => {u with current}) cur.symm
      have point : Point next.journal f false ret rest (Token.afterWords req scratch a.exit) u next := by
        refine ⟨?_,rfl,(congrArg (·.ledger) (patch_project next.journal f.owner)).symm,rfl,?_⟩
        · change {p.env with gas := next.env.gas} = _
          rw [pt.env]
        · change (⟨ret,rest,memory p a.exit⟩ : EVM.Frame) = _
          rw [Token.afterMemory (req:=req) (scratch:=scratch) (p:=p) (by rw [site.cpu]) yes]
      have again : Sequence.Models next.journal f Q tail rest u
          (Token.afterWords req scratch a.exit) (resume (.returned [1])) := by
        have ctx : context next.journal f = context j f := by
          rw [context,intact.original,pt.ledger]; rfl
        rw [Sequence.Models,ctx]
        unfold Token.afterWords
        specialize cont next.journal.ledger.state.timestamp.val
          (if (Calls.data a.exit).length = 0 then methodID req.method.canonical else 1) u.warm u.refund u.logs
        rw [eq] at cont
        exact cont
      rw [←restored] at ok
      obtain ⟨q,⟨cost,need,le,_,_,seen,bill⟩,cut⟩ :=
        ih nextLinks ok again lim unknown unknown next point (fun h => by contradiction)
      exact ⟨intact,q,cost,need,le,seen,bill,cut⟩
  case self tail ih =>
    simp only [Sequence.Trace.quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [path,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Sequence.Trace.eval] at proof
    split at proof <;> try contradiction
    refine (ih links ok.2 proof rest unknown unknown).envOp (g:=2) ?_ (by decide) (by assumption)
    intro r pt
    have h := step_address (p:=r) (by rw [opcode,pt.code,pt.cpu]; exact ok.1)
    rw [pt.cpu,pt.owner] at h
    exact h
  case word k tail ih =>
    simp only [Sequence.Trace.quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [path,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Sequence.Trace.eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      refine ((ih links ok.2 proof rest unknown unknown).pureOp
        (g:=3 + EVM.expand (payload ws) (32*k) 32) ?_ (by omega) room).weaken ?_
      · simp only [EVM.step,ok.1,Sparse.put_payload]
      · have := expand_le (payload ws) (32*k); omega
  case msize tail ih =>
    simp only [Sequence.Trace.quoteLocal,Option.map_eq_some_iff] at bound
    obtain ⟨n,rest,rfl⟩ := bound
    simp only [path,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [Sequence.Trace.eval] at proof
    split at proof <;> try contradiction
    refine (ih links ok.2 proof rest unknown unknown).pureOp (g:=2) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1,payload_size,show EVM.words (32*ws.length) = ws.length by
      unfold EVM.words; omega]

/-- Universal over gas. Only closed subtrees may run before publication. There is no successful local path skipping the CALL. -/
def Receipt (peers : Peers) (j : State) (f : World.Frame) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) :=
  if f.readOnly then ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
  else ∃ p cost need, cost ≤ need ∧ p.observations = [] ∧ Boundary peers j f Q j prog p ∧
    (fun gas => run j {f with gas}) = debit j [] cost need (payment j p)

private theorem paid {router : Bucket.Plan} {h : Header}
    (links : Bound peers j f)
    (route : Prefix router h pc j f 0 false)
    (native : Calls.precompile f.codeAt = false)
    (ok : path peers (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) tr pc none = true)
    (model : Sequence.Models j f Q tr [] (project j f.owner) [] prog)
    (write : forces tr = true) (bound : tr.localLimit = some limit) :
    Receipt peers j f Q prog := by
  let price := FixedEntry.fee router f h false + 0
  let startAt := proc f ⟨pc,[],[]⟩ j 0
  have bill : (fun gas => run j {f with gas}) = debit j [] price price (payment j startAt) := by
    funext gas
    simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
    unfold debit
    split
    · exact (route gas).low (by assumption) j
    · exact (route gas).paid (Nat.le_of_not_lt (by assumption)) j
  unfold Receipt
  split
  next ro =>
    have fault := denied ro ok model write
    unfold Fault at fault
    rw [patch_project] at fault
    intro gas
    rw [congrFun bill gas,debit]
    split
    · rfl
    · exact fault _
  next rw =>
    have point : Point j f false pc [] [] (project j f.owner) startAt :=
      ⟨rfl,rfl,(congrArg (·.ledger) (patch_project j f.owner)).symm,rfl,rfl⟩
    obtain ⟨q,⟨cost,need,le,_,_,seen,localBill⟩,atCut⟩ :=
      segment (init:=j) links (by simpa using rw) ok model bound unknown unknown startAt point (fun bad => by contradiction)
    refine ⟨q,price+cost,max price (price+need),by omega,seen,atCut,?_⟩
    rw [bill,localBill]
    exact debit.join (Nat.le_refl _)

def check (peers : Peers) (c : EVM.Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat)
    (tr : Sequence.Trace) :=
  tr.localLimit.isSome && forces tr && p.methods.any fun m =>
    decide (m.tag = tag) && FixedEntry.gate false c p m size &&
      path peers c labels tr (Bucket.body m.pc size) none

def Linked (peers : Peers) (c : EVM.Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) :=
  d.header.view = false ∧ ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c → Bound peers j f →
    Calls.precompile f.codeAt = false → j.ledger.state.transient f.owner 0 = 0 →
    Region.sig (Pure.input f) = FixedEntry.tag d.header → pre a (project j f.owner) →
    if Region.allowed d.header.size (Pure.input f) then
      Receipt peers j f (Sequence.Agrees encode d.header (project j f.owner)) (program d a j f)
    else run j f = if f.gas < FixedEntry.fee p f d.header false + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header false + 5),[]⟩

theorem certify {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ts : List Sequence.Trace} {ds : List (Endpoint σ)}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows false)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyWith (check peers) c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Sequence.Semantics pre encode) (pick ds indices) ts) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Linked peers c p pre encode d := by
  apply certifyHeaders (bySize (check peers)) ok scan wire count bytes proofs
  intro d tag t checked mem jump id valid imp
  simp only [bySize,check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at valid
  obtain ⟨⟨⟨limit,bound⟩,write⟩,m,member,⟨eq,gate⟩,pathOK⟩ := valid
  refine ⟨imp.1,?_⟩
  intro j f a img links native free hit rep
  split
  next allow =>
    have route := dispatch checked img free member gate (hit.trans (id.trans eq.symm)) allow
    exact paid links route native (by rw [img,jump]; exact pathOK) (imp.2 j f a _ rfl rep) write bound
  next bad => exact checked.malformed img native free mem hit bad

/-- A single DSL state accounts for the entire local storage vector, not
    one existential per getter. No successful child or parent is required. -/
theorem snapshot {d : Endpoint σ} {a : σ} {P : σ → Prop} {encode : σ → List Nat}
    (cut : Published init j f (Sequence.Agrees encode d.header (project j f.owner)) (program d a j f) p)
    (preserve : Maintains P d) (safe : P a) :
    ∃ b, P b ∧ (project p.journal f.owner).current =
      overlay (encode b) (project j f.owner).current := by
  obtain ⟨req,mode,_,_,res,_,eq,_,post,_⟩ := cut
  have all : DSL.Fixed.Flow.All (fun r => P r.state) (program d a j f) :=
    preserve _ _ _ safe (Coverage.canonical j f)
  rw [eq] at all
  exact ⟨res.state,all (.returned [1]),post.2.2.2⟩

private theorem allBoth {α : Type} {flow : DSL.Fixed.Flow α} {P Q : α → Prop}
    (left : flow.All P) (right : flow.All Q) : flow.All (fun a => P a ∧ Q a) := by
  induction flow with
  | done => exact ⟨left,right⟩
  | call _ _ ih => exact fun r => ih r (left r) (right r)
  | _ => trivial

/-- The same witness determines every visible getter, and is ready for
    another invocation. No assumption about what the child returns. -/
theorem commonView {d : Endpoint σ} {a : σ} {P : σ → Prop} {encode : σ → List Nat}
    {fields : List (Surface.FieldRead σ)}
    (cut : Published init j f (Sequence.Agrees encode d.header (project j f.owner)) (program d a j f) p)
    (layout : Surface.Projection fields encode)
    (inv : Maintains (fun s => Surface.Narrow fields s ∧ P s) d)
    (bounded : Maintains (Words encode) d)
    (start : Surface.Narrow fields a ∧ P a) (words : Words encode a) :
    ∃ b, P b ∧ Words encode b ∧ Fits encode b (project p.journal f.owner) ∧
      Surface.Represents fields b (project p.journal f.owner) := by
  obtain ⟨b,⟨⟨limits,safe⟩,size⟩,eq⟩ :=
    snapshot (P:=fun s => (Surface.Narrow fields s ∧ P s) ∧ Words encode s)
      cut (by
        intro s ctx args pre valid
        exact allBoth (inv s ctx args pre.1 valid) (bounded s ctx args pre.2 valid)) ⟨start,words⟩
  have fits : Fits encode b (project p.journal f.owner) := by
    unfold Fits
    rw [eq]
    funext k
    simp only [overlay]
    cases (encode b)[k]? <;> rfl
  exact ⟨b,safe,size,fits,layout.represents fits ((layout.representable_iff size).mpr limits)⟩

end FormalEVM.IR.Auto.FrameProof.Remote.Publication

namespace FormalEVM.IR.Auto.FrameProof.Remote.Publication
open World World.Execution DSL.Fixed

/-- If the peer is arbitrary there is exactly one cut. No earlier call
    may have observed a partial state. All local views share a witness. -/
def Coherent {σ : Type} (fields : List (Surface.FieldRead σ)) (encode : σ → List Nat)
    (P : σ → Prop) (d : Endpoint σ) : Prop :=
  ∀ (j : State) (f : World.Frame) a p, Surface.Narrow fields a ∧ P a → Words encode a →
    Boundary [] j f (Sequence.Agrees encode d.header (project j f.owner)) j (program d a j f) p →
    ∃ b, P b ∧ Words encode b ∧ Fits encode b (project p.journal f.owner) ∧
      Surface.Represents fields b (project p.journal f.owner)

theorem Boundary.unpinned {σ : Type} {j : State} {f : World.Frame} {Q : Postcondition σ}
    {prog : DSL.Fixed.Flow (Result σ)} {p : Process}
    (cut : Boundary [] j f Q j prog p) : Published j j f Q prog p := by
  cases cut with
  | publish last => exact last
  | next => simp_all

theorem coherent {σ : Type} {fields : List (Surface.FieldRead σ)} {encode : σ → List Nat}
    {P : σ → Prop} {d : Endpoint σ} (layout : Surface.Projection fields encode)
    (inv : Maintains (fun s => Surface.Narrow fields s ∧ P s) d)
    (bounded : Maintains (Words encode) d) : Coherent fields encode P d := by
  intro j f a p start words boundary
  exact commonView boundary.unpinned layout inv bounded start words

end FormalEVM.IR.Auto.FrameProof.Remote.Publication

namespace FormalEVM.IR.Auto.Surface
open World World.Execution

/-- Stability of the selected projections from entry, even if control is
    inside a foreign frame and the whole attempt will eventually revert. -/
def StableReads {σ : Type} (code : Bytes) (rs : List (FieldRead σ)) : Prop :=
  ∀ {j : State} {pool : Address} {f : World.Frame} {k : State} {g : World.Frame}
    {p : Process} {a : σ}, j.ledger.code pool = code →
    (f.owner = pool → f.codeAt = pool) → Coverage.Descendant j f k g →
    Coverage.Reached (start k g) p → Represents rs a (project j pool) →
    Represents rs a (project p.journal pool)

def separateReads {σ : Type} (rs : List (FieldRead σ)) (slots : List Nat) : Bool :=
  rs.all fun r => slots.all fun i => decide (i < r.slot ∨ r.slot + r.count.getD 1 ≤ i)

theorem stableReads {σ : Type} {code : Bytes} {slots : List Nat} {rs : List (FieldRead σ)}
    (frame : WriteSet.PrefixConfined code slots) (ok : separateReads rs slots = true) :
    StableReads code rs := by
  intro j pool f k g p a installed entry node path initial r mem i lt
  have outside : r.slot + i ∉ slots := by
    intro inside
    have disjoint := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok r mem) _ inside)
    omega
  exact ⟨(frame installed entry node path _ outside).trans (initial r mem i lt).1,
    (initial r mem i lt).2⟩

end FormalEVM.IR.Auto.Surface
