import FormalEVM.IR.Auto.Remote.Sequence.Log
import FormalEVM.IR.Auto.Remote.Sequence.Meter
import FormalEVM.IR.Auto.Remote.Trace

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed WP
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

/-- A proof hint, decoded from final linked bytes. An invoke instruction
    checks a whole strict-call helper but never trusts an external selector,
    return value, access list or jump target supplied by the hint. -/
inductive Trace where
  | log (count : Nat) (tail : Trace)
  | op (step : EmitOp) (tail : Trace)
  | branch (d : Nat) (no yes : Trace)
  | self (tail : Trace)
  | msize (tail : Trace)
  | word (k : Nat) (tail : Trace)
  | mstore (tail : Trace)
  | mload (tail : Trace)
  | boundedLoad (lastWord : Nat) (tail : Trace)
  | invoke (d ret : Nat) (tail : Trace)
  | direct (d : Nat) (tail : Trace)
  | kernel (k : Kernel) (ret : Nat) (tail : Trace)
  | calc (op : Checked.Bin) (reject : Nat) (tail : Trace)
  -- Raw EVM arithmetic for offsets. Unlike .calc, neither operation can branch.
  | mul (tail : Trace)
  | shl (tail : Trace)
  | shr (tail : Trace)
  | move (mode : AbiCall.Ack) (d ret : Nat) (tail : Trace)
  | done | reply | revert | reason
  deriving Repr

def Trace.check (c : EVM.Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .log k tail, pc => decide (k ≤ 4) && Region.sees c pc [.op (160+k)] &&
      tail.check c labels (pc+1)
  | .op inst tail, pc => inst.check c labels pc && tail.check c labels (inst.after pc)
  | .branch d no yes, pc => Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      no.check c labels (pc+1) && yes.check c labels d
  | .self tail, pc => Region.sees c pc [.op 48] && tail.check c labels (pc+1)
  | .msize tail, pc => Region.sees c pc [.op 89] && tail.check c labels (pc+1)
  | .word _ tail, pc => Region.sees c pc [.op 82] && tail.check c labels (pc+1)
  | .mstore tail, pc => Region.sees c pc [.op 82] && tail.check c labels (pc+1)
  | .mload tail, pc | .boundedLoad _ tail, pc => Region.sees c pc [.op 81] && tail.check c labels (pc+1)
  | .direct d tail, pc =>
      let ret := World.Execution.StaticRead.Resume.after pc false
      checkedRead c labels pc d (.direct ret false) && tail.check c labels ret
  | .invoke d ret tail, pc => readCheck c labels pc d ret && tail.check c labels ret
  | .kernel k ret tail, pc => k.check c labels pc ret && tail.check c labels ret
  | .calc binOp reject tail, pc => Arithmetic.check c labels pc reject binOp &&
      tail.check c labels (Arithmetic.nextPC pc reject binOp)
  | .mul tail, pc => Region.sees c pc [.op 2] && tail.check c labels (pc+1)
  | .shl tail, pc => Region.sees c pc [.op 27] && tail.check c labels (pc+1)
  | .shr tail, pc => Region.sees c pc [.op 28] && tail.check c labels (pc+1)
  | .move mode d ret tail, pc => Token.check mode c labels pc d ret && tail.check c labels ret
  | .done, pc => Region.sees c pc [.op 95,.op 95,.op 93,.op 0]
  | .reply, pc => Region.sees c pc [.op 95,.op 95,.op 93,.op 243]
  | .reason, pc => Region.sees c pc [.op 253]
  | .revert, pc => Region.sees c pc [.op 91,.op 95,.op 95,.op 253]

variable {σ : Type}

local instance (ws : List Nat) (off n : Nat) : Decidable (Journal.fits ws off n) := by
  unfold Journal.fits
  infer_instance

def Trace.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (logs : List Storage.Log) (Q : Postcondition σ) :
    Trace → List Nat → Storage.State → List Nat → DSL.Fixed.Flow (Result σ) → Prop
  | .mul tail, x::y::xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time logs Q ((x*y)%modulus::xs) t ws prog
    else False
  | .shl tail, x::y::xs, t, ws, prog =>
    if xs.length < 1024 then
      tail.eval data i e time logs Q ((if x < 256 then (y <<< x)%modulus else 0)::xs) t ws prog
    else False
  | .shr tail, x::y::xs, t, ws, prog =>
    if xs.length < 1024 then
      tail.eval data i e time logs Q ((y >>> x)::xs) t ws prog
    else False
  | .log k tail, off::n::xs, t, ws, prog =>
    if k ≤ xs.length ∧ (xs.drop k).length ≤ 1024 ∧ Journal.fits ws off n then
      tail.eval data i e time logs Q (xs.drop k)
        (Journal.record e.self k xs (payload ws) off n t) (Journal.grow ws off n) prog
    else False
  | .op inst tail, xs, t, ws, prog =>
    safeOp true inst ∧ inst.eval data i e time
      (fun ys u zs => tail.eval data i e time logs Q ys u zs prog) xs t ws
  | .branch d no yes, k::x::xs, t, ws, prog =>
    if k = d ∧ xs.length ≤ 1024 then
      (x = 0 → no.eval data i e time logs Q xs t ws prog) ∧
      (x ≠ 0 → yes.eval data i e time logs Q xs t ws prog)
    else False
  | .self tail, xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time logs Q (e.self::xs) t ws prog else False
  | .msize tail, xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time logs Q (32*ws.length::xs) t ws prog else False
  | .word k tail, off::v::xs, t, ws, prog =>
    if off = 32*k ∧ xs.length ≤ 1024 then
      tail.eval data i e time logs Q xs t (Sparse.put ws k v) prog
    else False
  | .mstore tail, off::v::xs, t, ws, prog =>
    if off % 32 = 0 ∧ xs.length ≤ 1024 then
      tail.eval data i e time logs Q xs t (Sparse.put ws (off/32) v) prog
    else False
  | .mload tail, off::xs, t, ws, prog =>
    if off % 32 = 0 ∧ xs.length < 1024 then
      tail.eval data i e time logs Q (Sparse.get ws (off/32) % modulus :: xs)
        t (Sparse.extend ws (off/32)) prog
    else False
  | .boundedLoad lastWord tail, off::xs, t, ws, prog =>
    if off % 32 = 0 ∧ xs.length < 1024 ∧ off / 32 ≤ lastWord then
      tail.eval data i e time logs Q (Sparse.get ws (off/32) % modulus :: xs)
        t (Sparse.extend ws (off/32)) prog
    else False
  | .invoke _ ret tail, xs, t, ws, .call req resume =>
    let rest := xs.drop 6
    let scratch := ws.drop (req.args.length+1)
    t.logs = logs ∧ readOK req ∧ xs = operands req ret rest ∧ ws = Token.words req scratch ∧ rest.length ≤ 1017 ∧
    resume .reverted = .fail ∧ resume .malformed = .fail ∧
    ∀ n, n < 2^256 → ∀ warm,
      tail.eval data i e time logs Q (n::rest) {t with warm} (n::(req.args++scratch)) (resume (.returned [n]))
  | .direct _ tail, xs, t, ws, .call req resume =>
    let rest := xs.drop 5
    let scratch := ws.drop (req.args.length+1)
    t.logs = logs ∧ readOK req ∧ xs = argsFor req (.direct 0 false) rest ∧ ws = Token.words req scratch ∧ rest.length ≤ 1017 ∧
    resume .reverted = .fail ∧ resume .malformed = .fail ∧
    ∀ n, n < 2^256 → ∀ warm,
      tail.eval data i e time logs Q rest {t with warm} (n::(req.args++scratch)) (resume (.returned [n]))
  | .move mode _ ret tail, xs, t, ws, .call req resume =>
    let rest := xs.drop mode.consumed
    let scratch := ws.drop (req.args.length+1)
    t.logs = logs ∧ Token.valid req = true ∧ xs = Token.stack req mode ret rest ∧ ws = Token.words req scratch ∧
      (mode.rest req.target ret rest).length ≤ 1017 ∧
      resume = Token.resume mode.compat (resume (.returned [1])) ∧
      ∀ clk first warm refund events,
        tail.eval data i e clk events Q rest {t with warm,refund,logs:=events}
          (first::(req.args++scratch)) (resume (.returned [1]))
  | .kernel k ret tail, xs, t, ws, prog =>
    k.eval ret xs (prog = .fail) (fun ys => tail.eval data i e time logs Q ys t ws prog)
  | .calc binOp _ tail, x::y::xs, t, ws, prog =>
    Arithmetic.eval binOp x y xs (prog = .fail) (fun ys => tail.eval data i e time logs Q ys t ws prog)
  | .reply, off::len::xs, t, v::_, .done res =>
    if off = 0 ∧ len = 32 ∧ xs.length ≤ 1020 then
      t.logs = logs ++ res.logs.map (Eventful.encodeLog e.self) ∧ Q res t (EVM.write 32 v) else False
  | .done, xs, t, _, .done res =>
    if xs.length ≤ 1022 then
      t.logs = logs ++ res.logs.map (Eventful.encodeLog e.self) ∧ Q res t [] else False
  | .reason, off::len::_, _, ws, .reason msg =>
    off + len ≤ 32*ws.length ∧ EVM.slice (payload ws) off len = reasonData msg
  | .revert, xs, _, _, prog => xs.length ≤ 1022 ∧ prog = .fail
  | _, _, _, _, _ => False

variable {init j : State} {f : World.Frame} {Q : Postcondition σ}
  {pc : Nat} {xs ws labels : List Nat} {c : EVM.Bytes} {tr : Trace}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

def Models (j : State) (f : World.Frame) (Q : Postcondition σ)
    (tr : Trace) (xs : List Nat) (t : Storage.State) (ws : List Nat)
    (prog : DSL.Fixed.Flow (Result σ)) :=
  tr.eval (words (Pure.input f)) (Pure.input f) (context j f)
    j.ledger.state.timestamp.val j.ledger.state.logs Q xs t ws prog

theorem revert (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (lim : xs.length ≤ 1022) (denied : prog = .fail) : At init j f Q pc xs ws t prog := by
  intro p pt _
  rw [←pt.code] at h
  have path : EVM.Path (image p) (Pure.input p.env) p.cpu 0 ⟨pc,xs,payload ws⟩ := by
    rw [pt.cpu];exact .refl _
  change Handles init f Q j p.observations prog (eval init p)
  rw [h.eval path lim]
  exact Handles.rejected denied _

theorem pricedRevert (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (lim : xs.length ≤ 1022) (denied : prog = .fail) : Priced init j f Q pc xs ws t prog := by
  subst prog
  intro p pt stage
  refine ⟨Sequence.revert h lim rfl p pt stage,?_⟩
  rw [pt.billRevert init h lim]
  exact .denied (Nat.le_refl _)

theorem Trace.pricedSound (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels)
    (ready : Ready j f true) (ok : tr.check c labels pc = true)
    (proof : Models j f Q tr xs t ws prog) : Priced init j f Q pc xs ws t prog := by
  subst labels
  unfold Models at proof
  induction tr generalizing pc xs t ws prog j with
  | mul tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine Through.pureOp (ih img ready proof ok.2) (g:=5) ?_ (by decide) (by simp; omega)
    simp only [img,EVM.step,ok.1]
  | shl tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine Through.pureOp (ih img ready proof ok.2) (g:=3) ?_ (by decide) (by simp; omega)
    simp only [img,EVM.step,ok.1]
  | shr tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine Through.pureOp (ih img ready proof ok.2) (g:=3) ?_ (by decide) (by simp; omega)
    simp only [img,EVM.step,ok.1]
  | log k tail ih =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.log (ih img ready proof ok.2) ready (by rw [img]; exact ok.1.2)
        ok.1.1 h.1 h.2.1 h.2.2
  | op step tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    exact Through.emitOp ready proof.1 (by rw [img];exact first) proof.2 (fun _ _ _ h => ih img ready h last)
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := x) (mem := payload ws) ok.1.1.1 ok.1.1.2
      by_cases eq : x = 0
      · rw [ite_eq_left eq] at path
        exact Through.pureOp (ih img ready (proof.1 eq) ok.1.2) (by rw [img];exact path) (by decide) room
      rw [ite_eq_right eq] at path
      exact Through.pureOp (jh img ready (proof.2 eq) ok.2) (by rw [img];exact path) (by decide) room
  | kernel k ret tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    rw [←img] at first
    apply Kernel.resume (World.Pure.input f) (payload ws) first proof
    · intro paid ys path deny lim bad
      exact Through.path (Sequence.pricedRevert deny lim bad) path
    · intro paid ys path model
      exact Through.path (ih img ready model last) path
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    rw [←img] at first
    apply Arithmetic.paths (World.Pure.input f) (payload ws) first proof
    · intro paid ys path deny lim bad
      exact Through.path (Sequence.pricedRevert deny lim bad) path
    · intro paid ys path model
      exact Through.path (ih img ready model last) path
  | msize tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine Through.pureOp (ih img ready proof ok.2) (g:=2) ?_ (by decide) (by simp; omega)
    simp only [img,EVM.step,ok.1,payload_size,show EVM.words (32*ws.length) = ws.length by
      unfold EVM.words; omega]
  | self tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact Through.self (ih img ready proof ok.2) (by rw [img];exact ok.1) (by assumption)
  | word k tail ih =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      exact Through.storeWord (ih img ready proof ok.2) (by rw [img];exact ok.1) room
  | mstore tail ih =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.storeAligned (ih img ready proof ok.2) (by rw [img];exact ok.1) h.1 h.2
  | mload tail ih =>
    rcases xs with _|⟨off,xs⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.loadAligned (ih img ready proof ok.2) (by rw [img];exact ok.1) h.1 h.2
  | boundedLoad lastWord tail ih =>
    rcases xs with _|⟨off,xs⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.loadAligned (ih img ready proof ok.2) (by rw [img];exact ok.1) h.1 h.2.1
  | invoke d ret tail ih =>
    cases prog <;> try contradiction
    obtain ⟨call,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    obtain ⟨journal,abi,stk,mem,room,denied,bad,cont⟩ := proof
    rw [stk,mem]
    exact Sequence.pricedInvoke (ret:=.jump ret) (d:=d) ready journal abi (by rw [img]; exact call) True.intro room denied bad
      (fun n hn w => ih img ready (cont n hn w) last)
  | direct d tail ih =>
    cases prog <;> try contradiction
    obtain ⟨call,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    obtain ⟨journal,abi,stk,mem,room,denied,bad,cont⟩ := proof
    rw [stk,mem]
    exact Sequence.pricedInvoke (ret:=.direct (StaticRead.Resume.after pc false) false) (d:=d) ready journal abi (by rw [img]; exact call) (by simp [StaticRead.Resume.fits]) room denied bad
      (fun n hn w => ih img ready (cont n hn w) last)
  | move mode d ret tail ih =>
    cases prog <;> try contradiction
    obtain ⟨call,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    obtain ⟨journal,abi,stk,mem,room,policy,cont⟩ := proof
    rw [stk,mem]
    refine Sequence.pricedMove (d:=d) ready journal abi (by rw [img];exact call) room policy ?_
    intro k ready' code same v u cur logs
    refine ih (code.trans img) ready' ?_ last
    rw [same,←logs]
    have eq : {t with warm:=u.warm,refund:=u.refund,logs:=u.logs} = u := by
      cases u;cases t;simp only [Storage.State.mk.injEq,and_true];exact cur.symm
    simpa only [eq] using cont k.ledger.state.timestamp.val v u.warm u.refund u.logs
  | done =>
    cases prog <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next room =>
      rw [←img] at ok
      exact Sequence.pricedDone ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.stop ok.2.2.2) room proof.1 proof.2
  | reply =>
    rcases xs with _|⟨off,_|⟨len,xs⟩⟩ <;> try contradiction
    rcases ws with _|⟨v,ws⟩ <;> try contradiction
    cases prog <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,room⟩ := h
      rw [←img] at ok
      exact Sequence.pricedDone ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ (.word ok.2.2.2)
        (by simp; omega) proof.1 proof.2
  | reason =>
    rcases xs with _|⟨off,_|⟨len,xs⟩⟩ <;> try contradiction
    cases prog <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    exact pricedExplain (by rw [img];exact ok) proof.1 proof.2
  | revert =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    rw [←img] at ok
    exact Sequence.pricedRevert ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ proof.1 proof.2

theorem Trace.sound (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels)
    (ready : Ready j f true) (ok : tr.check c labels pc = true)
    (proof : Models j f Q tr xs t ws prog) : At init j f Q pc xs ws t prog :=
  forgetPrice (Trace.pricedSound img scan ready ok proof)

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
