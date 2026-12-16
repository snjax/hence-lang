import FormalEVM.IR.Auto.Remote.Meter
import FormalEVM.IR.Auto.Remote.Sparse
import FormalEVM.IR.Auto.Remote.Call
import FormalEVM.IR.Auto.Remote.Local
import FormalEVM.IR.Auto.Remote.Terminal

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed WP
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

/-- A proof hint, decoded from final linked bytes. An invoke instruction
    checks a whole strict-call helper but never trusts an external selector,
    return value, access list or jump target supplied by the hint. -/
inductive Trace where
  | op (step : EmitOp) (tail : Trace)
  | branch (d : Nat) (no yes : Trace)
  | self (tail : Trace)
  | word (k : Nat) (tail : Trace)
  | mstore (tail : Trace)
  | mload (tail : Trace)
  /-- Untrusted upper bound in words. The DSL replay must prove it for
      each reached load, including those after an external return. -/
  | boundedLoad (lastWord : Nat) (tail : Trace)
  | invoke (d ret : Nat) (tail : Trace)
  | direct (d : Nat) (short : Bool) (tail : Trace)
  | msize (tail : Trace)
  | kernel (k : Kernel) (ret : Nat) (tail : Trace)
  | calc (op : Checked.Bin) (reject : Nat) (tail : Trace)
  -- Raw EVM arithmetic for offsets. Unlike .calc, none of these operations can branch.
  | mul (tail : Trace)
  | shl (tail : Trace)
  | shr (tail : Trace)
  | reply | done | revert
  deriving Repr

def Trace.check (c : EVM.Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .op inst tail, pc => inst.check c labels pc && tail.check c labels (inst.after pc)
  | .branch d no yes, pc => Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      no.check c labels (pc+1) && yes.check c labels d
  | .self tail, pc => Region.sees c pc [.op 48] && tail.check c labels (pc+1)
  | .word _ tail, pc => Region.sees c pc [.op 82] && tail.check c labels (pc+1)
  | .mstore tail, pc => Region.sees c pc [.op 82] && tail.check c labels (pc+1)
  | .mload tail, pc | .boundedLoad _ tail, pc => Region.sees c pc [.op 81] && tail.check c labels (pc+1)
  | .invoke d ret tail, pc => readCheck c labels pc d ret && tail.check c labels ret
  | .msize tail, pc => Region.sees c pc [.op 89] && tail.check c labels (pc+1)
  | .direct d short tail, pc =>
      let ret := World.Execution.StaticRead.Resume.after pc short
      checkedRead c labels pc d (.direct ret short) && tail.check c labels ret
  | .kernel k ret tail, pc => k.check c labels pc ret && tail.check c labels ret
  | .calc binOp reject tail, pc => Arithmetic.check c labels pc reject binOp &&
      tail.check c labels (Arithmetic.nextPC pc reject binOp)
  | .mul tail, pc => Region.sees c pc [.op 2] && tail.check c labels (pc+1)
  | .shl tail, pc => Region.sees c pc [.op 27] && tail.check c labels (pc+1)
  | .shr tail, pc => Region.sees c pc [.op 28] && tail.check c labels (pc+1)
  | .reply, pc => Region.sees c pc [.op 243]
  | .done, pc => Region.sees c pc [.op 95,.op 95,.op 93,.op 0]
  | .revert, pc => Region.sees c pc [.op 91,.op 95,.op 95,.op 253]

def safeOp (held : Bool) : EmitOp → Prop
  | .store => held = true
  | .log _ | .logFrom .. | .hashPair => False
  | _ => True

variable {σ : Type}

def Trace.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (held : Bool) (Q : Postcondition σ) :
    Trace → List Nat → Storage.State → List Nat → DSL.Fixed.Flow (Result σ) → Prop
  | .mul tail, x::y::xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time held Q ((x*y)%modulus::xs) t ws prog
    else False
  | .shl tail, x::y::xs, t, ws, prog =>
    if xs.length < 1024 then
      tail.eval data i e time held Q ((if x < 256 then (y <<< x)%modulus else 0)::xs) t ws prog
    else False
  | .shr tail, x::y::xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time held Q ((y >>> x)::xs) t ws prog
    else False
  | .op inst tail, xs, t, ws, prog =>
    safeOp held inst ∧ inst.eval data i e time
      (fun ys u zs => tail.eval data i e time held Q ys u zs prog) xs t ws
  | .branch d no yes, k::x::xs, t, ws, prog =>
    if k = d ∧ xs.length ≤ 1024 then
      (x = 0 → no.eval data i e time held Q xs t ws prog) ∧
      (x ≠ 0 → yes.eval data i e time held Q xs t ws prog)
    else False
  | .self tail, xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time held Q (e.self::xs) t ws prog else False
  | .word k tail, off::v::xs, t, ws, prog =>
    if off = 32*k ∧ xs.length ≤ 1024 then
      tail.eval data i e time held Q xs t (Sparse.put ws k v) prog
    else False
  | .mstore tail, off::v::xs, t, ws, prog =>
    if off % 32 = 0 ∧ xs.length ≤ 1024 then
      tail.eval data i e time held Q xs t (Sparse.put ws (off/32) v) prog
    else False
  | .mload tail, off::xs, t, ws, prog =>
    if off % 32 = 0 ∧ xs.length < 1024 then
      tail.eval data i e time held Q (Sparse.get ws (off/32) % modulus :: xs)
        t (Sparse.extend ws (off/32)) prog
    else False
  | .boundedLoad lastWord tail, off::xs, t, ws, prog =>
    if off % 32 = 0 ∧ xs.length < 1024 ∧ off / 32 ≤ lastWord then
      tail.eval data i e time held Q (Sparse.get ws (off/32) % modulus :: xs)
        t (Sparse.extend ws (off/32)) prog
    else False
  | .invoke _ ret tail, xs, t, ws, .call req resume =>
    let rest := xs.drop 6
    let scratch := ws.drop (req.args.length+1)
    readOK req ∧ xs = operands req ret rest ∧ ws = encoded req ++ scratch ∧ rest.length ≤ 1017 ∧
    resume .reverted = .fail ∧ resume .malformed = .fail ∧
    ∀ n, n < 2^256 → ∀ warm,
      tail.eval data i e time held Q (n::rest) {t with warm} (n::(req.args++scratch)) (resume (.returned [n]))
  | .msize tail, xs, t, ws, prog =>
    if xs.length < 1024 then tail.eval data i e time held Q (32*ws.length::xs) t ws prog else False
  | .direct _ short tail, xs, t, ws, .call req resume =>
    let rest := xs.drop 5
    let scratch := ws.drop (req.args.length+1)
    readOK req ∧ xs = argsFor req (.direct 0 short) rest ∧ ws = encoded req ++ scratch ∧
    (short = true → 32*ws.length = 32) ∧ rest.length ≤ 1017 ∧
    resume .reverted = .fail ∧ resume .malformed = .fail ∧
    ∀ n, n < 2^256 → ∀ warm,
      tail.eval data i e time held Q rest {t with warm} (n::(req.args++scratch)) (resume (.returned [n]))
  | .kernel k ret tail, xs, t, ws, prog =>
    k.eval ret xs (prog = .fail) (fun ys => tail.eval data i e time held Q ys t ws prog)
  | .calc binOp _ tail, x::y::xs, t, ws, prog =>
    Arithmetic.eval binOp x y xs (prog = .fail) (fun ys => tail.eval data i e time held Q ys t ws prog)
  | .reply, a::b::_, t, v::_, .done res =>
    if held = false ∧ a = 0 ∧ b = 32 then Q res t (EVM.write 32 v) else False
  | .done, xs, t, _, .done res =>
    if held = true ∧ xs.length ≤ 1022 then Q res t [] else False
  | .revert, xs, _, _, prog => xs.length ≤ 1022 ∧ prog = .fail
  | _, _, _, _, _ => False

variable {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {pc : Nat} {xs ws labels : List Nat} {c : EVM.Bytes} {tr : Trace}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

def Models (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (tr : Trace) (xs : List Nat) (t : Storage.State) (ws : List Nat)
    (prog : DSL.Fixed.Flow (Result σ)) :=
  tr.eval (words (Pure.input f)) (Pure.input f) (context j f)
    j.ledger.state.timestamp.val held Q xs t ws prog

theorem Trace.pricedSound (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels)
    (ready : Ready j f held) (ok : tr.check c labels pc = true)
    (proof : Models j f held Q tr xs t ws prog) : Priced j f held Q pc xs ws t prog := by
  subst c labels
  unfold Models at proof
  induction tr generalizing pc xs t ws prog with
  | mul tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih proof ok.2).pureOp (g:=5) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shl tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih proof ok.2).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | shr tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih proof ok.2).pureOp (g:=3) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1]
  | op step tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    exact Through.emitOp ready proof.1 first proof.2 (fun _ _ _ h => ih h last)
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
        exact (ih (proof.1 eq) ok.1.2).pureOp path (by decide) room
      rw [ite_eq_right eq] at path
      exact (jh (proof.2 eq) ok.2).pureOp path (by decide) room
  | kernel k ret tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    apply Kernel.resume (World.Pure.input f) (payload ws) first proof
    · intro paid ys path deny lim bad
      exact (pricedRevert deny lim bad).path path
    · intro paid ys path model
      exact (ih model last).path path
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    apply Arithmetic.paths (World.Pure.input f) (payload ws) first proof
    · intro paid ys path deny lim bad
      exact (pricedRevert deny lim bad).path path
    · intro paid ys path model
      exact (ih model last).path path
  | self tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact Through.self (ih proof ok.2) ok.1 (by assumption)
  | word k tail ih =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      exact Through.storeWord (transport:=priced j f held Q prog) (ih proof ok.2) ok.1 room
  | mstore tail ih =>
    rcases xs with _|⟨off,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.storeAligned (transport:=priced j f held Q prog) (ih proof ok.2) ok.1 h.1 h.2
  | mload tail ih =>
    rcases xs with _|⟨off,xs⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.loadAligned (transport:=priced j f held Q prog) (ih proof ok.2) ok.1 h.1 h.2
  | boundedLoad lastWord tail ih =>
    rcases xs with _|⟨off,xs⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      exact Through.loadAligned (transport:=priced j f held Q prog) (ih proof ok.2) ok.1 h.1 h.2.1
  | invoke d ret tail ih =>
    cases prog <;> try contradiction
    obtain ⟨call,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    obtain ⟨abi,stk,mem,room,denied,bad,cont⟩ := proof
    rw [stk,mem]
    exact pricedInvoke (ret:=.jump ret) ready abi call True.intro room denied bad (fun n hn w => ih (cont n hn w) last)
  | msize tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih proof ok.2).pureOp (g:=2) ?_ (by decide) (by simp; omega)
    simp only [EVM.step,ok.1,payload_size,show EVM.words (32*ws.length) = ws.length by
      unfold EVM.words; omega]
  | direct d short tail ih =>
    cases prog <;> try contradiction
    obtain ⟨call,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    obtain ⟨abi,stk,mem,small,room,denied,bad,cont⟩ := proof
    rw [stk,mem]
    rw [mem] at small
    exact pricedInvoke (ret:=.direct (StaticRead.Resume.after _ short) short) ready abi call small
      room denied bad (fun n hn w => ih (cont n hn w) last)
  | done =>
    cases prog <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      exact pricedDone ready ⟨ok.1,ok.2.1,ok.2.2.1⟩ ok.2.2.2 room proof
  | reply =>
    rcases xs with _|⟨a,_|⟨b,xs⟩⟩ <;> try contradiction
    cases ws <;> try contradiction
    cases prog <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact pricedReply ok proof
  | revert =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    exact pricedRevert ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ proof.1 proof.2

theorem Trace.sound (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels)
    (ready : Ready j f held) (ok : tr.check c labels pc = true)
    (proof : Models j f held Q tr xs t ws prog) : At j f held Q pc xs ws t prog :=
  forgetPrice (Trace.pricedSound img scan ready ok proof)

end FormalEVM.IR.Auto.FrameProof.Remote
