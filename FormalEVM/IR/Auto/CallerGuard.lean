import FormalEVM.IR.Auto.DynamicQuery
import FormalEVM.World.Reject
import FormalEVM.Proof.Arithmetic

/-! Continuation for contracts which identify a caller by a static getter.
    The compiled condition may fuse all tests into one branch. We check
    the result against typed ABI decoding and the next DSL rule. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
attribute [local irreducible] EVM.read EVM.Storage.run
set_option maxHeartbeats 600000

def callerRule : DSL.Rule := ⟨[],.require (.eq (.response 0) .sender) none⟩

def agrees (who : Address) (ex : Exit) : Bool :=
  decide ((Wire.decode .address ex).reply = .returned who.val)

theorem agrees_source (ctx : DSL.Context) (who : Address) (sender : ctx.sender = who.val)
    (ex : Exit) (i : DSL.Interaction) (target : Nat) :
    let r := (Wire.decode .address ex).reply
    let dsl := Wire.resume {} i target [] r
    ((dsl.step ctx callerRule).bind (fun t => some t.stopped.isNone)) = some (agrees who ex) := by
  unfold agrees
  cases (Wire.decode .address ex).reply with
  | returned n =>
    by_cases eq : n = who.val <;>
      simp [callerRule,Wire.resume,DSL.Frame.step,DSL.Frame.apply,DSL.enabled,DSL.Expr.eval,
        sender,eq,DSL.Frame.fail]
  | _ => rfl

/-- This bitwise expression is inferred by the straight-line path generator. -/
def guardBits (caller : Nat) (m : Bytes) (n ok : Nat) :=
  (caller ^^^ EVM.read 32 (m.drop 0)) ||| (EVM.flag (n < 32) ||| EVM.flag (ok = 0))

theorem guardBits_zero (who : Address) (m : Bytes) (ex : Exit)
    (copied : 32 ≤ (data ex).length → EVM.read 32 m = EVM.read 32 (data ex)) :
    guardBits who.val m (data ex).length (if ex.success then 1 else 0) = 0 ↔
      agrees who ex = true := by
  simp only [guardBits,List.drop_zero,Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero]
  cases ex with
  | returned bs =>
    by_cases full : 32 ≤ bs.length
    · have len : bs.isEmpty = false := by simp; intro h; simp [h] at full
      have word : EVM.read 32 m = EVM.read 32 bs := copied full
      by_cases eq : EVM.read 32 bs = who.val
      · simp [agrees,Wire.decode,DSL.Ty.fits,Wire.Decoded.reply,len,Nat.not_lt_of_ge full,
          Exit.success,data,word,eq,who.isLt]
      · simp [agrees,Wire.decode,DSL.Ty.fits,len,Nat.not_lt_of_ge full,Exit.success,data,
          word,Ne.symm eq]
        split <;> simp [Wire.Decoded.reply,eq]
    · have short := Nat.lt_of_not_le full
      cases empty : bs.isEmpty <;>
        simp [agrees,Wire.decode,Wire.Decoded.reply,Exit.success,data,short,empty]
  | _ => simp [agrees,Wire.decode,Wire.Decoded.reply,Exit.success]

/-- Inputs, preserved tail, memory and gas are checked against both
    generated blocks. RETURNDATASIZE is a world instruction between them. -/
structure Guard (code : Bytes) (width pc dst reject : Nat) : Prop where
  head : ∀ i e s ok (xs : List Nat) m, xs.length = width →
    EVM.Storage.Plain code i e ⟨pc,ok::xs,m⟩ s 6
      ⟨pc+3,32::EVM.flag (ok = 0)::xs,m⟩ s
  size : (code[pc+3]?.getD 0).toNat = 0x3d
  tail : ∀ i (e : EVM.Storage.Env) s ok n (xs : List Nat) (m : Bytes),
    xs.length = width → 32 ≤ m.length →
    EVM.Storage.Plain code i e ⟨pc+4,n::32::EVM.flag (ok = 0)::xs,m⟩ s 32
      ⟨if guardBits e.caller m n ok = 0 then dst else reject,xs,m⟩ s
  deny : Gate.Deny code reject

variable {q : Process} {pc dst reject : Nat} {xs : List Nat}

private theorem linear {cpu : EVM.Frame} {k : Nat}
    (path : EVM.Storage.Plain (image q) (Pure.input q.env) (context q.journal q.env)
      q.cpu (project q.journal q.env.owner) k cpu (project q.journal q.env.owner)) :
    Gate.Linear q k (next q k cpu q.journal) := by
  simpa only [applyStorage,patch_project,next] using Gate.Linear.storage (p := q) path

def guarded (j : State) (q : Process) (ex : Exit) (xs : List Nat) (dst : Nat) :=
  if agrees q.env.sender ex then
    if q.env.gas < 40 then some ⟨j,.exception,0,q.observations⟩
    else eval j (next q 40 ⟨dst,xs,q.cpu.memory⟩ q.journal)
  else Gate.rejected j q 45

theorem Guard.execute (h : Guard (image q) xs.length pc dst reject) (j : State) (ex : Exit)
    (start : q.cpu.pc = pc) (stack : q.cpu.stack = (if ex.success then 1 else 0)::xs)
    (raw : q.returnData = data ex) (room : 32 ≤ q.cpu.memory.length)
    (width : xs.length ≤ 1018)
    (copied : 32 ≤ (data ex).length → EVM.read 32 q.cpu.memory = EVM.read 32 (data ex)) :
    eval j q = guarded j q ex xs dst := by
  let ok := if ex.success then 1 else 0
  let fs := 32 :: EVM.flag (ok = 0) :: xs
  let a := next q 6 ⟨pc+3,fs,q.cpu.memory⟩ q.journal
  let b := next a 2 ⟨pc+4,(data ex).length::fs,q.cpu.memory⟩ a.journal
  have first : Gate.Linear q 6 a := by
    apply linear
    rw [show q.cpu = ⟨pc,ok::xs,q.cpu.memory⟩ from by rw [←start,show ok::xs = _ from stack.symm]]
    exact h.head _ _ _ ok xs _ rfl
  have middle : Gate.Linear a 2 b := by
    have step := step_returndatasize (p := a) h.size
    rw [show a.returnData = data ex from raw] at step
    exact Gate.Linear.step step (by decide) (by simp [fs];omega)
  let endPC := if agrees q.env.sender ex then dst else reject
  have last : Gate.Linear b 32 (next b 32 ⟨endPC,xs,q.cpu.memory⟩ b.journal) := by
    apply linear
    unfold endPC
    simp only [← guardBits_zero _ _ _ copied]
    exact h.tail _ _ _ ok (data ex).length xs _ rfl room
  have all : Gate.Linear q 40 (next q 40 ⟨endPC,xs,q.cpu.memory⟩ q.journal) := by
    simpa only [a,b,next,Nat.sub_sub] using (first.trans middle).trans last
  unfold guarded
  unfold endPC at all
  split
  next yes =>
    rw [ite_eq_left yes] at all
    split
    · exact all.low (by assumption) j
    · exact all.paid (Nat.le_of_not_lt (by assumption)) j
  next no =>
    rw [ite_eq_right no] at all
    exact Gate.Deny.linear (q := next q 40 ⟨reject,xs,q.cpu.memory⟩ q.journal)
      h.deny all rfl (by omega) j

def authorized (j : State) (q : Process) (target : Address) (args : Bytes)
    (xs : List Nat) (dst : Nat) : Option Execution.Outcome :=
  if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    guarded j (StaticRead.declined q target xs) .refused xs dst
  else (run (StaticRead.entry q target) (StaticRead.child q target args)).bind fun a =>
    guarded j (StaticRead.finish q target args xs a) a.exit xs dst

theorem Guard.invoke_eq {target : Address} {args : Bytes}
    (h : Guard (image q) xs.length (pc+2) dst reject)
    (site : StaticRead.Site q target args xs) (atPC : q.cpu.pc = pc) (j : State) :
    invoke j q target args xs = authorized j q target args xs dst := by
  subst pc
  unfold invoke authorized
  split
  · rfl
  split
  · have room := Nat.le_trans site.room (StaticRead.padded q)
    apply Guard.execute (q := StaticRead.declined q target xs) h j .refused rfl rfl rfl
      _ site.width
    · simp [data]
    · simp [StaticRead.declined,StaticRead.buffer_length,room]
  cases ran : run (StaticRead.entry q target) (StaticRead.child q target args) with
  | none => rfl
  | some a =>
    have same : Guard (image (StaticRead.finish q target args xs a)) xs.length
        (q.cpu.pc+2) dst reject := by rw [StaticRead.image_eq ran]; exact h
    apply Guard.execute (q := StaticRead.finish q target args xs a) same j a.exit rfl rfl rfl
      _ site.width (StaticRead.copied q a.exit)
    change 32 ≤ (StaticRead.memory q a.exit).length
    rw [StaticRead.memory_length site.room]
    exact Nat.le_trans site.room (StaticRead.padded q)

variable {a : DSL.Bounded.Action} {name : String} {sig : DSL.Signature}
  {code : Bytes} {accepts : EVM.Input → Prop} {key price fee : Nat}

/-- A typed reply is required before any subsequent transition. The
    accepted continuation begins at dst with exactly the ABI tuple stack.
    The source law also runs for malformed, unsuccessful and refused calls. -/
def InstalledGuard (code : Bytes) (accepts : EVM.Input → Prop) (a : DSL.Bounded.Action)
    (name : String) (sig : DSL.Signature) (key price fee pc dst : Nat) : Prop :=
  InstalledQuery code accepts a name sig key price fee pc ∧
  a.method.body[1]? = some callerRule ∧ sig.output = .address ∧
  ∀ (j : State) (f : Frame), World.Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = code → accepts (Pure.input f) →
    ∀ (xs : List Nat), stack (f.data.drop 4) (fields a.params) [] = some xs →
    ∀ (target : Address), (project j f.owner).current key = target.val →
    let cost := prefixCost j f price fee key
    ∃ q : Process, Gate.Linear (start j f) cost q ∧ q.journal.ledger = j.ledger ∧
      q.env = {f with gas := f.gas-cost} ∧ q.cpu.pc = pc ∧
      q.journal = (prepared j f key cost).journal ∧ q.observations = [] ∧
      StaticRead.Site q target (payload sig) xs ∧
      (∀ ctx : DSL.Context, ctx.sender = f.sender.val → ctx.read (.scalar name) = target.val →
        Wire.frame Wire.ethereum (query name sig) ctx f (StaticRead.grant q target) =
          some (StaticRead.child q target (payload sig)) ∧
        ∀ ex : Exit, let r := (Wire.decode sig.output ex).reply
          let dsl := Wire.resume {} (query name sig) target.val [] r
          ((dsl.step ctx callerRule).bind (fun t => some t.stopped.isNone)) =
            some (agrees f.sender ex)) ∧
      run j f = if f.gas < cost then some ⟨j,.exception,0,[]⟩
        else authorized j q target (payload sig) xs dst

theorem linkGuard (inst : InstalledQuery code accepts a name sig key price fee pc)
    (rule : a.method.body[1]? = some callerRule) (out : sig.output = .address)
    (g : Guard code (2 * (fields a.params).length) (pc+2) dst reject) :
    InstalledGuard code accepts a name sig key price fee pc dst := by
  refine ⟨inst,rule,out,?_⟩
  intro j f native img accept xs decoded target addr
  obtain ⟨p,lin,ledger,env,atPC,pre,trace,site,wire,exec⟩ :=
    inst.2 j f native img accept xs decoded target addr
  have size : xs.length = 2 * (fields a.params).length := by simpa using width decoded
  have same : image p = code := by rw [image,ledger,env]; exact img
  rw [← size,←same] at g
  refine ⟨p,lin,ledger,env,atPC,pre,trace,site,?_,?_⟩
  · intro ctx sender src
    refine ⟨wire ctx src,?_⟩
    intro ex
    rw [out]
    exact agrees_source ctx f.sender sender ex _ _
  · rw [exec,g.invoke_eq site atPC]

end FormalEVM.IR.Auto.Dynamic
