import FormalEVM.IR.Auto.Remote.Token

/-! Compositional rule for mutable calls. On success the next proof starts
    from the child's real journal. A callee can have changed any foreign state,
    including another token used later. Only the gated owner has a frame rule. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Token
open EVM World World.Execution DSL.Fixed AbiCall
set_option maxHeartbeats 150000
set_option maxRecDepth 9000

def afterWords (req : Request) (scratch : List Nat) (e : Exit) :=
  (if (Calls.data e).length = 0 then methodID req.method.canonical else 1)::(req.args ++ scratch)

def visits (p : Process) (target : Address) (req : Request) (a : Outcome) : List Observation :=
  ⟨.call 0,child p target (calldata req),a.exit,a.gasLeft⟩ :: a.observed

variable {p : Process} {req : Request} {mode : Ack} {pc d ret cut : Nat}
    {xs scratch : List Nat} {ex : Exit} {a : Outcome} {target : Address}

private theorem afterCopy {tag : Nat} {args : List Nat} (raw : p.cpu.memory = payload (tag::args))
    (ok : mode.allowed ex = true) :
    memory p ex = payload ((if (Calls.data ex).length = 0 then tag else 1)::args) := by
  simp only [Ack.allowed,Bool.and_eq_true,Bool.or_eq_true,trueWord,decide_eq_true_eq] at ok
  rcases ok.2 with ⟨_,empty⟩ | ⟨full,one⟩
  · have eq : buffer p = p.cpu.memory := by
      rw [buffer,StaticRead.buffer_eq]
      have len : p.cpu.memory.length = 32*(tag::args).length := by rw [raw,payload_size]
      rw [len,show EVM.words (32*(tag::args).length) = (tag::args).length by
        unfold EVM.words;omega]
      simp
    have nil := List.length_eq_zero_iff.mp empty
    rw [memory,StaticRead.memory,nil]
    exact eq.trans raw
  · rw [memory,overwritten (ex:=ex) raw (Nat.le_of_eq full.symm),one,ite_eq_right (by omega)]


theorem afterMemory (h : p.cpu.memory = payload (words req scratch))
    (ok : mode.allowed ex = true) :
    memory p ex = payload (afterWords req scratch ex) := by
  simp only [words,encoded,List.cons_append] at h
  exact afterCopy h ok

/-- Everything needed to keep proving the parent, or to apply an external
    code certificate. In particular the stack, memory, gas and observations
    need not be rediscovered by symbolic execution. -/
structure Answer (p : Process) (target : Address) (req : Request) (mode : Ack)
    (ret : Nat) (xs scratch : List Nat) (a : Outcome) (q : Process) : Prop where
  targetEq : req.target = target.val
  entered : fee p target ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024
  actual : run (entry p target) (child p target (calldata req)) = some a
  success : a.exit.success = true
  reply : accepts mode.compat (decode a.exit) = true
  pending : q.journal = {a.pending with depth := p.journal.depth}
  intact : Gate.Intact p.env.owner p.journal.ledger q.journal.ledger
  locked : Gate.locked q.journal p.env.owner
  safe : ∀ o ∈ visits p target req a, Gate.Blocked p.env.owner o
  obs : q.observations = p.observations ++ visits p target req a
  data : q.returnData = Calls.data a.exit
  cpu : q.cpu = ⟨ret,xs,payload (afterWords req scratch a.exit)⟩
  env : q.env = {p.env with gas := q.env.gas}
  code : image q = image p
  cost : q.env.gas + (fee p target + (grant p target - a.gasLeft)) + mode.price a.exit =
    p.env.gas

theorem Site.answer (site : Site p req mode pc d ret xs scratch)
    (gate : Gate.Installed (p.journal.ledger.code p.env.owner) cut)
    (busy : Gate.locked p.journal p.env.owner)
    (addr : req.target = target.val)
    (entered : fee p target ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024)
    (actual : run (entry p target) (child p target (calldata req)) = some a)
    (accepted : mode.allowed a.exit = true)
    (paid : mode.price a.exit ≤ (finish p target (calldata req) (mode.rest req.target ret xs) a).env.gas) :
    Answer p target req mode ret xs scratch a
      (skip (finish p target (calldata req) (mode.rest req.target ret xs) a) (mode.price a.exit) ret xs) := by
  have good : a.exit.success = true := ((Bool.and_eq_true _ _).mp accepted).1
  let rest := mode.rest req.target ret xs
  let b := finish p target (calldata req) rest a
  have guarded := AbiCall.guarded gate busy actual rest
  refine ⟨addr,entered,actual,good,(allowed mode _).symm.trans accepted,?_,guarded.1,?_,
    guarded.2,rfl,rfl,?_,rfl,image_eq actual rest,?_⟩
  · change {a.finish _ with depth := p.journal.depth} = _
    rw [Attempt.finish,ite_eq_left good]
  · change b.journal.ledger.state.transient p.env.owner 0 ≠ 0
    rw [guarded.1.transient];exact busy
  · change (⟨ret,xs,memory p a.exit⟩ : EVM.Frame) = _
    rw [afterMemory (p:=p) (req:=req) (scratch:=scratch) (by rw [site.cpu]) accepted]
  · have reserve : grant p target ≤ p.env.gas - fee p target := Balance.grant_le p target
    have src := entered.1
    change b.env.gas - mode.price a.exit + _ + _ = _
    change mode.price a.exit ≤ b.env.gas at paid
    have debit : b.env.gas = _ := exactGas actual rest
    omega

abbrev Continuation := Reply → Process → Option Outcome

def dispatch (mode : Ack) (j : State) (b : Process) (ret : Nat) (xs : List Nat)
    (e : Exit) (k : Continuation) :=
  if accepts mode.compat (decode e) then
    if b.env.gas < mode.price e then some ⟨j,.exception,0,b.observations⟩
    else k (decode e) (skip b (mode.price e) ret xs)
  else Gate.rejected j b (mode.price e + 5)

def invoke (j : State) (p : Process) (target : Address) (req : Request) (mode : Ack)
    (ret : Nat) (xs : List Nat) (k : Continuation) :=
  let rest := mode.rest req.target ret xs
  if p.env.gas < fee p target then some ⟨j,.exception,0,p.observations⟩
  else if p.journal.depth+1 > 1024 then
    Gate.rejected j (declined p target rest) (mode.price .refused + 5)
  else (run (entry p target) (child p target (calldata req))).bind fun a =>
    dispatch mode j (finish p target (calldata req) rest a) ret xs a.exit k

theorem Site.fold (site : Site p req mode pc d ret xs scratch)
    (gate : Gate.Installed (p.journal.ledger.code p.env.owner) cut)
    (busy : Gate.locked p.journal p.env.owner) (j : State) (k : Continuation)
    (tail : ∀ a q, Answer p ⟨req.target,site.bound⟩ req mode ret xs scratch a q →
       eval j q = k (decode a.exit) q) :
    eval j p = invoke j p ⟨req.target,site.bound⟩ req mode ret xs k := by
  rw [site.execute j]
  unfold invoke
  dsimp only
  split
  · rfl
  next enough =>
    split
    · rfl
    next fits =>
      let target : Address := ⟨req.target,site.bound⟩
      cases ran : run (entry p target) (child p target (calldata req)) with
      | none => rfl
      | some a =>
        simp only [Option.bind_some,dispatch,Ack.settle,←allowed]
        split
        next ok =>
          split
          · rfl
          next paid =>
            exact tail a _ (site.answer gate busy rfl
              ⟨Nat.le_of_not_lt enough,Nat.le_of_not_lt fits⟩ ran ok (Nat.le_of_not_lt paid))
        · rfl

end FormalEVM.IR.Auto.FrameProof.Remote.Token
