import FormalEVM.IR.Auto.Batch.TokenCoverage

/-! The token query certificate exposes the exact price, including warm slots,
and the word actually decoded by the client. The keys are inferred from the
requests. Read-only access needs no separation axiom. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open DSL.Examples.Token (bal limit supply)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def readCells (req : Request) : List Token.Cell :=
  match req.args with
  | [x] => if req.method = TokenPeer.interface .balanceOf then [.balance x] else []
  | [x,y] => if req.method = TokenPeer.interface .allowance then [.allowance x y] else []
  | _ => []

def readKeys (tr : Transcript) : Keys :=
  fun token k => k ∈ tr.flatMap fun (req,_) =>
    if req.target = token.val then readCells req else []

def readValue (req : Request) (s : DSL.State) : Option Nat :=
  match req.args with
  | [] => if req.method = TokenPeer.interface .totalSupply then some supply else none
  | [x] => if req.method = TokenPeer.interface .balanceOf then some (s (bal x)) else none
  | [x,y] => if req.method = TokenPeer.interface .allowance then some (s (limit x y)) else none
  | _ => none

def readTariff (req : Request) (st : Storage.State) : Nat :=
  match req.args with
  | [x] => 173 + Storage.sloadCost (st.warm (Token.balanceSlot x))
  | [x,y] => 266 + Storage.sloadCost (st.warm (Token.allowanceSlot x y))
  | _ => Token.fee .totalSupply + Token.Metadata.cost .totalSupply

def ReadOutcome (req : Request) (s : DSL.State) (j : State) (f : World.Frame) (o : Outcome) :=
  let fee := readTariff req (project j f.owner)
  ∃ n, readValue req s = some n ∧ n < 2^256 ∧
    o.observed = [] ∧ o.gasLeft = f.gas - fee ∧
    o.exit = (if f.gas < fee then .exception else .returned (write 32 n)) ∧
    Remote.decode o.exit = if f.gas < fee then .reverted else .returned [n]

variable {req : Request} {j : State} {f : World.Frame} {o : Outcome} {s : DSL.State}

private theorem answer {n : Nat} (v : readValue req s = some n) (bound : n < 2^256)
    (physical : observe j f.owner (localRun j f) = some o)
    (installed : j.ledger.code f.codeAt = Token.code) (post : Storage.State)
    (exactRun : let st := project j f.owner
                let fee := readTariff req st
                Storage.run Token.code (World.Pure.input f) (context j f) f.gas st =
                  if f.gas < fee then (.exception,st)
                  else (.done false (write 32 n) (f.gas-fee),post)) :
    ReadOutcome req s j f o := by
  refine ⟨n,v,bound,?_⟩
  unfold localRun at physical
  dsimp only at exactRun
  rw [installed,exactRun] at physical
  split at physical
  next low =>
    cases Option.some.inj physical
    rw [ite_eq_left low,ite_eq_left low,Nat.sub_eq_zero_of_le (Nat.le_of_lt low)]
    exact ⟨rfl,rfl,rfl,rfl⟩
  next enough =>
    cases Option.some.inj physical
    rw [ite_eq_right enough,ite_eq_right enough]
    refine ⟨rfl,rfl,rfl,?_⟩
    change Remote.decode (.returned (write 32 n)) = _
    simp [Remote.decode, World.Exit.success, World.Calls.data,write_length,read_write,
      Nat.mod_eq_of_lt (show n < 256^32 from bound)]

/-- The only state assumptions concern the cells queried by this call.
Every budget is classified using the actual child frame. -/
theorem readRuns {hs : List Header} {images : Remote.Images} {caller : World.Address}
    {keys : Token.Scope} (effects : TokenPeer.Effects hs Token.code)
    (called : req.method ∈ hs) (isView : req.method.view = true)
    (valid : req.method.accepts req.args = true)
    (child : Remote.Child images caller req j f)
    (native : World.Calls.precompile f.codeAt = false) (loaded : images f.codeAt = Token.code)
    (reach : DSL.Examples.Token.Reachable s) (rep : Token.Represents keys (project j f.owner) s)
    (seen : ∀ k ∈ readCells req, keys k) :
    ∃ o, World.Execution.run j f = some o ∧ ReadOutcome req s j f o := by
  obtain ⟨m,entry,tag,exec⟩ := effects _ called
  obtain ⟨dec,args,summary⟩ := exec child native loaded rfl valid
  have covers : Token.Covers keys (World.Pure.input f) (context j f) m := by
    rw [tag] at isView
    cases m <;> try (change false = true at isView; contradiction)
    all_goals first | trivial | (simp [readCells,tag,←args, Token.arguments] at seen; exact seen)
  obtain ⟨out,actual,report,_⟩ := summary keys s reach rep covers
  refine ⟨out,actual,?_⟩
  have conclude := @answer req j f out s
  have code : j.ledger.code f.codeAt = Token.code := by rw [child.imagesEq,loaded]
  rw [tag] at isView
  cases m <;> try (change false = true at isView; contradiction)
  case balanceOf =>
    have bounded : s (bal (Token.arg (World.Pure.input f) 4)) < 2^256 :=
      Nat.lt_of_le_of_lt ((DSL.Examples.Token.invariant_iff.mp reach.valid.1).bound _) (by decide)
    refine @conclude _ (by simp [readValue,tag,←args,Token.arguments]) bounded report.physical code
      ((project j f.owner).touch (Token.balanceSlot (Token.arg (World.Pure.input f) 4))) ?_
    simp only [readTariff,←args,Token.arguments]
    exact (Token.balanceOfCertified dec (context j f) _ s reach f.sender.isLt
      (rep (.balance _) covers)).2 f.gas
  case allowance =>
    let i := World.Pure.input f
    let x := Token.arg i 4
    let y := Token.arg i 36
    refine @conclude (s (limit x y)) (by simp [x,y,i,readValue,tag,←args,Token.arguments])
      (reach.valid.2 x y).1 report.physical code
      ((project j f.owner).touch (Token.allowanceSlot x y)) ?_
    simp only [readTariff,←args,Token.arguments]
    exact (Token.allowanceCertified dec (context j f) _ s reach f.sender.isLt
      (rep (.allowance _ _) covers)).2 f.gas
  case totalSupply =>
    refine @conclude supply (by simp [readValue,tag,←args,Token.arguments]) (by decide)
      report.physical code (project j f.owner) ?_
    simp only [readTariff,←args,Token.arguments]
    rw [(Token.Metadata.certified .totalSupply dec.1 (context j f) _ s reach f.sender.isLt).2]
    simp only [Bill.settle,Token.Metadata.methodTag]
    split <;> simp only [*,↓reduceIte] <;> rfl
  all_goals simp [TokenPeer.entries] at entry

theorem readOutcome {hs : List Header} {images : Remote.Images} {caller : World.Address}
    {keys : Token.Scope} (effects : TokenPeer.Effects hs Token.code)
    (called : req.method ∈ hs) (isView : req.method.view = true)
    (valid : req.method.accepts req.args = true)
    (child : Remote.Child images caller req j f) (ran : World.Execution.run j f = some o)
    (native : World.Calls.precompile f.codeAt = false) (loaded : images f.codeAt = Token.code)
    (reach : DSL.Examples.Token.Reachable s) (rep : Token.Represents keys (project j f.owner) s)
    (seen : ∀ k ∈ readCells req, keys k) :
    ReadOutcome req s j f o := by
  obtain ⟨out,actual,r⟩ := readRuns effects called isView valid child native loaded reach rep seen
  rw [ran] at actual
  cases Option.some.inj actual
  exact r

end FormalEVM.IR.Auto.Batch.Timed.Calls
