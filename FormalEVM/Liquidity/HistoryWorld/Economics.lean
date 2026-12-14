import FormalEVM.Liquidity.HistoryWorld.Scope
import FormalEVM.Liquidity.Properties
import FormalEVM.Liquidity.Job

namespace FormalEVM.Liquidity.HistoryWorld
open World World.Execution
open DSL.Examples.Liquidity (X Y)
open Vault (held)
set_option maxRecDepth 13000

def request (m : Method) (f : Frame) : Query :=
  ⟨(method m).name,arguments (Pure.input f) m,f.sender.val,f.readOnly,.successful⟩

/-- Extract successful pool requests directly from calldata and receipts.
    Gas, transaction boundaries and trailing ABI padding may differ. -/
def requests : List Invocation → List Outcome → List Query
  | i :: is, o :: os =>
    if i.frame.owner = 256 ∧ o.exit.success = true then
      ((router.lookup (EVM.read 4 (Pure.input i.frame).data)).map
        (fun m => request m i.frame)).toList ++ requests is os
    else requests is os
  | _, _ => []

/-- Includes the raw returned bytes of every successful pool call.
    This extraction makes no assumption about method classification. -/
def outputs : List Invocation → List Outcome → List EVM.Bytes
  | i :: is, o :: os =>
    if i.frame.owner = 256 ∧ o.exit.success = true then
      Calls.data o.exit :: outputs is os
    else outputs is os
  | _, _ => []

/-- ABI output for the pool's unit, bool and uint256 methods. -/
def wire (name : String) (n : Nat) : EVM.Bytes :=
  if (DSL.Examples.Liquidity.method name).map (·.output) = some .unit then []
  else EVM.write 32 n

theorem method_wire (m : Method) (n : Nat) :
    wire (method m).name n = if (method m).output = .unit then [] else EVM.write 32 n := by
  cases m <;> rfl

def encode (q : Query) (o : DSL.Outcome) : EVM.Bytes :=
  match o.result with
  | .success n => wire q.name n
  | .failure _ => []

/-- The parent must either roll back, or implement one decoded DSL action
    with its exact return bytes and both actual token effects. -/
inductive Accounted (z : System) (f : Frame) (out : Outcome) : System → Prop
  | aborted (bad : out.exit.success = false) : Accounted z f out z
  | committed {t : System} {m : Method} {rs : List DSL.Reply} {response : DSL.Outcome} {n : Nat}
      (dec : Decodes m (Pure.input f))
      (spec : Admits m f z.pool rs response t.pool)
      (ok : response.result = .success n)
      (returned : out.exit = .returned (wire (method m).name n))
      (paid : Committed response z.left z.right t.left t.right) :
      Accounted z f out t

def Refines (P : PoolStep) : Prop :=
  ∀ {k j z f out t}, P k j z f out t → Accounted z f out t

private theorem token {a : Token.Message} {st : EVM.Storage.State} {image : EVM.Bytes}
    {keys : Token.Scope} {s t : DSL.State} (report : Token.External.Reported image keys a st s t) :
    t = s ∨ ∃ name args out, DSL.Examples.Token.admits name
      {args,sender := a.env.caller,read := s,static := a.env.static} [] out t := by
  cases report with
  | view => exact .inl rfl
  | plain explain =>
    cases explain with
    | rejected => exact .inl rfl
    | @decoded m out next _ _ spec _ =>
      cases (a.eval image st).1 with
      | done reverted _ _ =>
        cases reverted
        · exact .inr ⟨_,_,out,(spec out next).mpr ⟨rfl,rfl⟩⟩
        · exact .inl rfl
      | _ => exact .inl rfl

variable {P : PoolStep} {k : Scopes} {j final : State} {z last : System}
  {calls : List Invocation} {rs : List Outcome}

theorem extract (refines : Refines P)
    (run : Explains (Linked k) (Step P k) calls j z rs final last) :
    ∃ os, History false z.pool z.left z.right (requests calls rs) os
      last.pool last.left last.right ∧ outputs calls rs = List.zipWith encode (requests calls rs) os := by
  induction run with
  | nil => exact ⟨[],.nil ..,rfl⟩
  | @cons i rest j z a t tail final last _ _ _ step _ ih =>
    obtain ⟨os,hist,actual⟩ := ih
    cases step with
    | tokenA visit proof =>
      have other : i.frame.owner ≠ 256 := by rw [visit.owner]; decide
      simp only [requests,outputs,other,false_and,↓reduceIte]
      rcases token proof.step with eq|⟨_,_,_,h⟩
      · subst_vars; exact ⟨os,hist,actual⟩
      · exact ⟨os,.tokenA visit.external h hist,actual⟩
    | tokenB visit proof =>
      have other : i.frame.owner ≠ 256 := by rw [visit.owner]; decide
      simp only [requests,outputs,other,false_and,↓reduceIte]
      rcases token proof.step with eq|⟨_,_,_,h⟩
      · subst_vars; exact ⟨os,hist,actual⟩
      · exact ⟨os,.tokenB visit.external h hist,actual⟩
    | pool loc proof =>
      cases refines proof with
      | aborted bad =>
        simp only [requests,outputs,bad,Bool.false_eq_true,and_false,↓reduceIte]
        exact ⟨os,hist,actual⟩
      | @committed t m replies response n dec spec ok returned paid =>
        have success : a.exit.success = true := by rw [returned]; rfl
        simp only [requests,outputs,loc.owner,success,and_self,↓reduceIte,checked.located dec.2.1,
          Option.map_some,Option.toList_some,List.cons_append,List.nil_append]
        refine ⟨response :: os,.pool spec ⟨n,ok⟩ paid (by nofun) hist,?_⟩
        rw [List.zipWith_cons_cons,actual,returned,encode,ok]
        rfl

/-- An arbitrary sequence of LP operations, rollbacks and direct token
    invocations cannot consume any donated surplus. -/
theorem surplusOf (refines : Refines P) (pre : Linked k j z)
    (run : Explains (Linked k) (Step P k) calls j z rs final last) :
    held 256 z.left - X z.pool ≤ held 256 last.left - X last.pool ∧
    held 256 z.right - Y z.pool ≤ held 256 last.right - Y last.pool := by
  obtain ⟨_,hist,_⟩ := extract refines run
  obtain ⟨_,left,right,_⟩ := hist.preserves pre.valid
  exact ⟨left,right⟩

private theorem slots {s : DSL.State} {a b : EVM.Storage.State}
    (left : Represents a s) (right : Represents b s)
    (i : Nat) (hi : i < 2^160 + 2) : a.current i = b.current i := by
  match i with
  | 0 => exact left.reserves.trans right.reserves.symm
  | 1 => exact left.issued.trans right.issued.symm
  | n + 2 =>
    have h : n < 2^160 := by omega
    exact (left.units n h).trans (right.units n h).symm

/-- Conditional on equal sequences of successful pool requests, arbitrary
    direct token calls, failed pool calls and transaction boundaries cannot
    alter successful ABI outputs or any pool slot in the declared layout.
    Spending tokens outside the pool can still prevent a later deposit. -/
theorem independentOf {k' : Scopes} {calls' : List Invocation} {rs' : List Outcome}
    {j' final' : State} {z' last' : System} (refines : Refines P)
    (pre : Linked k j z) (same : z.pool = z'.pool)
    (left : Explains (Linked k) (Step P k) calls j z rs final last)
    (right : Explains (Linked k') (Step P k') calls' j' z' rs' final' last')
    (agree : requests calls rs = requests calls' rs')
    (post : Linked k final last) (post' : Linked k' final' last') :
    outputs calls rs = outputs calls' rs' ∧ last.pool = last'.pool ∧
      ∀ i, i < 2^160 + 2 →
        final.ledger.state.current 256 i = final'.ledger.state.current 256 i := by
  obtain ⟨xs,first,out⟩ := extract refines left
  obtain ⟨ys,second,out'⟩ := extract refines right
  rw [← same,← agree] at second
  obtain ⟨eq,model⟩ := noninterference pre.valid.pool.valid first second
  refine ⟨by rw [out,out',eq,agree],model,?_⟩
  exact slots post.pool (model.symm ▸ post'.pool)

end FormalEVM.Liquidity.HistoryWorld
