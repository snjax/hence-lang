import FormalEVM.Proof.Library
import FormalEVM.World.ExecutionCall
import FormalEVM.World.ExecutionOps
import FormalEVM.World.Surface

namespace FormalEVM.Proof
open World World.Execution

variable {c : DSL.Contract} {name : String} {sig boot good bad fee peak : Nat}
  {init rt fragment : EVM.Bytes} {m : DSL.Method}

theorem Binary.closedABI (cert : Binary c name sig init rt boot good bad m) :
    Surface.Closed c rt := by
  intro j f native installed miss
  have fail : ¬ ((Pure.input f).value = 0 ∧ 68 ≤ (Pure.input f).data.length ∧
      EVM.read 4 (Pure.input f).data = sig) := by
    rintro ⟨v,l,s⟩
    apply miss
    simp only [Surface.Single,Surface.Decodes,Surface.Matches,DSL.Contract.abi,cert.unique,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨m.toSignature,⟨rfl,v,?_,s.trans cert.selectorID.symm,?_⟩,fun _ ok => ok.1.symm⟩
    · simp only [cert.inputs]; exact l
    · unfold Surface.args DSL.Signature.accepts
      rw [cert.inputs]
      have fit (n : Nat) : DSL.Ty.uint.fits (EVM.read 32 ((Pure.input f).data.drop n)) = true :=
        decide_eq_true (EVM.read_lt 32 _)
      simp [Surface.words,fit]
  have actual := run_pure (j:=j) (f:=f) native installed cert.call
  rw [quote,ite_eq_right fail] at actual
  apply Surface.refused
  refine ⟨bad,?_⟩
  rw [actual, Pure.expected]
  dsimp
  split <;> rfl

namespace Inline

def encoded (sig a b : Nat) (tail : EVM.Bytes) : EVM.Input :=
  ⟨EVM.write 4 sig ++ (EVM.write 32 a ++ (EVM.write 32 b ++ tail)),0⟩

def Accepts (sig a b : Nat) (i : EVM.Input) : Prop :=
  i.value = 0 ∧ 68 ≤ i.data.length ∧ EVM.read 4 i.data = sig ∧ x i = a ∧ y i = b

theorem encode {a b : Nat} (hs : sig < 2^32) (wa : a < EVM.modulus)
    (wb : b < EVM.modulus) (tail : EVM.Bytes) : Accepts sig a b (encoded sig a b tail) := by
  have drop (n v : Nat) (rest : EVM.Bytes) : (EVM.write n v ++ rest).drop n = rest := by
    simp
  unfold Accepts encoded x y
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp; omega
  · rw [read_prefix,EVM.read_write,Nat.mod_eq_of_lt (show sig < 256^4 from hs)]
  · rw [drop,read_prefix,EVM.read_write,Nat.mod_eq_of_lt (show a < 256^32 from wa)]
  · rw [show 36 = 4 + 32 from rfl, ← List.drop_drop,drop,drop,read_prefix,EVM.read_write,
        Nat.mod_eq_of_lt (show b < 256^32 from wb)]

def bill (success failure flag result : Nat) : EVM.Bill :=
  if flag = 0 then ⟨success,false,EVM.write 32 result⟩ else ⟨failure,true,[]⟩

end Inline

/-- Both placements implement one DSL result. The caller of the fragment must
    propagate its error flag. Each placement has its own gas and continuation. -/
def Substitution (c : DSL.Contract) (name : String) (sig : Nat) (rt fragment : EVM.Bytes)
    (good bad fee peak : Nat) : Prop :=
  Surface.Closed c rt ∧
  ∀ (a b : Nat), a < EVM.modulus → b < EVM.modulus →
    (∀ tail, Inline.Accepts sig a b (Inline.encoded sig a b tail)) ∧
    ∀ (pre post mem : EVM.Bytes) (stack : List Nat), stack.length + peak ≤ 1024 →
    ∀ host : Process, ∃ flag result : Nat,
      (∀ ctx : DSL.Context, ctx.args = [a,b] → DSL.Ty.address.fits ctx.sender = true →
        ∀ out s, c.admits name ctx [] out s ↔
          out = DSL.Outcome.ofValue (if flag = 0 then some result else none) ∧ s = ctx.read) ∧
      (∀ (j : State) (f : World.Frame), Calls.precompile f.codeAt = false →
        j.ledger.code f.codeAt = rt → Inline.Accepts sig a b (Pure.input f) →
        run j f = some (Pure.expected (Inline.bill good bad flag result) j f.gas)) ∧
      (∀ (p : Process) (t : Call), Calls.beginCall p = .entered t →
        Calls.precompile t.child.codeAt = false → t.entry.ledger.code t.child.codeAt = rt →
        Inline.Accepts sig a b (Pure.input t.child) →
        Path p (resume t (Pure.expected (Inline.bill good bad flag result) t.entry t.child.gas))) ∧
      (image host = pre ++ (fragment ++ post) →
        host.cpu = ⟨pre.length,a::b::stack,mem⟩ →
        (fee ≤ host.env.gas → Path host (Execution.next host fee
          ⟨pre.length + fragment.length,flag::result::stack,mem⟩ host.journal)) ∧
        (host.env.gas < fee → ∀ entry, eval entry host =
          some ⟨entry,.exception,0,host.observations⟩))

theorem Binary.substitute (cert : Binary c name sig init rt boot good bad m)
    (localCode : Inline m fragment fee peak) :
    Substitution c name sig rt fragment good bad fee peak := by
  refine ⟨cert.closedABI,?_⟩
  intro a b wa wb
  have hs : sig < 2^32 := cert.selectorID ▸ EVM.methodID_lt _
  refine ⟨Inline.encode hs wa wb,?_⟩
  intro pre post mem stack room host
  obtain ⟨flag,result,ok,path⟩ :=
    localCode.execute a b wa wb pre post mem (Pure.input host.env) stack room
  have ext (j : State) (f : World.Frame) (native : Calls.precompile f.codeAt = false)
      (installed : j.ledger.code f.codeAt = rt) (args : Inline.Accepts sig a b (Pure.input f)) :
      run j f = some (Pure.expected (Inline.bill good bad flag result) j f.gas) := by
    obtain ⟨v,l,s,u,w⟩ := args
    have h := run_pure (j:=j) (f:=f) native installed cert.call
    rw [quote,ite_eq_left ⟨v,l,s⟩,output,DSL.Method.outputValue,cert.returns,u,w,ok] at h
    by_cases zero : flag = 0 <;> simpa [Inline.bill,zero] using h
  refine ⟨flag,result,?_,ext,?_,?_⟩
  · intro ctx args addr out s
    have h := cert.spec (Inline.args a b) ctx (by rw [Inline.first wa,Inline.second wb,args]) addr out s
    rw [output,DSL.Method.outputValue,cert.returns,Inline.first wa,Inline.second wb,ok] at h
    exact h
  · intro p t entered native installed args
    apply Path.enter entered (ext _ _ native installed args)
    unfold Pure.expected
    split <;> simp
  · intro code cpu
    rw [← code,← cpu] at path
    exact ⟨Path.pure path,pure_short path⟩

end FormalEVM.Proof
