import FormalEVM.Proof.Cell.History
import FormalEVM.DSL.Cell.Committed

namespace FormalEVM.Proof.Cell
open EVM
open World.Surface (Single)
open DSL.Cell (Committed)
set_option maxRecDepth 10000

variable {c : DSL.Contract} {slot v u : String} {expr : DSL.Expr} {g : Bool}
  {s next final : Storage.State} {i : Invocation} {r : Result}
  {start z : DSL.State} {ys : List Nat} {bound : Nat} {rt : Bytes}
  {calls : List Invocation} {rs : List Result}

/-- A frame has one of three effects on the projected state. Invalid calls
    or failures leave the journal unchanged. Getters preserve its values.
    Successful setters provide an actual DSL transition witness. -/
private theorem stepCommitted (proof : Refines c slot rt bound) (closed : Rejects c rt)
    (shape : DSL.Cell.Shape c slot v u expr g)
    (diff : methodID (v ++ "()") ≠ methodID (u ++ "(uint256)"))
    (addr : i.env.caller < 2^160) (rep : Represents slot s z)
    (prior : Committed c u start ys z) (eq : i.run rt s = (r,next)) :
    (∀ k, k ≠ 0 → next.current k = s.current k) ∧
      ∃ t, Represents slot next t ∧ Committed c u start (ys ++ values u i r) t := by
  unfold Invocation.run at eq
  by_cases single : Single c i.input
  · obtain ⟨m,dec,_⟩ := single
    obtain ⟨out,t,graph,_,frame,actual⟩ :=
      proof i.input (i.context s) _ (i.enter s) z m addr rep dec
    rw [eq] at frame actual
    refine ⟨frame,?_⟩
    cases r with
    | unsupported => exact False.elim actual
    | exception =>
      obtain ⟨rfl,_⟩ := actual
      exact ⟨z,rep,by simpa [values] using prior⟩
    | done reverted data gas =>
      cases reverted with
      | true =>
        obtain ⟨rfl,_⟩ := actual
        exact ⟨z,rep,by simpa [values] using prior⟩
      | false =>
        obtain ⟨post,n,ok,_⟩ := actual
        have admit := (graph out t).mpr ⟨rfl,rfl⟩
        obtain ⟨mem,_,_,sel,_⟩ := dec
        rw [DSL.Contract.abi,shape.methods] at mem
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
        refine ⟨t,post,?_⟩
        rcases mem with rfl|rfl
        · simp only [DSL.Cell.getter,DSL.Signature.canonical,String.append_assoc] at sel
          change read 4 i.input.data = methodID (v ++ "()") at sel
          have user : DSL.Ty.address.fits (i.context s).caller = true := decide_eq_true addr
          have fit : DSL.Ty.uint.fits (z (.scalar slot)) = true :=
            decide_eq_true (rep.1 ▸ rep.2 : z (.scalar slot) < modulus)
          obtain ⟨_,rfl⟩ := (DSL.Cell.read shape user fit).mp admit
          simpa [values,sel,diff] using prior
        · simp only [DSL.Cell.setter,DSL.Signature.canonical,String.append_assoc] at sel
          change read 4 i.input.data = methodID (u ++ "(uint256)") at sel
          simp only [values,sel,ite_true]
          exact prior.write (read_lt 32 _) admit ok
  · obtain ⟨cost,bad⟩ := closed i.input (i.context s) i.gas (i.enter s) single
    rw [bad,refused] at eq
    split at eq <;> cases eq <;>
      exact ⟨fun _ _ => rfl,z,rep,by simpa [values] using prior⟩

theorem Refines.committed (proof : Refines c slot rt bound) (closed : Rejects c rt)
    (shape : DSL.Cell.Shape c slot v u expr g)
    (diff : methodID (v ++ "()") ≠ methodID (u ++ "(uint256)"))
    (addr : ∀ i ∈ calls, i.env.caller < 2^160) (rep : Represents slot s z)
    (prior : Committed c u start ys z) (run : series rt s calls = (rs,final)) :
    (∀ k, k ≠ 0 → final.current k = s.current k) ∧
      ∃ t, Represents slot final t ∧ Committed c u start (ys ++ inputs u calls rs) t := by
  induction calls generalizing s z ys rs final with
  | nil =>
    cases run
    exact ⟨fun _ _ => rfl,z,rep,by simpa [inputs] using prior⟩
  | cons i more ih =>
    rcases eq : i.run rt s with ⟨r,t⟩
    rcases tail : series rt t more with ⟨os,endState⟩
    simp only [series,eq,tail] at run
    cases run
    obtain ⟨frame,w,post,next⟩ :=
      stepCommitted proof closed shape diff (addr i (by simp)) rep prior eq
    obtain ⟨rest,last,fin,h⟩ :=
      ih (fun x hx => addr x (List.mem_cons_of_mem _ hx)) post next tail
    exact ⟨fun k hk => (rest k hk).trans (frame k hk),last,fin,
      by simpa [inputs,List.append_assoc] using h⟩

/-- A reusable projection for any certified cell, including partial
    operators. Raw calldata, variable budgets and transaction boundaries stay
    unrestricted. The only input list is reconstructed from machine exits. -/
theorem Package.committed {prices : Prices} {init : Bytes} {intrinsic paid fee : Nat}
    (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot v u expr g)
    (addr : ∀ i ∈ calls, i.env.caller < 2^160)
    (rep : Represents slot s start) (run : series rt s calls = (rs,final)) :
    (∀ k, k ≠ 0 → final.current k = s.current k) ∧
      ∃ t, Represents slot final t ∧ Committed c u start (inputs u calls rs) t := by
  obtain ⟨s',v',u',e',g',other,diff,proof,actual,_⟩ := cert.model
  have slots : [s'] = [slot] := (congrArg DSL.Contract.scalars other.2.2.2).symm.trans
    (congrArg DSL.Contract.scalars shape.2.2.2)
  have names : [v',u'] = [v,u] :=
    congrArg (List.map (fun m : DSL.Method => m.name)) (other.methods.symm.trans shape.methods)
  simp only [List.cons.injEq,and_true] at slots names
  subst s'
  obtain ⟨rfl,rfl⟩ := names
  exact proof.committed (actual.rejects other diff) shape diff addr rep .nil run

end FormalEVM.Proof.Cell
