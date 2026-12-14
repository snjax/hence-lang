import FormalEVM.DSL.Cell.Mean

namespace FormalEVM.DSL.Cell.Mean

variable {c : Contract} {slot v u : String} {d : Nat} {guarded : Bool}
  {start s : State} {ys : List Nat}

/-- Histories cannot smuggle unrepresentable integers through the list of
    accepted inputs. Failed decodes contribute no inputs. -/
theorem History.arguments (h : History c u start ys s)
    (shape : Shape c slot v u (formula d) guarded) :
    ∀ y ∈ ys, y < 2^256 := by
  induction h with
  | nil => simp
  | @call before after ys args sender static name out prior run ih =>
    intro y member
    rcases List.mem_append.mp member with earlier|here
    · exact ih y earlier
    cases ok : out.result with
    | failure => simp [accepted,ok] at here
    | success n =>
      by_cases set : name = u
      · subst name
        simp only [accepted,ok,ite_true] at here
        have graph := run.2.2.2
        rw [shape.set] at graph
        obtain ⟨p,invoked,rfl,_⟩ := graph
        have fits : (setter slot u (formula d) guarded).toSignature.accepts args = true := by
          cases valid : (setter slot u (formula d) guarded).toSignature.accepts args with
          | true => rfl
          | false =>
            simp [Method.execute,valid] at invoked
            subst p
            cases ok
        match args with
        | [] | _ :: _ :: _ => simp [Signature.accepts,setter] at fits
        | [a] =>
          obtain rfl : y = a := by simpa using here
          simpa [Signature.accepts,setter,Ty.fits] using fits
      · simp [accepted,ok,set] at here

/-- Starting from any representable value, the set of possible update streams
    is exactly the set of uint256 lists, for every d ≥ 2. -/
theorem reachable (shape : Shape c slot v u (formula d) guarded)
    (divisor : 2 ≤ d) (fit : start (.scalar slot) < 2^256) :
    (∃ s, History c u start ys s) ↔ ∀ y ∈ ys, y < 2^256 :=
  ⟨fun ⟨_,h⟩ => h.arguments shape,progress shape divisor fit⟩

end FormalEVM.DSL.Cell.Mean
