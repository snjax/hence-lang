import FormalEVM.Proof.Cell.Spectrum

namespace FormalEVM.Proof.Cell
open EVM
open World.Surface (Decodes args)
set_option maxRecDepth 10000

/-- The developer can prove totality on the actual mathematical expression,
    without proving a range theorem about any intermediate in the emitted code. -/
def Total (expr : DSL.Expr) : Prop :=
  ∀ x y, x < modulus → y < modulus → ∃ n, expr.output .uint {args := [x,y]} = some n

variable {c : DSL.Contract} {slot v u : String} {expr : DSL.Expr} {g : Bool}
  {s next final : Storage.State} {z : DSL.State} {r : Result}
  {ys : List Nat} {bound sender account gas y : Nat} {rt : Bytes} {rs : List Result}

private theorem decode (shape : DSL.Cell.Shape c slot v u expr g)
    (word : y < modulus) (account sender gas : Nat) :
    let i := encoded u account sender gas y
    let m := (DSL.Cell.setter slot u expr g).toSignature
    Decodes c m i.input ∧ args m i.input = [y] ∧
    ∀ data left, values u i (.done false data left) = [y] := by
  let i := encoded u account sender gas y
  let m := (DSL.Cell.setter slot u expr g).toSignature
  have selector : read 4 i.input.data = methodID (u ++ "(uint256)") :=
    (read_write 4 _).trans (Nat.mod_eq_of_lt (methodID_lt _))
  have decoded : read 32 (i.input.data.drop 4) = y :=
    (read_write 32 _).trans (Nat.mod_eq_of_lt word)
  have arguments : args m i.input = [y] := congrArg (fun a => [a]) decoded
  have id : m.canonical = u ++ "(uint256)" := by
    simp only [m,DSL.Signature.canonical,DSL.Cell.setter,String.append_assoc]; rfl
  refine ⟨⟨?_,rfl,?_,selector.trans (congrArg methodID id.symm),?_⟩,arguments,?_⟩
  · simp [DSL.Contract.abi,shape.methods]
  · simp [encoded,DSL.Cell.setter]
  · change m.accepts (args m i.input) = true
    rw [arguments]
    simpa [m,DSL.Cell.setter,DSL.Signature.accepts,DSL.Ty.fits] using word
  · intro data left
    change values u i (.done false data left) = [y]
    simp only [values,selector,ite_true,decoded]

private theorem charged (proof : Refines c slot rt bound)
    (shape : DSL.Cell.Shape c slot v u expr g) (total : Total expr)
    (valid : sender < 2^160) (budget : bound ≤ gas)
    (rep : Represents slot s z) (word : y < modulus)
    (run : (encoded u account sender gas y).run rt s = (r,next)) :
    ∃ t data left, Represents slot next t ∧ r = .done false data left ∧
      values u (encoded u account sender gas y) r = [y] := by
  let i := encoded u account sender gas y
  obtain ⟨decoded,arguments,contributes⟩ := decode shape word account sender gas
  obtain ⟨out,t,graph,_,_,actual⟩ := proof i.input (i.context s) gas
    (i.enter s) z _ valid rep decoded
  have admit := (graph out t).mpr ⟨rfl,rfl⟩
  rw [arguments] at admit
  have user : DSL.Ty.address.fits sender = true := decide_eq_true valid
  have input : DSL.Ty.uint.fits y = true := decide_eq_true word
  have written := ((DSL.Cell.update (s := z) (static := false) shape user input).mp admit).1
  obtain ⟨n,h⟩ := total _ y (rep.1 ▸ rep.2) word
  rw [DSL.Cell.success h] at written
  have success : out.result = .success n := by rw [written]; rfl
  change Storage.run rt i.input (i.context s) gas (i.enter s) = (r,next) at run
  rw [run] at actual
  cases r with
  | unsupported => exact False.elim actual
  | exception =>
    obtain ⟨_,low|fault⟩ := actual
    · exact False.elim (Nat.not_lt_of_ge budget low)
    · cases success.symm.trans fault
  | done reverted data left =>
    cases reverted with
    | true =>
      obtain ⟨_,_,bad|bad⟩ := actual <;> cases success.symm.trans bad
    | false => exact ⟨t,data,left,actual.1,rfl,contributes data left⟩

/-- All encoded updates of a total cell succeed if every frame gets the
    certified budget. This applies to any representable starting value. -/
theorem Refines.funded (proof : Refines c slot rt bound)
    (shape : DSL.Cell.Shape c slot v u expr g) (total : Total expr)
    (valid : sender < 2^160) (budget : bound ≤ gas)
    (rep : Represents slot s z) (words : ∀ y ∈ ys, y < modulus)
    (run : series rt s (ys.map (encoded u account sender gas)) = (rs,final)) :
    Completed rs ∧ inputs u (ys.map (encoded u account sender gas)) rs = ys := by
  induction ys generalizing s z rs final with
  | nil =>
    cases run
    exact ⟨by simp [Completed],rfl⟩
  | cons y tail ih =>
    rcases eq : (encoded u account sender gas y).run rt s with ⟨r,t⟩
    rcases rest : series rt t (tail.map (encoded u account sender gas)) with ⟨os,endState⟩
    simp only [List.map_cons,series,eq,rest] at run
    cases run
    obtain ⟨w,data,left,post,ok,one⟩ :=
      charged proof shape total valid budget rep (words y (by simp)) eq
    obtain ⟨after,accepted⟩ :=
      ih post (fun a ha => words a (List.mem_cons_of_mem _ ha)) rest
    constructor
    · intro result member
      rcases List.mem_cons.mp member with rfl|later
      · exact ⟨_,_,ok⟩
      · exact after result later
    · simp [inputs,one,accepted]

theorem Package.funded {prices : Prices} {init : Bytes} {intrinsic paid fee : Nat}
    (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot v u expr g) (total : Total expr)
    (valid : sender < 2^160) (budget : 22113 + prices.updateCost + fee ≤ gas)
    (rep : Represents slot s z) (words : ∀ y ∈ ys, y < modulus)
    (run : series rt s (ys.map (encoded u account sender gas)) = (rs,final)) :
    Completed rs ∧ inputs u (ys.map (encoded u account sender gas)) rs = ys := by
  obtain ⟨s',_,_,_,_,other,_,proof,_⟩ := cert.model
  have slots : [s'] = [slot] := (congrArg DSL.Contract.scalars other.2.2.2).symm.trans
    (congrArg DSL.Contract.scalars shape.2.2.2)
  obtain rfl := (List.cons.inj slots).1
  exact proof.funded shape total valid budget rep words run

end FormalEVM.Proof.Cell
