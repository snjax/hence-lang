import FormalEVM.Proof.OracleProperties

namespace FormalEVM.Proof.OracleClient
open World World.Execution LibraryClient DSL.Forward
set_option maxHeartbeats 420000
set_option maxRecDepth 7000

variable {s : Spec} {a : Address} {j : State} {f : Frame} {lib : DSL.Contract}
  {init rt : Bytes} {base total : Nat} {early unknown : EVM.Input → Nat}
  {rs : List LibraryABI.Row} {r : LibraryABI.Row}

private theorem word (bs : Bytes) (n : Nat) (len : bs.length = 32)
    (read : EVM.read 32 bs = n) (fit : DSL.Ty.uint.fits n = true) :
    decode (.returned bs) = .returned n := by
  have full : bs.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (by intro h; simp [h] at len)
  simp [decode,Wire.decode,Wire.Decoded.reply,len,read,fit,full]

private theorem decoded (n : Nat) (fit : DSL.Ty.uint.fits n = true) :
    decode (.returned (EVM.write 32 n)) = .returned n :=
  word _ _ (EVM.write_length 32 n)
    ((EVM.read_write 32 n).trans (Nat.mod_eq_of_lt (of_decide_eq_true fit))) fit

private theorem computed (row : LibraryABI.Entry lib rs r)
    (agrees : s.promise = some r.method.result) (i : EVM.Input) (st : State) (gas : Nat) :
    s.behavior (x i) (y i)
      (decode (Pure.expected (O := Observation) (LibraryABI.charge r i) st gas).exit) := by
  cases resultEq : output r.method i with
  | none =>
    simp [LibraryABI.charge,resultEq,Pure.expected]
    split <;> simp [Spec.behavior,decode,Wire.decode,Wire.Decoded.reply]
  | some n =>
    have eval : r.method.result.eval {args := [x i,y i]} = some n ∧ DSL.Ty.uint.fits n = true := by
      unfold output DSL.Method.outputValue DSL.Expr.output at resultEq
      rw [row.ret] at resultEq
      cases he : r.method.result.eval {args := [x i,y i]} with
      | none => simp [he] at resultEq
      | some value =>
        cases fit : DSL.Ty.uint.fits value <;> simp [he,fit] at resultEq
        exact ⟨congrArg some resultEq,resultEq ▸ fit⟩
    simp only [LibraryABI.charge,resultEq,Pure.expected]
    split
    · simp [Spec.behavior,decode,Wire.decode,Wire.Decoded.reply]
    · simp [decoded n eval.2,Spec.behavior,agrees,eval.1]

private theorem entered (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (member : r ∈ rs) (named : r.method.name = s.method)
    (remoteCode : j.ledger.code a = rt) (ordinary : Calls.precompile a = false)
    (hit : accepts (selector s) (Pure.input f)) :
    let t := remote a j f
    run t.entry t.child =
      some (Pure.expected (LibraryABI.charge r (Pure.input t.child)) t.entry t.child.gas) := by
  have row := cert.checked r member
  have id : selector s = r.id := by
    rw [← row.selectorID]
    simp [selector,DSL.Signature.canonical,Spec.signature,row.args,named]
  let t := remote a j f
  have cut : (Pure.input t.child).data = f.data.take 68 := by
    change EVM.slice f.data 0 68 = _
    rw [EVM.sliceTaken (show 0 + 68 ≤ f.data.length from hit.1.2),List.drop_zero]
  have valid : LibraryABI.allowed (Pure.input t.child) := by
    refine ⟨rfl,?_⟩
    rw [cut,List.length_take,Nat.min_eq_left (show 68 ≤ f.data.length from hit.1.2)]
    exact Nat.le_refl _
  have bill : LibraryABI.invoice rs early unknown (Pure.input t.child) =
      LibraryABI.charge r (Pure.input t.child) := by
    rw [LibraryABI.invoice,ite_eq_left valid,cut,readTake (by decide : 4 ≤ 68)]
    rw [show EVM.read 4 f.data = r.id from hit.2.trans id,row.identified]
  dsimp only
  exact (cert.installed t.entry t.child ordinary remoteCode).trans (by rw [bill])

/-- A verified library proves the previously optional promise for all inputs.
    No assumption or totality obligation about a remote implementation remains. -/
theorem linked (valid : (s.contract a.val).valid = true)
    (ordinary : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = guardedRuntime (selector s) a)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (member : r ∈ rs) (named : r.method.name = s.method) (agrees : s.promise = some r.method.result)
    (remoteCode : j.ledger.code a = rt) (native : Calls.precompile a = false) :
    ∃ out, run j f = some out ∧ Refines s a j f out := by
  apply checked valid ordinary loaded
  · rintro st g ⟨h,rfl,rfl⟩
    exact ⟨_,rfl,entered cert member named remoteCode native h.1⟩
  · rw [Spec.dependency,agrees]
    change Covers _ _ (policy s)
    rintro st g b ⟨h,rfl,rfl⟩ ⟨_,ran⟩
    have actual := entered cert member named remoteCode native h.1
    have eq := Option.some.inj (ran.symm.trans actual)
    subst b
    exact computed (cert.checked r member) agrees _ _ _

end FormalEVM.Proof.OracleClient
