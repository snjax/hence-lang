import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.Proof.Account.Proxy
open World World.Execution
set_option maxRecDepth 6000

/-- A delegated call keeps CALLER and its static flag. Its gas grant is
    established by the parent's EIP-150 transition. -/
def Response (c : DSL.Contract) (slot : String) (bound : Nat)
    (s : EVM.Storage.State) (z : DSL.State) (f : Frame) (gas : Nat)
    (r : EVM.Storage.Outcome) : Prop :=
  ((¬ Surface.Single c (Pure.input f)) ∧ ∃ cost, r = refused s cost gas) ∨
  ∃ m o next, Surface.Decodes c m (Pure.input f) ∧
    c.admits m.name
      {args := Surface.args m (Pure.input f), sender := f.sender.val, read := z, static := f.readOnly}
      [] o next ∧ o.trace = [] ∧ Observes slot f.sender.val s o next gas bound r

variable {c : DSL.Contract} {slot v u : String} {rt init : Bytes} {prices : Prices}
    {b paid cost bound gas : Nat} {e : DSL.Expr} {g : Bool} {s : EVM.Storage.State}
    {f : Frame} {z : DSL.State} {r : EVM.Storage.Outcome}

theorem response (pack : Package prices c init rt b paid cost)
    (shape : DSL.Account.Shape c slot v u e g) (j : State) (f : Frame)
    (rep : Represents slot s z) (gas : Nat) :
    Response c slot (22113+prices.updateCost+cost) s z f gas
      (EVM.Storage.run rt (Pure.input f) (context j f) gas s) := by
  by_cases ok : Surface.Single c (Pure.input f)
  · obtain ⟨m,dec,_⟩ := ok
    obtain ⟨o,t,unique,trace,halt⟩ :=
      (pack.proofs shape).2 _ (context j f) gas _ _ _ f.sender.isLt rep dec
    exact .inr ⟨m,o,t,dec,(unique o t).mpr ⟨rfl,rfl⟩,trace,halt⟩
  · obtain ⟨_,_,_,_,_,other,diff,_,actual,_⟩ := pack.model
    exact .inl ⟨ok,actual.rejects other diff _ _ gas s ok⟩

/-- The two implementations never return a dynamic or oversized result. -/
inductive Bounded : EVM.Result → Prop where
  | exception : Bounded .exception
  | revert {left} : Bounded (.done true [] left)
  | success {left data} (small : List.length data ≤ 32) : Bounded (.done false data left)

theorem Response.bounded (h : Response c slot bound s z f gas r) : Bounded r.1 := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,_,body⟩
  · unfold refused
    split
    · exact .exception
    · exact .revert
  cases halt : r.1 with
  | unsupported => rw [halt] at body; exact False.elim body
  | exception => exact .exception
  | done rev bs left =>
    rw [halt] at body
    cases rev
    · obtain ⟨_,_,_,rfl⟩ := body
      exact .success (by simp)
    · obtain ⟨_,rfl,_⟩ := body
      exact .revert

def Succeeded (c : DSL.Contract) (z : DSL.State) (f : Frame) (data : Bytes)
    (t : DSL.State) : Prop :=
  ∃ m o n, Surface.Decodes c m (Pure.input f) ∧
    c.admits m.name
      {args := Surface.args m (Pure.input f), sender := f.sender.val, read := z, static := f.readOnly}
      [] o t ∧ o.trace = [] ∧ o.result = .success n ∧ data = EVM.write 32 n

theorem Response.success {data left} (h : Response c slot bound s z f gas r)
    (ok : r.1 = .done false data left) :
    (∀ k, k ≠ f.sender.val → r.2.current k = s.current k) ∧
    ∃ t, Represents slot r.2 t ∧ Succeeded c z f data t := by
  rcases h with ⟨_,_,rfl⟩|⟨m,o,t,dec,adm,trace,other,body⟩
  · unfold refused at ok
    split at ok <;> simp at ok
  rw [ok] at body
  obtain ⟨rep,n,res,bytes⟩ := body
  exact ⟨other,t,rep,m,o,n,dec,adm,trace,res,bytes⟩

theorem Succeeded.committed {data : Bytes} {t : DSL.State}
    (h : Succeeded c z f data t) (shape : DSL.Account.Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    {a : Outcome} (ok : a.exit = .returned data) :
    DSL.Account.Committed c u z (Account.accepted u f a) t := by
  obtain ⟨m,o,n,dec,adm,trace,res,bytes⟩ := h
  obtain ⟨mem,_,_,sel,_⟩ := dec
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · have same := DSL.Account.classify shape adm (.inl shape.2.1)
    simp only [DSL.Account.getter,DSL.Signature.canonical,String.append_assoc] at sel
    change EVM.read 4 f.data = EVM.methodID (v ++ "(address)") at sel
    rw [Account.accepted,ite_eq_right (fun h => diff (sel.symm.trans h.2)),same]
    exact .nil
  · simp only [DSL.Account.setter,DSL.Signature.canonical,String.append_assoc] at sel
    change EVM.read 4 f.data = EVM.methodID (u ++ "(uint256)") at sel
    rw [Account.accepted,ite_eq_left ⟨by rw [ok]; rfl,sel⟩]
    exact DSL.Account.Committed.write (ys := []) .nil (EVM.read_lt 32 _) adm res

end FormalEVM.Proof.Account.Proxy
