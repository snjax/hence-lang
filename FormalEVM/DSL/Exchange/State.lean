import FormalEVM.DSL.Exchange
import FormalEVM.DSL.LP.State

namespace FormalEVM.DSL.Exchange

structure Metadata (s : State) : Prop where
  factory : Exchange.factory s < 2^160
  token : Exchange.token s < 2^160
  self : s (.scalar "$self") < 2^160
  name : s (.scalar "tokenName") = if Exchange.token s = 0 then 0 else LP.nameWord
  symbol : s (.scalar "tokenSymbol") = if Exchange.token s = 0 then 0 else LP.symbolWord
  decimals : s (.scalar "tokenDecimals") = if Exchange.token s = 0 then 0 else 18

structure Valid (s : State) : Prop where
  lp : LP.Valid s
  metadata : Metadata s

variable {s t : State}

private theorem metadata_iff (key : String) (n : Nat) (nz : n ≠ 0) :
    (∀ i ∈ metadata key n, i.holdsAt s) ↔ s (.scalar key) = if token s = 0 then 0 else n := by
  unfold token
  by_cases z : s (.scalar "token") = 0 <;>
    simp [metadata,Invariant.holdsAt,Expr.eval,z] <;> grind

theorem invariant_iff : contract.invariant s ↔ LP.contract.invariant s ∧ Metadata s := by
  change ((∀ f ∈ ["factory","token","$self"], Ty.address.fits (s (.scalar f)) = true) ∧
    ∀ i ∈ LP.contract.invariants ++ metadata "tokenName" LP.nameWord ++
    metadata "tokenSymbol" LP.symbolWord ++ metadata "tokenDecimals" 18, i.holdsAt s) ↔ _
  have append (l r : List Invariant) : (∀ i ∈ l ++ r, i.holdsAt s) ↔
      (∀ i ∈ l, i.holdsAt s) ∧ (∀ i ∈ r, i.holdsAt s) := by simp [or_imp,forall_and]
  rw [append,append,append,metadata_iff _ _ (by decide),metadata_iff _ _ (by decide),
    metadata_iff _ _ (by decide)]
  have lp : LP.contract.invariant s ↔ ∀ i ∈ LP.contract.invariants, i.holdsAt s := by
    simp [Contract.invariant,LP.contract]
  rw [lp]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Ty.fits,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨f,t,a⟩,⟨⟨lp,n⟩,sym⟩,d⟩
    exact ⟨lp,f,t,a,n,sym,d⟩
  · rintro ⟨lp,f,t,a,n,sym,d⟩
    exact ⟨⟨f,t,a⟩,⟨⟨lp,n⟩,sym⟩,d⟩

theorem Valid.pre (h : Valid s) : contract.invariant s :=
  invariant_iff.mpr ⟨LP.invariant_iff.mpr h.lp.issued,h.metadata⟩

theorem Valid.empty : Valid DSL.empty :=
  ⟨LP.Valid.empty,by constructor <;> simp [token,factory,DSL.empty]⟩

theorem Valid.inject (h : Valid s) {a : Ambient} (ok : a.Valid) : Valid (a.inject s) := by
  exact ⟨⟨h.lp.issued,h.lp.fits,h.lp.limits⟩,
    h.metadata.factory,h.metadata.token,ok.address,
    h.metadata.name,h.metadata.symbol,h.metadata.decimals⟩

theorem Metadata.live (h : Metadata s) (live : Exchange.token s ≠ 0) :
    s (.scalar "tokenName") = LP.nameWord ∧ s (.scalar "tokenSymbol") = LP.symbolWord ∧
      s (.scalar "tokenDecimals") = 18 := by
  simp [h.name,h.symbol,h.decimals,live]

theorem Metadata.unset (h : Metadata s) (zero : Exchange.token s = 0) :
    s (.scalar "tokenName") = 0 ∧ s (.scalar "tokenSymbol") = 0 ∧
      s (.scalar "tokenDecimals") = 0 := by
  simp [h.name,h.symbol,h.decimals,zero]

theorem Metadata.frame (h : Metadata s) (same : ∀ k, t (.scalar k) = s (.scalar k)) :
    Metadata t := by
  have ⟨f,a,i,n,sym,d⟩ := h
  unfold Exchange.token Exchange.factory at *
  constructor <;> simp only [Exchange.token,Exchange.factory,same] <;> assumption

end FormalEVM.DSL.Exchange
