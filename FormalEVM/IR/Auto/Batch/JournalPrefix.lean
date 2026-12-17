import FormalEVM.IR.Auto.Batch.JournalExtension

/-! Automatically follow one provider model across a whole mixed journal,
    including dynamic entry points. The prefix is computed from requests.
    Key separation, failure and supported execution are outputs of the check. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run Token.Cell.key Token.Cell.slot

variable {scope : Type} {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource scope} {accepts : ExceptionSet}
  {init rt : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}

def PrefixHistory (dep : Option Deployment) (token : Address) (catalog : Catalogs)
    (initial : DSL.State) (p : Dynamic.TextSource scope) (accepts : ExceptionSet)
    (rejection : Rejects catalog accepts) : Prop :=
  ∃ a, dep = some a ∧ ∀ xs, direct a xs = true →
    let (qs,k) := inspect a.entry xs
    complete a (xs.take qs.length) = true ∧ driveJournal a.entry (xs.take qs.length) = some (qs,k) ∧
    let keys := Leaf.Ledger.collect token (visits qs)
    if Leaf.Ledger.separated keys then
      ∃ d : Leaf.Ledger.Domain, d.keys = keys ∧ (catalog d).profile.spec = p.program.runtime ∧
        let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
        ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t
    else ∃ x ∈ keys, ∃ y ∈ keys, LP.limit x.1 x.2 = LP.limit y.1 y.2 ∧ x ≠ y

theorem prefixHistory {layout : Dynamic.TextLayout} {price fee : Nat} {meter : Writer.Meter}
    (rejection : Rejects catalog accepts)
    (probe : Diagnosed (deploy ((init,rt)::peers) txs roots) token accepts p.key)
    (foreign : ForeignEntries (deploy ((init,rt)::peers) txs roots) token (Leaf.Ledger.headers catalog))
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial)
    (valid : Leaf.Ledger.validHeaders (Leaf.Ledger.headers catalog) = true)
    (entries : ∀ d, (catalog d).entries = Leaf.Ledger.headers catalog)
    (filter : ∀ d, (catalog d).permit = d.permit)
    (live : Leaf.Ledger.Domain → scope)
    (source : ∀ d, (catalog d).profile.spec = p.program.runtime)
    (repr : ∀ d a st, (catalog d).profile.repr () a st ↔ p.valid a ∧ p.rep (live d) st a)
    (cert : ∀ d, p.Complete layout (catalog d).profile.code accepts price fee meter) :
    PrefixHistory (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection := by
  obtain ⟨a,image,all⟩ := probe
  refine ⟨a,image,?_⟩
  intro xs ok
  obtain ⟨qs,k,seen,good,ran,_⟩ := all xs ok
  rw [seen]
  refine ⟨good,ran,?_⟩
  dsimp only
  split
  next sep =>
    let d : Leaf.Ledger.Domain := ⟨_,sep⟩
    have inputs := (Bool.and_eq_true_iff.mp good).1
    obtain ⟨_,_,exec,fit,self,_⟩ := automaticOfRun (providers := [token]) (books := [])
      image ran (fun i m => (direct.iff.mp inputs i m).2)
    cases Option.some.inj (exec.symm.trans ran)
    have allowed (f : Frame) (mem : f ∈ visits qs) (own : f.owner = token)
        (hit : allows (Leaf.Ledger.headers catalog) f) : (catalog d).admits f = true := by
      obtain ⟨h,row,yes⟩ := hit
      unfold Leaf.Catalog.admits
      rw [entries d,filter d]
      exact List.any_eq_true.mpr ⟨h,row,Bool.and_eq_true_iff.mpr ⟨yes,
        Leaf.Ledger.Domain.permit_of_collect (d := d) rfl (List.all_eq_true.mp valid h row) yes mem own⟩⟩
    refine ⟨d,rfl,source d,(authored (token := token) (rejection d) (live d) (repr d) (cert d)).link
      (fun _ _ => trivial) (readyPeer (start d) image) ran self ?_ ?_⟩
    · intro q m own outside
      by_cases hit : allows (Leaf.Ledger.headers catalog) q.frame
      · exact .inl (allowed _ (List.mem_flatMap.mpr ⟨q,m,.head _⟩) own hit)
      · exact .inr ⟨⟨outside,hit⟩,by rw [entries d]; exact hit⟩
    · intro q m other x reached own
      exact .inl (allowed _ (List.mem_flatMap.mpr ⟨q,m,.tail _ (List.mem_map.mpr ⟨x,reached,rfl⟩)⟩)
        own (foreign a image _ _ _ inputs fit ran q m other x reached own))
  next bad => exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

end FormalEVM.IR.Auto.Batch.JournalReplay
