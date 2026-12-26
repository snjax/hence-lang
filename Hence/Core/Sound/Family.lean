import Hence.Core.Sound.Open
import Hence.Core.Sound.Says
import Hence.Core.Exec.Build

/-! What the certificate of one contract says about its answers to another one.

A caller that knows the package of its callee may use more than the interface:
every answer is one that the specification of the callee gives in some valid
state. This is read off the certificate of the callee, so it is no assumption. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### An answer of a certified contract -/

variable {P : Package} [H : Hash] {asked : List Bytes} {j : State} {f : Frame} {φ ψ : Phase} {vs : List Talk} {a : Outcome}

/-- A successful entry into a method returns an answer of the specification, whatever phase it found. -/
theorem Package.Acts.answers (h : P.Acts asked j f φ vs a ψ) (at_ : P.At asked (account f.owner j) φ)
    {sig : String} {args : List Nat} (asks : Abi.input P.spec f.data = .method sig args)
    {bs : Bytes} (exit : a.exit = .returned bs) :
    ∃ m values, P.spec.methods.find? (·.canonical == sig) = some m ∧ P.spec.Answers sig args values ∧
      Spec.accepts m.outputs values = true ∧ bs = Abi.encode m.outputs values := by
  cases h with
  | short _ e | static _ _ e | unhelped _ _ e => rw [e] at exit; cases exit
  | failed _ _ _ _ _ e => exact absurd (e.symm.trans exit) Abi.exit_returned
  | done r walk e =>
    rw [e] at exit
    cases exit
    rw [asks] at walk ⊢
    -- the flow is an ordinary entry in a valid state
    have ⟨s,valid,walk⟩ : ∃ s, Spec.Valid P.spec s ∧
        P.Walk asked f.owner (blockTime j) φ (P.spec.enter s (ctx j f) (.method sig args)) (P.foreign vs) (.done r) := by
      match φ, at_.phase, walk with
      | .idle s, ⟨_,_,valid⟩, walk => exact ⟨s,valid,walk⟩
      | .busy none, _, walk => exact absurd (walk.failed rfl) nofun
      | .busy (some w), ⟨_,_,_,valid⟩, walk =>
        refine ⟨w.state,valid,?_⟩
        unfold Package.flow Package.turn Spec.reenter at walk
        dsimp only at walk
        split at walk
        · exact walk
        · exact absurd (walk.failed rfl) nofun
    obtain ⟨xs,done⟩ := walk.after
    cases found : P.spec.methods.find? (·.canonical == sig) with
    | none =>
      have : P.spec.enter s (ctx j f) (.method sig args) = .fail .empty := by unfold Spec.enter; dsimp only; rw [found]
      rw [this] at walk
      exact absurd (walk.failed rfl) nofun
    | some m =>
      refine ⟨m,r.values,rfl,⟨s,_,xs,r,valid,⟨_,done,rfl⟩,rfl⟩,(Spec.enter_typed found).after done,?_⟩
      unfold Abi.outputs
      dsimp only
      rw [found]; rfl

/-! ### The same values on the side of the caller -/

namespace Abi

/- A selector is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.methodID

omit H in
/-- The caller decodes exactly the values that the callee returned, if both know the same types. -/
theorem results_encode {outs : List Spec.Slot} {vs : List Nat} (ok : plain outs = true)
    (typed : Spec.accepts outs vs = true) (some_ : outs.map (·.wire) ≠ [.ack]) :
    results outs (encode outs vs) = some vs := by
  have ⟨size,back⟩ := encode_back ok typed
  unfold results
  rw [ite_eq_right fun h => some_ h.2.1,ite_eq_right (by omega)]
  exact congrArg some back

omit H in
/-- The callee reads the method and the arguments that the caller asked for. -/
theorem input_encode {p : Core.Spec} {m : Spec.Method} {args : List Nat} (mem : m ∈ p.methods)
    (apart : (p.methods.map fun m => EVM.methodID m.canonical).Nodup) (ok : plain m.inputs = true)
    (typed : Spec.accepts m.inputs args = true) :
    input p (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args) = .method m.canonical args := by
  have ⟨size,back⟩ := encode_back ok typed
  have four := EVM.write_length 4 (EVM.methodID m.canonical)
  have sel : EVM.read 4 (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args) = EVM.methodID m.canonical := by
    rw [read_front]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (EVM.methodID_lt _) (show (2:Nat)^32 = 256^4 by decide))
  have found : p.methods.find? (fun x => EVM.methodID x.canonical = EVM.methodID m.canonical) = some m := by
    generalize p.methods = ms at mem apart
    induction ms with
    | nil => cases mem
    | cons x xs ih =>
      rw [List.map_cons,List.nodup_cons] at apart
      by_cases e : EVM.methodID x.canonical = EVM.methodID m.canonical
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact List.find?_cons_of_pos (by simp)
        · exact absurd (e ▸ List.mem_map_of_mem mem) apart.1
      · rw [List.find?_cons_of_neg (by simpa using e)]
        rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd rfl e
        · exact ih mem apart.2
  unfold input
  rw [ite_eq_right (fun e => by
    have := congrArg List.length e
    rw [List.length_append,four,List.length_nil] at this; omega)]
  unfold target
  rw [ite_eq_right (by rw [List.length_append,four]; omega),sel,found]
  dsimp only
  have static : m.inputs.all Slot.static = true := by
    unfold plain at ok; rw [Bool.and_eq_true] at ok; exact ok.1
  rw [lies_static static,received_static static,ite_eq_right (by rw [List.length_append,four,size]; rintro (h | h); omega; cases h)]
  refine congrArg (Spec.Input.method m.canonical) (Eq.trans (congrArg (values _) ?_) back)
  unfold head split
  refine List.map_congr_left fun i _ => ?_
  rw [← List.drop_drop,show (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args).drop 4 = encode m.inputs args from
    by have := List.drop_left (l₁ := EVM.write 4 (EVM.methodID m.canonical)) (l₂ := encode m.inputs args); rwa [four] at this]

end Abi

/-! ### One call from both sides -/

namespace Abi

end Abi

/-- The frame that a request enters: the account it names, with its calldata. A request never
    asks for a delegation. -/
theorem asked_frame {p : Process} {t : Call} {e : Event} {k : Kind} {to : Nat} {bs : Bytes}
    (act : step p = .enter t) (asks : (Talk.mk p e).asks = some (k,to,bs)) (plain : k ≠ .delegateCall) :
    t.child.owner.val = to ∧ t.child.codeAt = t.child.owner ∧ t.child.data = bs := by
  have go := entered_step act
  unfold Talk.asks image at asks
  unfold beginCall at go
  dsimp only at asks go
  split at go <;> try contradiction
  next msg parsed =>
  rw [parsed] at asks
  dsimp only at asks
  cases asks
  simp only [invoke] at go
  split at go <;> try contradiction
  split at go <;> try contradiction
  next child routed =>
  split at go <;> try contradiction
  cases go
  dsimp only
  unfold Frame.child at routed
  split at routed
  · split at routed <;> cases routed; exact ⟨rfl,rfl,rfl⟩
  · cases routed; exact ⟨rfl,rfl,rfl⟩
  · next e => exact absurd e plain

/-- What the package `D` proves about one call of a method that it offers: the call fails, or its
    results are an answer of the specification of `D` to these arguments. -/
theorem Package.Acts.replies {D : Package} {p : Process} {t : Call} {b : Outcome} {to value : Nat}
    {sig : Spec.Signature} {args : List Nat} {trust : Spec.Trust} (act : step p = .enter t)
    (sends : (Talk.mk p (.called t b)).asks = Abi.sent (.call to value sig args trust))
    (typed : Spec.accepts sig.inputs args = true) (offers : Abi.offers D.spec sig = true) (wire : Abi.static D.spec = true)
    (at_ : D.At asked (account t.child.owner t.entry) φ) (acts : D.Acts asked t.entry t.child φ vs b ψ) :
    (Talk.mk p (.called t b)).reply (.call to value sig args trust) = .failed ∨ ∃ values,
      (Talk.mk p (.called t b)).reply (.call to value sig args trust) = .returned values ∧
        D.spec.Answers sig.canonical args values := by
  obtain ⟨m,mem,fits⟩ := List.any_eq_true.mp offers
  simp only [Bool.and_eq_true,beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨⟨name,_⟩,ins⟩,outs⟩,plainIn⟩,plainOut⟩ := fits
  have apart : (D.spec.methods.map fun m => EVM.methodID m.canonical).Nodup := by
    unfold Abi.static at wire
    simp only [Bool.and_eq_true] at wire
    exact of_decide_eq_true wire.1.2
  have ⟨_,_,data⟩ := asked_frame act (k := if sig.view then .staticCall else .call value) sends (by split <;> nofun)
  have asks : Abi.input D.spec t.child.data = .method m.canonical args := by
    rw [data,← name,Abi.alike_encode ins plainIn]
    exact Abi.input_encode mem apart plainIn (Abi.alike_accepts ins args ▸ typed)
  change Abi.reply _ _ b.exit = _ ∨ ∃ values, Abi.reply _ _ b.exit = _ ∧ _
  cases exit : b.exit with
  | returned bs =>
    obtain ⟨n,values,found,answer,typed,rfl⟩ := acts.answers at_ asks exit
    -- the names of all methods differ
    have same : n = m := by
      have names : (D.spec.methods.map (·.canonical)).Nodup := by
        unfold Abi.static at wire
        simp only [Bool.and_eq_true] at wire
        exact of_decide_eq_true wire.2
      have hit : n.canonical = m.canonical := by simpa using List.find?_some found
      have there := List.mem_of_find?_eq_some found
      generalize D.spec.methods = ms at names there mem
      induction ms with
      | nil => cases mem
      | cons x xs ih =>
        rw [List.map_cons,List.nodup_cons] at names
        rcases List.mem_cons.mp there with e | low <;> rcases List.mem_cons.mp mem with e' | low'
        · exact e.trans e'.symm
        · exact absurd (e ▸ hit ▸ List.mem_map_of_mem low') names.1
        · exact absurd (e' ▸ hit ▸ List.mem_map_of_mem low) names.1
        · exact ih names.2 low low'
    subst same
    unfold Abi.reply
    dsimp only
    split
    · exact .inl rfl
    · rw [Abi.alike_results outs plainOut typed]
      exact .inr ⟨values,rfl,name ▸ answer⟩
  | reverted | exception | refused => exact .inl rfl

/-! ### Contracts that call each other -/

namespace Open

/-- What the certificates of the callees in the group say about a call that a frame made. All contracts of the
    family had their code when it began. -/
def Spoken (G : Group) (asked : List Bytes) (r : Ours) (v : Talk) : Prop :=
  ∀ t b, v.result = .called t b → LocalCreate.step v.parent = .enter t ∧
    (∀ a D, (a,D) ∈ r → t.entry.ledger.code a = D.package.runtime) ∧
    ∀ D, (t.child.owner,D) ∈ r → G t.child.owner D → ∃ φ ψ vs, D.package.At asked (account t.child.owner t.entry) φ ∧
      D.package.Acts asked t.entry t.child φ vs b ψ

theorem Spoken.less {G : Group} {r s : Ours} {v : Talk} (h : Spoken G asked s v) (sub : ∀ x ∈ r, x ∈ s) :
    Spoken G asked r v := fun t b e =>
  have ⟨act,codes,says⟩ := h t b e
  ⟨act,fun a D m => codes a D (sub _ m),fun D m => says D (sub _ m)⟩

omit H in
/-- The specifications that `P` names are those of the packages in the family. -/
theorem linked {P : Package} {cs : List Child} (names : (cs.map (·.name)).Nodup)
    (peers : ∀ x ∈ P.peers, ∃ D ∈ cs, D.name = x.1 ∧ D.package.spec = x.2) {n : String} {p : Core.Spec}
    (look : P.peers.lookup n = some p) {D : Child} (mem : D ∈ cs) (name : D.name = n) : D.package.spec = p := by
  have there : (n,p) ∈ P.peers := by
    revert look
    induction P.peers with
    | nil => nofun
    | cons x xs ih =>
      intro look
      rw [List.lookup_cons] at look
      split at look
      next same => cases look; rw [eq_of_beq same]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih look)
  obtain ⟨E,known,same,spec⟩ := peers _ there
  have one : E = D := by
    have pair : ∀ {l : List Child}, (l.map (·.name)).Nodup → E ∈ l → D ∈ l → E.name = D.name → E = D := by
      intro l
      induction l with
      | nil => nofun
      | cons x xs ih =>
        intro nodup e d eq
        rw [List.map_cons,List.nodup_cons] at nodup
        rcases List.mem_cons.mp e with one | e' <;> rcases List.mem_cons.mp d with two | d'
        · exact one.trans two.symm
        · exact (nodup.1 (List.mem_map.mpr ⟨D,d',eq.symm.trans (congrArg _ one)⟩)).elim
        · exact (nodup.1 (List.mem_map.mpr ⟨E,e',eq.trans (congrArg _ two)⟩)).elim
        · exact ih nodup.2 e' d' eq
    exact pair names known mem (same.trans name.symm)
  exact one ▸ spec

/-- Calls to contracts of the group get answers that their specifications give. -/
theorem honest_of_bound {me : Address} {P : Package} {cs : List Child} {G : Group} {r : Ours} (names : (cs.map (·.name)).Nodup)
    (peers : ∀ x ∈ P.peers, ∃ D ∈ cs, D.name = x.1 ∧ D.package.spec = x.2)
    (wire : ∀ D ∈ cs, Abi.static D.package.spec = true) (ours : ∀ a D, (a,D) ∈ r → D ∈ cs)
    {vs : List Talk} {f : Spec.Flow} (spoken : ∀ v ∈ vs, Spoken G asked r v) (h : P.Honest asked me (P.bound G r) f vs) :
    P.Honest asked me P.says f vs := by
  induction h with
  | nil f => exact .nil f
  | over ends => exact .over ends
  | @call q w k v vs here rest ih =>
    refine .call (fun sends => ?_) fun sends s back => ih sends s back fun u m => spoken u (List.mem_cons_of_mem _ m)
    have placed := here sends
    unfold Package.says
    split
    · next to value sig args n values reply =>
      intro p look offers typed
      obtain ⟨a,D,same,mem,inside,name⟩ := placed p look
      have spec := linked names peers look (ours a D mem) name
      subst spec
      obtain ⟨parent,result⟩ := v
      cases result with
      | refused => cases reply
      | created => cases reply
      | called t b =>
        have ⟨act,_,says⟩ := spoken _ List.mem_cons_self t b rfl
        have go := top_enter act
        have sends : (Talk.mk parent (.called t b)).asks = Abi.sent (.call to value sig args (.certified n)) := sends
        have ⟨owner,_,_⟩ := asked_frame go (k := if sig.view then .staticCall else .call value) sends (by split <;> nofun)
        have : a = t.child.owner := Fin.ext (same.trans owner.symm)
        subst this
        obtain ⟨φ,ψ,ws,at_,acts⟩ := says D mem inside
        rcases acts.replies go sends typed offers (wire D (ours _ D mem)) at_ with e | ⟨us,e,answer⟩
        · rw [e] at reply; cases reply
        · rw [e] at reply; cases reply; exact answer
    · next reply =>
      rw [reply] at placed
      exact placed
    · trivial

end Open

end Hence.Core
