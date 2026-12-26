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

/-! ### The results of a method have the declared types -/

namespace Spec
variable {p : Core.Spec} {c : Ctx}

/-- Every end of the flow returns values of these types. -/
def Flow.Typed (outs : List Slot) : Flow → Prop
  | .done r => accepts outs r.values = true
  | .fail _ | .stuck => True
  | .call _ _ k => ∀ s a, (k s a).Typed outs

private theorem finish_typed {first : Bool} {outs : List Slot} {vs : List Nat} {f : Frame} :
    (finish p first outs vs f).Typed outs := by
  unfold finish
  split
  · trivial
  next ok => split <;> first | trivial | exact Classical.not_not.mp ok

private theorem step_typed {outs : List Slot} {first : Bool} {f : Frame} {next : Frame → Flow} (st : Step)
    (ok : ∀ g, (next g).Typed outs) : (st.run p first c f next).Typed outs := by
  cases st <;> unfold Step.run <;> dsimp only
  all_goals
    repeat' first
      | trivial
      | exact ok _
      | (intro s a; dsimp only)
      | split

private theorem body_typed {outs : List Slot} {first : Bool} (body : Body) : ∀ {f : Frame}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs g, (back vs g).Typed outs) →
    (∀ g, (next g).Typed outs) → (body.run p first c f back next).Typed outs := by
  induction body with
  | stop => intro f back next _ hn; exact hn _
  | ret es => intro f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih => intro f back next hb hn; rw [Body.run]; exact step_typed st fun g => ih hb hn
  | branch _ test yes no rest iy ino ir =>
    intro f back next hb hn
    rw [Body.run]
    split
    · trivial
    · exact ino hb fun g => ir hb hn
    · exact iy hb fun g => ir hb hn
  | inline _ _ _ args body rest ib ir =>
    intro f back next hb hn
    rw [Body.run]
    split
    · trivial
    · exact ib (fun vs g => ir hb hn) fun g => ir hb hn

theorem Flow.Typed.after {outs : List Slot} {g : Flow} {xs : List Exchange} : ∀ {f : Flow}, f.Typed outs →
    f.after xs = some g → g.Typed outs := by
  induction xs with
  | nil => intro f h e; cases f <;> cases e <;> exact h
  | cons x xs ih =>
    intro f h e
    cases f with
    | call q w k =>
      rw [Flow.after] at e
      split at e
      · exact ih (h _ _) e
      · contradiction
    | done | fail | stuck => cases e

/-- A method returns values of its result types. -/
theorem enter_typed {s : State} {sig : String} {args : List Nat} {m : Method}
    (found : p.methods.find? (·.canonical == sig) = some m) : (p.enter s c (.method sig args)).Typed m.outputs := by
  unfold Spec.enter
  dsimp only
  rw [found]
  dsimp only
  unfold Method.flow
  split
  · trivial
  split
  · trivial
  exact body_typed m.body (fun _ _ => finish_typed) fun _ => finish_typed

end Spec

/-! ### An answer of a certified contract -/

variable {P : Package} [H : Hash] {asked : List Bytes} {j : State} {f : Frame} {φ ψ : Phase} {vs : List Talk} {a : Outcome}

/-- A successful entry into a method returns an answer of the specification, whatever phase it found. -/
theorem Package.Acts.answers (h : P.Acts asked j f φ vs a ψ) (at_ : P.At asked (prior f.owner j f) φ)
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
private theorem encoded_length {ss : List Spec.Slot} {vs : List Nat} (len : ss.length = vs.length) :
    ((ss.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) (Wire.word s.wire v)).length =
      32 * (ss.map fun s => Wire.words s.wire).sum := by
  induction ss generalizing vs with
  | nil => rfl
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      rw [List.zip_cons_cons,List.flatMap_cons,List.length_append,EVM.write_length,ih (Nat.succ.inj len),
        List.map_cons,List.sum_cons,Nat.mul_add]

omit H in
/-- The words of these values, and what they are read as. -/
private theorem encode_back {ss : List Spec.Slot} {vs : List Nat} (ok : plain ss = true)
    (typed : Spec.accepts ss vs = true) : (encode ss vs).length = 32 * words ss ∧
      values (Spec.flat ss) (split 32 (words ss) (encode ss vs)) = vs := by
  unfold plain at ok
  rw [Bool.and_eq_true] at ok
  unfold Spec.accepts at typed
  rw [Bool.and_eq_true,beq_iff_eq] at typed
  have same := encode_static ok.1 vs
  have back := values_encoded (Spec.flat ss) vs [] (List.all_eq_true.mp ok.2) typed.1 typed.2
  rw [List.append_nil,← same] at back
  exact ⟨by rw [same]; exact encoded_length typed.1,back⟩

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
  rw [lies_static static,received_static static,ite_eq_right (by rw [List.length_append,four,size]; rintro (⟨h,_⟩ | h); omega; cases h)]
  refine congrArg (Spec.Input.method m.canonical)
    ((congrArg (trim p.decoding m.inputs) (Eq.trans (congrArg (values _) ?_) back)).trans (trim_accepts typed))
  unfold head split
  refine List.map_congr_left fun i _ => ?_
  rw [← List.drop_drop,show (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args).drop 4 = encode m.inputs args from
    by have := List.drop_left (l₁ := EVM.write 4 (EVM.methodID m.canonical)) (l₂ := encode m.inputs args); rwa [four] at this]

end Abi

/-! ### One call from both sides -/

namespace Abi

omit H in
private theorem alike_flat {as bs : List Spec.Slot} (h : alike as bs = true) :
    alike (Spec.flat as) (Spec.flat bs) = true := by
  have many (a b : Spec.Slot) (e : Slot.like a b = true) (n : Nat) {xs ys : List Spec.Slot} (r : alike xs ys = true) :
      alike (List.replicate n {a with count := none} ++ xs) (List.replicate n {b with count := none} ++ ys) = true := by
    induction n with
    | zero => exact r
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,alike,Bool.and_eq_true]
      refine ⟨?_,ih⟩
      unfold Slot.like at e ⊢
      simp only [Bool.and_eq_true] at e ⊢
      exact ⟨⟨e.1.1,beq_self_eq_true _⟩,e.2⟩
  fun_induction alike as bs with
  | case1 => rfl
  | case2 a as b bs ih =>
    rw [Bool.and_eq_true] at h
    have count : a.count = b.count := by
      have := h.1; unfold Slot.like at this; simp only [Bool.and_eq_true,beq_iff_eq] at this; exact this.1.2
    unfold Spec.flat
    rw [List.flatMap_cons,List.flatMap_cons,count]
    exact many a b h.1 _ (ih h.2)
  | case3 => cases h

omit H in
/-- Lists of single values that are alike carry, encode and decode the same. -/
private theorem alike_same {as bs : List Spec.Slot} (h : alike as bs = true) (vs ws : List Nat) :
    as.length = bs.length ∧
    ((as.zip vs).all fun (s,n) => s.accepts n) = ((bs.zip vs).all fun (s,n) => s.accepts n) ∧
    ((as.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) (Wire.word s.wire v)) =
      ((bs.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) (Wire.word s.wire v)) ∧
    (as.map fun s => Wire.words s.wire) = (bs.map fun s => Wire.words s.wire) ∧ values as ws = values bs ws := by
  fun_induction alike as bs generalizing vs ws with
  | case1 => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | case2 a as b bs ih =>
    rw [Bool.and_eq_true] at h
    obtain ⟨like,rest⟩ := h
    unfold Slot.like at like
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at like
    have words : Wire.words a.wire = Wire.words b.wire := by
      rcases like.2 with e | ⟨e,e'⟩
      · rw [e]
      · rw [e,e']; rfl
    have word (v : Nat) : Wire.word a.wire v = Wire.word b.wire v := by
      rcases like.2 with e | ⟨e,e'⟩
      · rw [e]
      · rw [e,e']; rfl
    have carries (n : Nat) : a.accepts n = b.accepts n := by
      unfold Spec.Slot.accepts
      rw [like.1.1]
      rcases like.2 with e | ⟨e,e'⟩
      · rw [e]
      · rw [e,e']; rfl
    refine ⟨congrArg (·+1) (ih rest [] []).1,?_,?_,?_,?_⟩
    · cases vs with
      | nil => rfl
      | cons v vs => simp only [List.zip_cons_cons,List.all_cons,carries,(ih rest vs []).2.1]
    · cases vs with
      | nil => rfl
      | cons v vs => simp only [List.zip_cons_cons,List.flatMap_cons,words,word,(ih rest vs []).2.2.1]
    · rw [List.map_cons,List.map_cons,words,(ih rest [] []).2.2.2.1]
    · cases ws with
      | nil => rfl
      | cons w ws =>
        have tail (ws) := (ih rest [] ws).2.2.2.2
        rcases like.2 with e | ⟨e,e'⟩
        · unfold values; rw [e]; split <;> simp only [tail]
        · unfold values; rw [e,e']; dsimp only; rw [tail]; rfl
  | case3 => cases h

omit H in
/-- The caller encodes what the callee would encode. -/
private theorem alike_encode {as bs : List Spec.Slot} (h : alike as bs = true) (ok : plain bs = true) (vs : List Nat) :
    encode as vs = encode bs vs := by
  have flat := alike_flat h
  have static_ : ∀ s ∈ Spec.flat as, Wire.static s.wire = true := by
    have there : ∀ s ∈ Spec.flat bs, fits s.wire = true := by
      unfold plain at ok
      rw [Bool.and_eq_true] at ok
      exact List.all_eq_true.mp ok.2
    generalize Spec.flat as = xs at flat
    generalize Spec.flat bs = ys at flat there
    fun_induction alike xs ys with
    | case1 => exact fun _ m => nomatch m
    | case2 a as b bs ih =>
      rw [Bool.and_eq_true] at flat
      refine List.forall_mem_cons.mpr ⟨?_,ih flat.2 fun s m => there s (List.mem_cons_of_mem _ m)⟩
      have fit := there b List.mem_cons_self
      have like := flat.1
      unfold Slot.like at like
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at like
      rcases like.2 with e | ⟨e,_⟩
      · rw [e]; revert fit; cases b.wire <;> first | exact fun _ => rfl | exact fun x => nomatch x
      · rw [e]; rfl
    | case3 => cases flat
  have both : plain bs = true := ok
  unfold plain at both
  rw [Bool.and_eq_true] at both
  rw [encode_static both.1 vs,← (alike_same flat vs []).2.2.1]
  exact layout_static fun a m => static_ _ (List.of_mem_zip m).1

omit H in
private theorem alike_accepts {as bs : List Spec.Slot} (h : alike as bs = true) (vs : List Nat) :
    Spec.accepts as vs = Spec.accepts bs vs := by
  have ⟨len,all,_⟩ := alike_same (alike_flat h) vs []
  unfold Spec.accepts
  rw [len,all]

omit H in
/-- The caller reads the values that the callee returned. -/
private theorem alike_results {as bs : List Spec.Slot} {vs : List Nat} (h : alike as bs = true) (ok : plain bs = true)
    (typed : Spec.accepts bs vs = true) : results as (encode bs vs) = some vs := by
  have ⟨size,back⟩ := encode_back ok typed
  have ⟨len,_,_,widths,_⟩ := alike_same (alike_flat h) [] []
  have words_ : words as = words bs := by unfold words; rw [widths]
  unfold results
  rw [ite_eq_right,ite_eq_right (by omega),words_,(alike_same (alike_flat h) [] _).2.2.2.2]
  · exact congrArg some back
  rintro ⟨empty,wire,one⟩
  -- one acknowledgement takes one word, so there is an answer
  have : words as = 1 := by
    clear h size back len widths words_ empty
    rcases as with _ | ⟨s,_ | ⟨u,rest⟩⟩
    · cases wire
    · have wire : s.wire = .ack := (List.cons.inj wire).1
      unfold Spec.flat at one
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_replicate] at one
      unfold words Spec.flat
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,one,List.replicate_succ,List.replicate_zero,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wire]
      rfl
    · cases (List.cons.inj wire).2
  have := congrArg List.length empty
  rw [size,List.length_nil] at this
  omega

end Abi

/-- The frame that a request enters: the account it names, with its calldata. A request never
    asks for a delegation. -/
theorem asked_dial {p : Process} {t : Call} {e : Event} {k : Kind} {to : Nat} {bs : Bytes}
    (go : dial p = .entered t) (asks : (Talk.mk p e).asks = some (k,to,bs)) (plain : k ≠ .delegateCall) :
    t.child.owner.val = to ∧ t.child.codeAt = t.child.owner ∧ t.child.data = bs := by
  unfold Talk.asks image at asks
  unfold dial at go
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

theorem asked_frame {p : Process} {t : Call} {e : Event} {k : Kind} {to : Nat} {bs : Bytes}
    (act : step p = .enter t) (asks : (Talk.mk p e).asks = some (k,to,bs)) (plain : k ≠ .delegateCall) :
    t.child.owner.val = to ∧ t.child.codeAt = t.child.owner ∧ t.child.data = bs :=
  asked_dial (begin_entered (entered_step act)).1 asks plain

/-- What the package `D` proves about one call of a method that it offers: the call fails, or its
    results are an answer of the specification of `D` to these arguments. -/
theorem Package.Acts.replies {D : Package} {p : Process} {t : Call} {b : Outcome} {to value : Nat}
    {sig : Spec.Signature} {args : List Nat} {trust : Spec.Trust} (act : step p = .enter t)
    (sends : (Talk.mk p (.called t b)).asks = Abi.sent (.call to value sig args trust))
    (typed : Spec.accepts sig.inputs args = true) (offers : Abi.offers D.spec sig = true) (wire : Abi.static D.spec = true)
    (at_ : D.At asked (prior t.child.owner t.entry t.child) φ) (acts : D.Acts asked t.entry t.child φ vs b ψ) :
    ((Talk.mk p (.called t b)).reply (.call to value sig args trust)).Fails ∨ ∃ values,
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
  change (Abi.reply _ _ b.exit).Fails ∨ ∃ values, Abi.reply _ _ b.exit = _ ∧ _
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
    · exact .inl trivial
    · rw [Abi.alike_results outs plainOut typed]
      exact .inr ⟨values,congrArg Spec.Reply.returned (Abi.cuts_accepts (Abi.alike_accepts outs values ▸ typed)),name ▸ answer⟩
  | reverted | exception | refused => exact .inl trivial

/-! ### Contracts that call each other -/

namespace Open

/-- What the certificates of the callees in the group say about a call that a frame made. All contracts of the
    family had their code when it began. None of them is at an address where the machine itself answers. -/
def Spoken (G : Group) (asked : List Bytes) (r : Ours) (v : Talk) : Prop :=
  (∀ t b, v.result = .answered t b → dial v.parent = .entered t ∧ ∀ D, (t.child.owner,D) ∉ r) ∧
  ∀ t b, v.result = .called t b → LocalCreate.step v.parent = .enter t ∧
    (∀ a D, (a,D) ∈ r → D.package.Image (t.entry.ledger.code a)) ∧
    ∀ D, (t.child.owner,D) ∈ r → G t.child.owner D → ∃ φ ψ vs, D.package.At asked (prior t.child.owner t.entry t.child) φ ∧
      D.package.Acts asked t.entry t.child φ vs b ψ

theorem Spoken.less {G : Group} {r s : Ours} {v : Talk} (h : Spoken G asked s v) (sub : ∀ x ∈ r, x ∈ s) :
    Spoken G asked r v := ⟨fun t b e => ⟨(h.1 t b e).1,fun D m => (h.1 t b e).2 D (sub _ m)⟩,fun t b e =>
  have ⟨act,codes,says⟩ := h.2 t b e
  ⟨act,fun a D m => codes a D (sub _ m),fun D m => says D (sub _ m)⟩⟩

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
  | @call q w k v vs here rest passed ih over =>
    refine .call (fun sends => ?_) (fun sends s back => ih sends s back fun u m => spoken u (List.mem_cons_of_mem _ m))
      fun idle => over idle fun u m => spoken u (List.mem_cons_of_mem _ m)
    have placed := here sends
    clear passed over ih rest here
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
        have ⟨act,_,says⟩ := (spoken _ List.mem_cons_self).2 t b rfl
        have go := top_enter act
        have sends : (Talk.mk parent (.called t b)).asks = Abi.sent (.call to value sig args (.certified n)) := sends
        have ⟨owner,_,_⟩ := asked_frame go (k := if sig.view then .staticCall else .call value) sends (by split <;> nofun)
        have : a = t.child.owner := Fin.ext (same.trans owner.symm)
        subst this
        obtain ⟨φ,ψ,ws,at_,acts⟩ := says D mem inside
        rcases acts.replies go sends typed offers (wire D (ours _ D mem)) at_ with e | ⟨us,e,answer⟩
        · rw [reply] at e; cases e
        · rw [e] at reply; cases reply; exact answer
      | answered t b =>
        exfalso
        obtain ⟨go,apart⟩ := (spoken _ List.mem_cons_self).1 t b rfl
        have sends : (Talk.mk parent (.answered t b)).asks = Abi.sent (.call to value sig args (.certified n)) := sends
        have ⟨owner,_,_⟩ := asked_dial go (k := if sig.view then .staticCall else .call value) sends (by split <;> nofun)
        have : a = t.child.owner := Fin.ext (same.trans owner.symm)
        exact apart D (this ▸ mem)
    · next reply =>
      rw [reply] at placed
      exact placed
    · trivial

end Open

end Hence.Core
