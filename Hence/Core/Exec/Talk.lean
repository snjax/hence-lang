import Hence.Core.Exec.Rules
import Hence.Core.Exec.Heard

/-! Rewrite rules for calls in a specification. The answers that the code got
are put into the flow, and what remains are cases over numbers again. -/
namespace Hence.Core
open EVM

namespace Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {next : Frame → Flow}

/-- The callee answered with values of the declared types. -/
def Reply.Ok (outs : List Slot) : Reply → Prop
  | .failed => False
  | .returned rs => accepts outs rs = true

instance {outs : List Slot} : (r : Reply) → Decidable (r.Ok outs)
  | .failed => .isFalse id
  | .returned rs => inferInstanceAs (Decidable (accepts outs rs = true))

/-- A creation answered with an address. -/
def Reply.Born : Reply → Prop
  | .returned [a] => a ≠ 0 ∧ a < 2^160
  | _ => False

instance : (r : Reply) → Decidable r.Born
  | .returned [a] => inferInstanceAs (Decidable (a ≠ 0 ∧ a < 2^160))
  | .failed | .returned [] | .returned (_ :: _ :: _) => .isFalse id

def Reply.nth : Reply → Nat → Nat
  | .failed, _ => 0
  | .returned rs, i => rs.getD i 0

private theorem accepts_length {outs : List Slot} {rs : List Nat} (h : accepts outs rs = true) :
    (List.range (flat outs).length).map (Reply.returned rs).nth = rs := by
  have : (flat outs).length = rs.length := by
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h; exact h.1
  rw [this]
  refine List.ext_getElem (by simp) fun i a b => ?_
  simp only [List.getElem_map,List.getElem_range,Reply.nth]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]; rfl

/-- A call after which no method was open. The results are named one by one. -/
@[core_flow] theorem step_call (target : Expr) (sig : Signature) (es : List Expr) (value : Expr) (trust : Trust) :
    (Step.call target sig es value trust []).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.evalAll c es) (.fail .empty) fun vs =>
        given (f.eval c value) (.fail .empty) fun v =>
          if accepts sig.inputs vs then
            if v < 2^256 then
              .call (.call a v sig vs trust) none fun _ r =>
                if r.Ok sig.outputs then next (f.bind ((List.range (flat sig.outputs).length).map r.nth))
                else .fail .empty
            else .fail .empty
          else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.eval c target with
  | none => rfl
  | some a => cases f.evalAll c es with
    | none => rfl
    | some vs => cases f.eval c value with
      | none => rfl
      | some v =>
        dsimp only [given]
        by_cases hi : accepts sig.inputs vs = true
        · by_cases hv : v < 2^256
          · rw [ite_eq_right (not_not_intro ⟨hi,hv⟩),ite_eq_left rfl,ite_eq_left hi,ite_eq_left hv]
            congr 1
            funext _ r
            cases r with
            | failed => rfl
            | returned rs =>
              by_cases ho : accepts sig.outputs rs = true
              · rw [accepts_length ho]
                exact (ite_eq_left ho).trans (ite_eq_left ho).symm
              · exact (ite_eq_right ho).trans (ite_eq_right ho).symm
          · rw [ite_eq_left (fun h => hv h.2),ite_eq_left hi,ite_eq_right hv]
        · rw [ite_eq_left (fun h => hi h.1),ite_eq_right hi]

/-- The new address is the only result. A creation may fail for any reason. -/
@[core_flow] theorem step_create (name : String) (ins : List Slot) (es : List Expr) (value : Expr) :
    (Step.create name ins es value).run p first c f next =
      given (f.evalAll c es) (.fail .empty) fun vs => given (f.eval c value) (.fail .empty) fun v =>
        if accepts ins vs then
          if v < 2^256 then
            .call (.create name ins vs v) none fun _ r =>
              if r.Born then next (f.bind [r.nth 0]) else .fail .empty
          else .fail .empty
        else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.evalAll c es with
  | none => rfl
  | some vs => cases f.eval c value with
    | none => rfl
    | some v =>
      dsimp only [given]
      by_cases hi : accepts ins vs = true
      · by_cases hv : v < 2^256
        · rw [ite_eq_right (not_not_intro ⟨hi,hv⟩),ite_eq_left hi,ite_eq_left hv]
          congr 1
          funext _ r
          match r with
          | .failed | .returned [] | .returned (_ :: _ :: _) => exact (ite_eq_right id).symm
          | .returned [a] =>
            by_cases lt : a ≠ 0 ∧ a < 2^160
            · exact (ite_eq_left lt).trans (ite_eq_left (show (Reply.returned [a]).Born from lt)).symm
            · exact (ite_eq_right lt).trans (ite_eq_right (show ¬ (Reply.returned [a]).Born from lt)).symm
        · rw [ite_eq_left (fun h => hv h.2),ite_eq_left hi,ite_eq_right hv]
      · rw [ite_eq_left (fun h => hi h.1),ite_eq_right hi]

@[core_flow] theorem step_send (target value : Expr) :
    (Step.send target value).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.eval c value) (.fail .empty) fun v =>
        if v < 2^256 then .call (.send a v) none fun _ r => if r = .failed then .fail .empty else next f
        else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.eval c target with
  | none => rfl
  | some a => cases f.eval c value with
    | none => rfl
    | some v =>
      dsimp only [given]
      by_cases hv : v < 2^256
      · rw [ite_eq_right (Nat.not_le.mpr hv),ite_eq_left hv]
        congr 1
        funext _ r
        cases r with
        | failed => rfl
        | returned => rw [ite_eq_right (by nofun)]
      · rw [ite_eq_left (Nat.not_lt.mp hv),ite_eq_right hv]

end Spec

namespace Exec
open Spec

/-- What the code asked for is what the specification asks for. The name keeps
this apart from the cases of a flow. -/
def Agreed (a b : World.Kind × Nat × Bytes) : Prop := a = b

/-- What is known about an answer that the flow accepts. -/
def _root_.Hence.Core.Package.heeds (P : Package) : Request → Reply → Prop
  | .call t v sig args trust, .returned vs => accepts sig.outputs vs = true → P.says (.call t v sig args trust) (.returned vs)
  | _, _ => True

open Classical in
/-- `f`, where `fact` may be used. Since `fact` is true, `w` can be anything and is never reached. -/
noncomputable def heeding (fact : Prop) (f w : Flow) : Flow := if fact then f else w

open Classical in
/-- The flow after these answers. Every call must be the one it asks for. After an answer comes what
is known about it. -/
noncomputable def play (P : Package) (w : Flow) (s : State) : List Heard → Flow → Flow
  | [], f => f
  | x :: xs, .call q none k =>
    if x.Meets q then heeding (P.heeds q (x.reply q)) (play P w s xs (k s (x.reply q))) w else .stuck
  | _ :: _, .fail why => .fail why
  | _ :: _, _ => .stuck

variable {P : Package} {w : Flow} {s : State} {xs : List Heard} {x : Heard}

theorem heeding_yes {fact : Prop} {f : Flow} (h : fact) : heeding fact f w = f := by
  unfold heeding; rw [ite_eq_left h]
theorem heeding_true {f : Flow} : heeding True f w = f := heeding_yes trivial

theorem _root_.Hence.Core.Package.heeds_of {q : Request} {r : Reply} (h : P.says q r) : P.heeds q r := by
  unfold Package.heeds
  split
  · exact fun _ => h
  · trivial

theorem play_nil {f : Flow} : play P w s [] f = f := by unfold play; rfl

/-- The facts about the answers are true, so it does not matter what follows without them. -/
theorem play_same {f : Flow} (kept : Kept P.says f xs) (w' : Flow) : play P w s xs f = play P w' s xs f := by
  induction xs generalizing f with
  | nil => rw [play_nil,play_nil]
  | cons x xs ih =>
    match f with
    | .call q none k =>
      rw [play,play]
      by_cases sends : x.Meets q
      · have ⟨here,rest⟩ := kept sends
        rw [ite_eq_left sends,ite_eq_left sends,heeding_yes (Package.heeds_of here),heeding_yes (Package.heeds_of here)]
        exact ih (rest s)
      · rw [ite_eq_right sends,ite_eq_right sends]
    | .call _ (some _) _ | .done _ | .stuck | .fail _ => unfold play; rfl

theorem play_done {f : Flow} {r : Outcome} (kept : Kept P.says f xs) (h : play P w s xs f = .done r) :
    Follows f xs (.done r) := by
  induction xs generalizing f with
  | nil => rw [play_nil] at h; rw [h]; exact .nil _
  | cons x xs ih =>
    unfold play at h
    split at h
    · next e => cases e
    · next e =>
      cases e
      split at h
      · next sends =>
        have ⟨here,rest⟩ := kept sends
        rw [heeding_yes (Package.heeds_of here)] at h
        exact .call s sends (ih (rest s) h)
      · contradiction
    · contradiction
    · contradiction

theorem play_fails {f : Flow} {why : Failure} (kept : Kept P.says f xs) (h : (play P w s xs f).Fails why) :
    ∃ n g, Follows f (xs.take n) g ∧ g.Fails why := by
  induction xs generalizing f with
  | nil => rw [play_nil] at h; exact ⟨0,f,.nil _,h⟩
  | cons x xs ih =>
    unfold play at h
    split at h
    · next e => cases e
    · next e =>
      cases e
      split at h
      · next sends =>
        have ⟨here,rest⟩ := kept sends
        rw [heeding_yes (Package.heeds_of here)] at h
        obtain ⟨n,g,to,fails⟩ := ih (rest s) h
        exact ⟨n+1,g,.call s sends to,fails⟩
      · cases h
    · exact ⟨0,_,.nil _,h⟩
    · cases h

/-- A statement about the flow that leaves out the flow `w` holds, if it does so for every `w`. -/
theorem play_spared {f : Flow} {Q : Flow → Prop} (kept : Kept P.says f xs)
    (h : ∀ w, play P w s xs f = w ∨ Q (play P w s xs f)) : Q (play P .stuck s xs f) := by
  rcases h .stuck with e | e
  · rcases h (.fail .empty) with e' | e'
    · rw [play_same kept .stuck,e] at e'; cases e'
    · rwa [play_same kept .stuck] at e'
  · exact e

theorem flow_spared {f : Flow} {Q : Flow → Prop} (h : ∀ w, f = w ∨ Q f) : Q f := by
  rcases h .stuck with e | e
  · rcases h (.fail .empty) with e' | e'
    · rw [e] at e'; cases e'
    · exact e'
  · exact e

/-! The same function on flows in normal form. -/

theorem play_fail {why : Failure} : play P w s xs (.fail why) = .fail why := by
  cases xs <;> unfold play <;> rfl
theorem play_ite {q : Prop} [Decidable q] {a b : Flow} :
    play P w s xs (if q then a else b) = if q then play P w s xs a else play P w s xs b := by split <;> rfl

theorem play_named {v : Nat} {k : Nat → Flow} : play P w s xs (Spec.named v k) = Spec.named v fun v => play P w s xs (k v) := rfl

theorem meets {a : World.Kind × Nat × Bytes} {ok code : Nat} {data : Bytes} {q : Request}
    (h : ∀ name ins args v, q ≠ .create name ins args v) {b : World.Kind × Nat × Bytes} (sent : Abi.sent q = some b) :
    (⟨a,ok,code,data,none⟩ : Heard).Meets q ↔ Agreed a b := by
  have : (⟨a,ok,code,data,none⟩ : Heard).Meets q ↔ Abi.sent q = some a := by
    cases q with
    | create name ins args v => exact absurd rfl (h name ins args v)
    | call | send => exact ⟨fun x => x.2,fun x => ⟨rfl,x⟩⟩
  rw [this,sent]
  exact ⟨fun x => (Option.some.inj x).symm,fun x => congrArg some (Eq.symm x)⟩

/-- The created package is the one that the specification names. -/
theorem play_create {v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String} {ins : List Slot}
    {args : List Nat} {k : State → Reply → Flow} :
    play P w s (⟨a,ok,code,data,some name⟩ :: xs) (.call (.create name ins args v) none k) =
      open Classical in if Agreed a (.call v,0,Abi.encode ins args) then
        if ok = 0 then play P w s xs (k s .failed) else play P w s xs (k s (.returned [ok]))
      else .stuck := by
  rw [play]
  have : (⟨a,ok,code,data,some name⟩ : Heard).Meets (.create name ins args v) ↔ Agreed a (.call v,0,Abi.encode ins args) :=
    ⟨fun x => x.2,fun x => ⟨rfl,x⟩⟩
  by_cases h : Agreed a (.call v,0,Abi.encode ins args)
  · rw [ite_eq_left (this.mpr h),ite_eq_left h,heeding_yes (fact := P.heeds (.create name ins args v) _) trivial]
    unfold Heard.reply; dsimp only
    split <;> rfl
  · rw [ite_eq_right (fun e => h (this.mp e)),ite_eq_right h]

/-- The answers wait until the number is chosen. -/
theorem play_choice {c : Choice} {Q : Nat → Prop} {k : Nat → Flow} :
    play P w s xs (Spec.choice c Q k) = Spec.choice c Q fun n => play P w s xs (k n) := by
  unfold Spec.choice
  split
  · rfl
  · split
    · cases xs <;> unfold play <;> rfl
    · exact play_fail

theorem play_send {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {k : State → Reply → Flow} :
    play P w s (⟨a,ok,code,data,none⟩ :: xs) (.call (.send t v) none k) =
      open Classical in if Agreed a (.call v,t,[]) then
        if ok = 0 then play P w s xs (k s .failed) else play P w s xs (k s (.returned []))
      else .stuck := by
  rw [play]
  have same := meets (a := a) (ok := ok) (code := code) (data := data) (q := .send t v) nofun rfl
  by_cases h : Agreed a (.call v,t,[])
  · rw [ite_eq_left (same.mpr h),ite_eq_left h,heeding_yes (fact := P.heeds (.send t v) _) trivial]
    unfold Heard.reply; dsimp only
    split <;> rfl
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

variable {t v : Nat} {sig : Signature} {args : List Nat} {trust : Trust}

theorem says_abi {r : Reply} : P.says (.call t v sig args .abi) r = True := by unfold Package.says; cases r <;> rfl
theorem says_law {name : String} {law : Expr} {vs : List Nat} (named : name ∈ P.laws)
    (h : P.says (.call t v sig args (.assumed name law)) (.returned vs)) : law.eval .empty nobody (args ++ vs) = some 1 := by
  simpa [Spec.lawful] using h named

theorem play_no {k : Reply → Flow} :
    heeding (P.heeds (.call t v sig args trust) .failed)
      (play P w s xs (if Reply.failed.Ok sig.outputs then k .failed else .fail .empty)) w = .fail .empty :=
  (heeding_yes trivial).trans ((congrArg (play P w s xs) (ite_eq_right id)).trans play_fail)

theorem play_yes {k : Reply → Flow} {rs : List Nat} :
    heeding (P.heeds (.call t v sig args trust) (.returned rs))
      (play P w s xs (if (Reply.returned rs).Ok sig.outputs then k (.returned rs) else .fail .empty)) w =
      if accepts sig.outputs rs then heeding (P.says (.call t v sig args trust) (.returned rs)) (play P w s xs (k (.returned rs))) w
      else .fail .empty := by
  by_cases h : accepts sig.outputs rs = true
  · rw [ite_eq_left h,ite_eq_left (show (Reply.returned rs).Ok sig.outputs from h)]
    exact congrArg (heeding · _ w) (propext ⟨fun x => x h,fun x _ => x⟩)
  · rw [ite_eq_right h,ite_eq_right (show ¬ (Reply.returned rs).Ok sig.outputs from h)]
    exact (heeding_yes fun x => absurd x h).trans play_fail

/-- An answer that has to be there. -/
theorem play_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {k : Reply → Flow}
    (strict : outs.map (·.wire) ≠ [.ack]) :
    play P w s (⟨a,ok,code,data,none⟩ :: xs) (.call (.call t v ⟨name,ins,outs,view,pay⟩ args trust) none
      fun _ r => if r.Ok outs then k r else .fail .empty) =
      open Classical in if Agreed a (if view then .staticCall else .call v,t,
          EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args) then
        if ok = 0 then .fail .empty else
        if code = 0 ∧ (data.length = 0 ∨ outs = []) then .fail .empty else
        if data.length < 32 * Abi.words outs then .fail .empty else
        if accepts outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))) then
          heeding (P.says (.call t v ⟨name,ins,outs,view,pay⟩ args trust)
              (.returned (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))))
            (play P w s xs (k (.returned (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))))) w
        else .fail .empty
      else .stuck := by
  rw [play]
  have same := meets (a := a) (ok := ok) (code := code) (data := data) (q := .call t v ⟨name,ins,outs,view,pay⟩ args trust)
    nofun (b := (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) rfl
  by_cases h : Agreed a (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)
  · rw [ite_eq_left (same.mpr h),ite_eq_left h]
    generalize e : Heard.reply _ _ = r
    unfold Heard.reply at e; dsimp only at e
    have empty : data = [] ↔ data.length = 0 := List.length_eq_zero_iff.symm
    by_cases x : ok = 0
    · rw [ite_eq_left (.inl x)] at e; subst e
      rw [ite_eq_left x]; exact play_no
    by_cases b : code = 0 ∧ (data.length = 0 ∨ outs = [])
    · rw [ite_eq_left (.inr ⟨b.1,b.2.imp_left empty.mpr⟩)] at e; subst e
      rw [ite_eq_right x,ite_eq_left b]; exact play_no
    rw [ite_eq_right (fun z => z.elim x fun z => b ⟨z.1,z.2.imp_left empty.mp⟩)] at e
    unfold Abi.results at e
    rw [ite_eq_right (fun z => strict z.2.1)] at e
    rw [ite_eq_right x,ite_eq_right b]
    by_cases l : data.length < 32 * Abi.words outs
    · rw [ite_eq_left l] at e
      change Reply.failed = r at e; subst e
      exact play_no.trans (ite_eq_left l).symm
    · rw [ite_eq_right l] at e
      change Reply.returned _ = r at e; subst e
      exact play_yes.trans (ite_eq_right l).symm
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

/-- An acknowledgement may be missing if there is code. -/
theorem play_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {k : Reply → Flow} :
    play P w s (⟨a,ok,code,data,none⟩ :: xs) (.call (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust) none
      fun _ r => if r.Ok [⟨out,ty,.ack,none⟩] then k r else .fail .empty) =
      open Classical in if Agreed a (if view then .staticCall else .call v,t,
          EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args) then
        if ok = 0 then .fail .empty else
        if code = 0 ∧ data.length = 0 then .fail .empty else
        if data.length ≠ 0 ∧ data.length < 32 then .fail .empty else
        if accepts [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data] then
          heeding (P.says (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust)
              (.returned [if data.length = 0 then 1 else read 32 data]))
            (play P w s xs (k (.returned [if data.length = 0 then 1 else read 32 data]))) w
        else .fail .empty
      else .stuck := by
  rw [play]
  have same := meets (a := a) (ok := ok) (code := code) (data := data) (q := .call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust)
    nofun (b := (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) rfl
  by_cases h : Agreed a (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)
  · rw [ite_eq_left (same.mpr h),ite_eq_left h]
    generalize e : Heard.reply _ _ = r
    unfold Heard.reply at e; dsimp only at e
    have empty : data = [] ↔ data.length = 0 := List.length_eq_zero_iff.symm
    by_cases x : ok = 0
    · rw [ite_eq_left (.inl x)] at e; subst e
      rw [ite_eq_left x]; exact play_no
    by_cases b : code = 0 ∧ data.length = 0
    · rw [ite_eq_left (.inr ⟨b.1,.inl (empty.mpr b.2)⟩)] at e; subst e
      rw [ite_eq_right x,ite_eq_left b]; exact play_no
    rw [ite_eq_right (fun z => z.elim x fun z => b ⟨z.1,empty.mp (z.2.resolve_right (by nofun))⟩)] at e
    unfold Abi.results at e
    rw [ite_eq_right x,ite_eq_right b]
    by_cases z : data.length = 0
    · have : data = [] := List.length_eq_zero_iff.mp z
      subst this
      rw [ite_eq_left ⟨rfl,rfl,rfl⟩] at e
      change Reply.returned [1] = r at e; subst e
      exact play_yes.trans (ite_eq_right (fun x => x.1 rfl)).symm
    rw [ite_eq_right (fun x => z (List.length_eq_zero_iff.mpr x.1))] at e
    have one : 32 * Abi.words [⟨out,ty,.ack,none⟩] = 32 := rfl
    have vals : Abi.values (flat [⟨out,ty,.ack,none⟩])
        ((List.range (Abi.words [⟨out,ty,.ack,none⟩])).map fun i => read 32 (data.drop (32*i))) = [read 32 data] := by
      change Abi.values [⟨out,ty,.ack,none⟩] [read 32 data] = _
      unfold Abi.values; rfl
    rw [one,vals] at e
    rw [ite_eq_right z]
    by_cases l : data.length < 32
    · rw [ite_eq_left l] at e
      change Reply.failed = r at e; subst e
      exact play_no.trans (ite_eq_left ⟨z,l⟩).symm
    · rw [ite_eq_right l] at e
      change Reply.returned _ = r at e; subst e
      exact play_yes.trans (ite_eq_right (fun x => l x.2)).symm
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

theorem born_failed : Reply.failed.Born = False := rfl
theorem born_returned {a : Nat} : (Reply.returned [a]).Born = (a ≠ 0 ∧ a < 2^160) := rfl
theorem nth_returned {rs : List Nat} {i : Nat} : (Reply.returned rs).nth i = rs.getD i 0 := rfl
theorem returned_failed {rs : List Nat} : (Reply.returned rs = .failed) = False := by simp

/-- An acknowledgement is only asked whether it is zero. -/
theorem ack_zero {q : Prop} [Decidable q] {w : Nat} : ((if q then 1 else w) = 0) ↔ ¬ q ∧ w = 0 := by
  split <;> simp_all

section
variable [H : Hash] (σ : Val)
@[core_word] theorem tsel_value (e : Nat) (k : W) : (W.tsel e k).den σ = σ.tstore e (k.den σ) := by rw [W.den]
@[core_word] theorem reply_size (i : Nat) : (W.size (.reply i)).den σ = (σ.reply i).length := by rw [W.den]; rfl
@[core_word] theorem reply_value (i off : Nat) :
    (W.word (.reply i) off).den σ = read 32 ((σ.reply i).drop off) := by rw [W.den]; rfl
end

end Exec
end Hence.Core
