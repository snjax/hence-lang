import Hence.Core.Exec.Rules
import Hence.Core.Exec.Heard
import Hence.Core.Exec.Preserve

/-! Rewrite rules for calls in a specification. The answers that the code got
are put into the flow, and what remains are cases over numbers again. -/
namespace Hence.Core
open EVM

namespace Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {next : Frame → Flow}

/-- The callee answered with values of the declared types. -/
def Reply.Ok (outs : List Slot) : Reply → Prop
  | .failed _ => False
  | .returned rs => accepts outs rs = true

instance {outs : List Slot} : (r : Reply) → Decidable (r.Ok outs)
  | .failed _ => .isFalse id
  | .returned rs => inferInstanceAs (Decidable (accepts outs rs = true))

/-- A creation answered with an address. -/
def Reply.Born : Reply → Prop
  | .returned [a] => a ≠ 0 ∧ a < 2^160
  | _ => False

instance : (r : Reply) → Decidable r.Born
  | .returned [a] => inferInstanceAs (Decidable (a ≠ 0 ∧ a < 2^160))
  | .failed _ | .returned [] | .returned (_ :: _ :: _) => .isFalse id

def Reply.nth : Reply → Nat → Nat
  | .failed _, _ => 0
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
@[core_flow] theorem step_call (target : Expr) (sig : Signature) (es : List Expr) (value : Expr) (trust : Trust)
    (why : Reason) : (Step.call target sig es value trust [] why).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.evalAll c es) (.fail .empty) fun vs =>
        given (f.eval c value) (.fail .empty) fun v =>
          if accepts sig.inputs vs then
            if v < 2^256 then
              .call (.call a v sig vs trust) none fun _ r =>
                if r.Ok sig.outputs then next (f.bind ((List.range (flat sig.outputs).length).map r.nth))
                else .fail (why.eval p f c r.said)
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
@[core_flow] theorem step_create (name : String) (ins : List Slot) (es : List Expr) (value : Expr) (why : Reason) :
    (Step.create name ins es value why).run p first c f next =
      given (f.evalAll c es) (.fail .empty) fun vs => given (f.eval c value) (.fail .empty) fun v =>
        if accepts ins vs then
          if v < 2^256 then
            .call (.create name ins vs v) none fun _ r =>
              if r.Born then next (f.bind [r.nth 0]) else .fail (why.eval p f c r.said)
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
          | .failed _ | .returned [] | .returned (_ :: _ :: _) => exact (ite_eq_right id).symm
          | .returned [a] =>
            by_cases lt : a ≠ 0 ∧ a < 2^160
            · exact (ite_eq_left lt).trans (ite_eq_left (show (Reply.returned [a]).Born from lt)).symm
            · exact (ite_eq_right lt).trans (ite_eq_right (show ¬ (Reply.returned [a]).Born from lt)).symm
        · rw [ite_eq_left (fun h => hv h.2),ite_eq_left hi,ite_eq_right hv]
      · rw [ite_eq_left (fun h => hi h.1),ite_eq_right hi]

/-- A call begins while these methods stay open. Others see the tables that the
updates so far give. -/
def opened (ms : List String) (q : Request) (k : State → Reply → Flow) : Commit → Flow
  | .ok t => .call q (some ⟨t,ms⟩) k
  | .fail => .fail .empty
  | .stuck => .stuck

/-- A call that leaves methods open. They may change the tables, so what follows
starts from any tables again. -/
@[core_flow] theorem step_call_open (target : Expr) (sig : Signature) (es : List Expr) (value : Expr) (trust : Trust)
    (m : String) (ms : List String) (why : Reason) :
    (Step.call target sig es value trust (m :: ms) why).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.evalAll c es) (.fail .empty) fun vs =>
        given (f.eval c value) (.fail .empty) fun v =>
          if accepts sig.inputs vs then
            if v < 2^256 then
              opened (m :: ms) (.call a v sig vs trust) (fun s r =>
                if r.Ok sig.outputs then
                  next ⟨s,f.env ++ (List.range (flat sig.outputs).length).map r.nth,[],f.logs⟩
                else .fail (why.eval p f c r.said)) (commit p first f.state f.updates)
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
          · rw [ite_eq_right (not_not_intro ⟨hi,hv⟩),ite_eq_right (by nofun),ite_eq_left hi,ite_eq_left hv]
            cases commit p first f.state f.updates with
            | ok t =>
              unfold opened; dsimp only
              congr 1
              funext s r
              cases r with
              | failed => rfl
              | returned rs =>
                by_cases ho : accepts sig.outputs rs = true
                · rw [accepts_length ho]
                  exact (ite_eq_left ho).trans (ite_eq_left ho).symm
                · exact (ite_eq_right ho).trans (ite_eq_right ho).symm
            | fail | stuck => rfl
          · rw [ite_eq_left (fun h => hv h.2),ite_eq_left hi,ite_eq_right hv]
        · rw [ite_eq_left (fun h => hi h.1),ite_eq_right hi]

@[core_flow] theorem step_send (target value : Expr) (gas : Option Nat) (why : Reason) :
    (Step.send target value gas [] why).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.eval c value) (.fail .empty) fun v =>
        if v < 2^256 then .call (.send a v gas) none fun _ r => if r.Fails then .fail (why.eval p f c r.said) else next f
        else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.eval c target with
  | none => rfl
  | some a => cases f.eval c value with
    | none => rfl
    | some v =>
      dsimp only [given]
      by_cases hv : v < 2^256
      · rw [ite_eq_right (Nat.not_le.mpr hv),ite_eq_left rfl,ite_eq_left hv]
        congr 1
        funext _ r
        cases r with
        | failed => rfl
        | returned => exact (ite_eq_right id).symm
      · rw [ite_eq_left (Nat.not_lt.mp hv),ite_eq_right hv]

/-- A payment that leaves methods open. -/
@[core_flow] theorem step_send_open (target value : Expr) (gas : Option Nat) (m : String) (ms : List String) (why : Reason) :
    (Step.send target value gas (m :: ms) why).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.eval c value) (.fail .empty) fun v =>
        if v < 2^256 then
          opened (m :: ms) (.send a v gas) (fun s r =>
            if r.Fails then .fail (why.eval p f c r.said) else next ⟨s,f.env,[],f.logs⟩) (commit p first f.state f.updates)
        else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.eval c target with
  | none => rfl
  | some a => cases f.eval c value with
    | none => rfl
    | some v =>
      dsimp only [given]
      by_cases hv : v < 2^256
      · rw [ite_eq_right (Nat.not_le.mpr hv),ite_eq_right (by nofun),ite_eq_left hv]
        cases commit p first f.state f.updates with
        | ok t =>
          unfold opened; dsimp only
          congr 1
          funext _ r
          cases r with
          | failed => rfl
          | returned => exact (ite_eq_right id).symm
        | fail | stuck => rfl
      · rw [ite_eq_left (Nat.not_lt.mp hv),ite_eq_right hv]

end Spec

namespace Exec
open Spec

/-- What the code asked for is what the specification asks for. The name keeps
this apart from the cases of a flow. -/
def Agreed (a b : World.Kind × Nat × Bytes) : Prop := a = b

/-- What is known about an answer that the flow accepts. -/
def heeds (says : Says) : Request → Reply → Prop
  | .call t v sig args trust, .returned vs =>
    accepts sig.outputs vs = true → says (.call t v sig args trust) (.returned vs)
  | _, _ => True

/-- For a condition that may not use what callees say. -/
def nothing : Says := fun _ _ => True

open Classical in
/-- `f`, where `fact` may be used. Since `fact` is true, `w` can be anything and is never reached. -/
noncomputable def heeding (fact : Prop) (f w : Flow) : Flow := if fact then f else w

open Classical in
/-- The flow after these answers. Every call must be the one it asks for. After an answer comes what
is known about it. No method was open during these calls, see `passed` for the others. -/
noncomputable def play (says : Says) (w : Flow) : List Heard → Flow → Flow
  | [], f => f
  | x :: xs, .call q none k =>
    if x.during = [] ∧ x.Meets q then heeding (heeds says q (x.reply q)) (play says w xs (k x.state (x.reply q))) w
    else .stuck
  | _ :: _, .fail why => .fail why
  | _ :: _, _ => .stuck

variable {says : Says} {w : Flow} {xs : List Heard} {x : Heard} {ds : List String} {st : State} {mk : Option String}
  {gs : Option Nat}

theorem heeding_yes {fact : Prop} {f : Flow} (h : fact) : heeding fact f w = f := by
  unfold heeding; rw [ite_eq_left h]
theorem heeding_true {f : Flow} : heeding True f w = f := heeding_yes trivial

theorem heeds_of {q : Request} {r : Reply} (h : says q r) : heeds says q r := by
  unfold heeds
  split
  · exact fun _ => h
  · trivial

theorem play_nil {f : Flow} : play says w [] f = f := by unfold play; rfl

theorem Sincere.trivial : ∀ {xs : List Heard} {f : Flow}, Sincere nothing f xs
  | [], f => .nil f
  | _ :: _, .call .. => fun _ _ => ⟨True.intro,Sincere.trivial⟩
  | _ :: _, .done _ | _ :: _, .fail _ | _ :: _, .stuck => True.intro

/-- The facts about the answers are true, so it does not matter what follows without them. -/
theorem play_same {f : Flow} (told : Sincere says f xs) (w' : Flow) : play says w xs f = play says w' xs f := by
  induction xs generalizing f with
  | nil => rw [play_nil,play_nil]
  | cons x xs ih =>
    match f with
    | .call q none k =>
      rw [play,play]
      by_cases sends : x.during = [] ∧ x.Meets q
      · have ⟨here,rest⟩ := told sends.1 sends.2
        rw [ite_eq_left sends,ite_eq_left sends,heeding_yes (heeds_of here),heeding_yes (heeds_of here)]
        exact ih rest
      · rw [ite_eq_right sends,ite_eq_right sends]
    | .call _ (some _) _ | .done _ | .stuck | .fail _ => unfold play; rfl

theorem play_done {f : Flow} {r : Outcome} (told : Sincere says f xs) (h : play says w xs f = .done r) :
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
        have ⟨here,rest⟩ := told sends.1 sends.2
        rw [heeding_yes (heeds_of here)] at h
        exact .call sends.1 sends.2 (ih rest h)
      · contradiction
    · contradiction
    · contradiction

/-- What holds of the flow at the end holds of the flow after some of the answers. -/
theorem play_to {Q : Flow → Prop} (stuck : ¬ Q .stuck) {f : Flow} (told : Sincere says f xs) (h : Q (play says w xs f)) :
    ∃ n g, Follows f (xs.take n) g ∧ Q g := by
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
        have ⟨here,rest⟩ := told sends.1 sends.2
        rw [heeding_yes (heeds_of here)] at h
        obtain ⟨n,g,to,fails⟩ := ih rest h
        exact ⟨n+1,g,.call sends.1 sends.2 to,fails⟩
      · exact absurd h stuck
    · exact ⟨0,_,.nil _,h⟩
    · exact absurd h stuck

theorem play_fails {f : Flow} {why : Failure} (told : Sincere says f xs) (h : (play says w xs f).Fails why) :
    ∃ n g, Follows f (xs.take n) g ∧ g.Fails why := play_to (Q := (·.Fails why)) nofun told h

theorem play_asks {f : Flow} {q : Request} {u : Window} {k : State → Reply → Flow}
    (h : play nothing w xs f = .call q (some u) k) : Follows f xs (.call q (some u) k) := by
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
        rw [heeding_yes (heeds_of True.intro)] at h
        exact .call sends.1 sends.2 (ih h)
      · contradiction
    · contradiction
    · contradiction

/-- A statement about the flow that leaves out the flow `w` holds, if it does so for every `w`. -/
theorem play_spared {f : Flow} {Q : Flow → Prop} (told : Sincere says f xs)
    (h : ∀ w, play says w xs f = w ∨ Q (play says w xs f)) : Q (play says .stuck xs f) := by
  rcases h .stuck with e | e
  · rcases h (.fail .empty) with e' | e'
    · rw [play_same told .stuck,e] at e'; cases e'
    · rwa [play_same told .stuck] at e'
  · exact e

theorem flow_spared {f : Flow} {Q : Flow → Prop} (h : ∀ w, f = w ∨ Q f) : Q f := by
  rcases h .stuck with e | e
  · rcases h (.fail .empty) with e' | e'
    · rw [e] at e'; cases e'
    · exact e'
  · exact e

/-! The same function on flows in normal form. -/

theorem play_fail {why : Failure} : play says w xs (.fail why) = .fail why := by
  cases xs <;> unfold play <;> rfl
theorem play_ite {q : Prop} [Decidable q] {a b : Flow} :
    play says w xs (if q then a else b) = if q then play says w xs a else play says w xs b := by split <;> rfl

theorem play_named {v : Nat} {k : Nat → Flow} :
    play says w xs (Spec.named v k) = Spec.named v fun v => play says w xs (k v) := rfl

/-- A request that is no creation. -/
theorem meets {ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {q : Request}
    (h : ∀ name ins args v, q ≠ .create name ins args v) {b : World.Kind × Nat × Bytes} (sent : Abi.sent q = some b) :
    (([] : List String) = [] ∧ (⟨a,ok,code,data,[],st,none,none⟩ : Heard).Meets q) ↔ Agreed a b := by
  have : (⟨a,ok,code,data,[],st,none,none⟩ : Heard).Meets q ↔ Abi.sent q = some a := by
    cases q with
    | create name ins args v => exact absurd rfl (h name ins args v)
    | call => exact ⟨fun x => x.2.2,fun x => ⟨rfl,rfl,x⟩⟩
    | send _ _ g => cases g with
      | none => exact ⟨fun x => x.2.2,fun x => ⟨rfl,rfl,x⟩⟩
      | some => cases sent
  rw [this,sent]
  exact ⟨fun x => (Option.some.inj x.2).symm,fun x => ⟨rfl,congrArg some (Eq.symm x)⟩⟩

/-- The created package is the one that the specification names. -/
theorem play_create {v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String} {ins : List Slot}
    {args : List Nat} {k : State → Reply → Flow} :
    play says w (⟨a,ok,code,data,[],st,some name,none⟩ :: xs) (.call (.create name ins args v) none k) =
      open Classical in if Agreed a (.call v,0,Abi.encode ins args) then
        if ok = 0 then play says w xs (k st (.failed data)) else play says w xs (k st (.returned [ok]))
      else .stuck := by
  rw [play]
  have this : (([] : List String) = [] ∧ (⟨a,ok,code,data,[],st,some name,none⟩ : Heard).Meets (.create name ins args v)) ↔
      Agreed a (.call v,0,Abi.encode ins args) := ⟨fun x => x.2.2,fun x => ⟨rfl,rfl,x⟩⟩
  by_cases h : Agreed a (.call v,0,Abi.encode ins args)
  · rw [ite_eq_left (this.mpr h),ite_eq_left h,heeding_yes (fact := heeds says (.create name ins args v) _) trivial]
    unfold Heard.reply; dsimp only
    split <;> rfl
  · rw [ite_eq_right (fun e => h (this.mp e)),ite_eq_right h]

/-- The answers wait until the number is chosen. -/
theorem play_choice {c : Choice} {Q : Nat → Prop} {k : Nat → Flow} :
    play says w xs (Spec.choice c Q k) = Spec.choice c Q fun n => play says w xs (k n) := by
  unfold Spec.choice
  split
  · rfl
  · split
    · cases xs <;> unfold play <;> rfl
    · exact play_fail

theorem play_send {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {k : State → Reply → Flow} :
    play says w (⟨a,ok,code,data,[],st,none,none⟩ :: xs) (.call (.send t v none) none k) =
      open Classical in if Agreed a (.call v,t,[]) then
        if ok = 0 then play says w xs (k st (.failed data)) else play says w xs (k st (.returned []))
      else .stuck := by
  rw [play]
  have same := meets (st := st) (a := a) (ok := ok) (code := code) (data := data) (q := .send t v none) nofun rfl
  by_cases h : Agreed a (.call v,t,[])
  · rw [ite_eq_left (same.mpr h),ite_eq_left h,heeding_yes (fact := heeds says (.send t v none) _) trivial]
    unfold Heard.reply; dsimp only
    split <;> rfl
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

/-- A send that may name at most `g` gas, and a CALL that named `c`. -/
theorem play_capped {t v ok code c g : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {k : State → Reply → Flow} :
    play says w (⟨a,ok,code,data,[],st,none,some c⟩ :: xs) (.call (.send t v (some g)) none k) =
      if c ≤ g then open Classical in if Agreed a (.call v,t,[]) then
        if ok = 0 then play says w xs (k st (.failed data)) else play says w xs (k st (.returned []))
      else .stuck else .stuck := by
  rw [play]
  have same : (([] : List String) = [] ∧ (⟨a,ok,code,data,[],st,none,some c⟩ : Heard).Meets (.send t v (some g))) ↔
      Agreed a (.call v,t,[]) ∧ c ≤ g :=
    ⟨fun ⟨_,_,e,_,f,le⟩ => ⟨e,by cases f; exact le⟩,fun ⟨e,le⟩ => ⟨rfl,rfl,e,c,rfl,le⟩⟩
  by_cases le : c ≤ g
  · rw [ite_eq_left le]
    by_cases h : Agreed a (.call v,t,[])
    · rw [ite_eq_left (same.mpr ⟨h,le⟩),ite_eq_left h,heeding_yes (fact := heeds says (.send t v (some g)) _) trivial]
      unfold Heard.reply; dsimp only
      split <;> rfl
    · rw [ite_eq_right (fun e => h (same.mp e).1),ite_eq_right h]
  · rw [ite_eq_right le,ite_eq_right (fun e => le (same.mp e).2)]

section
variable {t v : Nat} {sig : Signature} {args : List Nat} {trust : Trust} {P : Package}

theorem says_nothing {q : Request} {r : Reply} : nothing q r = True := rfl
theorem says_abi {r : Reply} : P.says (.call t v sig args .abi) r = True := by unfold Package.says; cases r <;> rfl
theorem says_law {name : String} {law : Expr} {vs : List Nat} (named : name ∈ P.laws)
    (h : P.says (.call t v sig args (.assumed name law)) (.returned vs)) : law.eval .empty nobody (args ++ vs) = some 1 := by
  simpa [Spec.lawful] using h named

/-- Something is known about an answer only if the flow accepts it. -/
theorem play_answer {k b : Reply → Flow} {r : Reply} :
    heeding (heeds says (.call t v sig args trust) r) (play says w xs (if r.Ok sig.outputs then k r else b r)) w =
      if r.Ok sig.outputs then heeding (says (.call t v sig args trust) r) (play says w xs (k r)) w else play says w xs (b r) := by
  by_cases h : r.Ok sig.outputs
  · rw [ite_eq_left h,ite_eq_left h]
    cases r with
    | failed => exact absurd h id
    | returned vs => exact congrArg (heeding · _ w) (propext ⟨fun x => x h,fun x _ => x⟩)
  · rw [ite_eq_right h,ite_eq_right h]
    refine heeding_yes ?_
    cases r with
    | failed => trivial
    | returned vs => exact fun x => absurd x h
end

/-- What an answer means that has to be there. -/
theorem reply_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay wide : Bool} {args : List Nat} {trust : Trust} {k b : Reply → Flow}
    (strict : outs.map (·.wire) ≠ [.ack]) {r : Reply}
    (is : Heard.reply ⟨a,ok,code,data,ds,st,mk,gs⟩ (.call t v ⟨name,ins,outs,view,pay,wide⟩ args trust) = r) :
    (if r.Ok outs then k r else b r) =
      if ok = 0 then b (.failed data) else
      if code = 0 ∧ (data.length = 0 ∨ outs = []) then b (.failed []) else
      if data.length < 32 * Abi.words outs then b (.failed []) else
      if accepts outs (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))) then
        k (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))))
      else b (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))))) := by
  have e := is
  unfold Heard.reply at e; dsimp only at e
  have empty : data = [] ↔ data.length = 0 := List.length_eq_zero_iff.symm
  by_cases x : ok = 0
  · rw [ite_eq_left x] at e; subst e
    rw [ite_eq_left x]; exact ite_eq_right id
  rw [ite_eq_right x] at e
  by_cases c : code = 0 ∧ (data.length = 0 ∨ outs = [])
  · rw [ite_eq_left ⟨c.1,c.2.imp_left empty.mpr⟩] at e; subst e
    rw [ite_eq_right x,ite_eq_left c]; exact ite_eq_right id
  rw [ite_eq_right (fun z => c ⟨z.1,z.2.imp_left empty.mp⟩)] at e
  unfold Abi.heard Abi.results at e
  rw [ite_eq_right (fun z => strict z.2.1)] at e
  rw [ite_eq_right x,ite_eq_right c]
  by_cases l : data.length < 32 * Abi.words outs
  · rw [ite_eq_left l] at e
    change Reply.failed [] = r at e; subst e
    exact (ite_eq_right id).trans (ite_eq_left l).symm
  · rw [ite_eq_right l] at e
    change Reply.returned _ = r at e; subst e
    exact Eq.trans (ite_congr rfl (fun _ => rfl) fun _ => rfl) (ite_eq_right l).symm

/-- An acknowledgement may be missing if there is code. -/
theorem reply_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay wide : Bool} {args : List Nat} {trust : Trust} {k b : Reply → Flow} {r : Reply}
    (is : Heard.reply ⟨a,ok,code,data,ds,st,mk,gs⟩ (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay,wide⟩ args trust) = r) :
    (if r.Ok [⟨out,ty,.ack,none⟩] then k r else b r) =
      if ok = 0 then b (.failed data) else
      if code = 0 ∧ data.length = 0 then b (.failed []) else
      if data.length ≠ 0 ∧ data.length < 32 then b (.failed []) else
      if accepts [⟨out,ty,.ack,none⟩] (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data]) then
        k (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data]))
      else b (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data])) := by
  have e := is
  unfold Heard.reply at e; dsimp only at e
  have empty : data = [] ↔ data.length = 0 := List.length_eq_zero_iff.symm
  by_cases x : ok = 0
  · rw [ite_eq_left x] at e; subst e
    rw [ite_eq_left x]; exact ite_eq_right id
  rw [ite_eq_right x] at e
  by_cases c : code = 0 ∧ data.length = 0
  · rw [ite_eq_left ⟨c.1,.inl (empty.mpr c.2)⟩] at e; subst e
    rw [ite_eq_right x,ite_eq_left c]; exact ite_eq_right id
  rw [ite_eq_right (fun z => c ⟨z.1,empty.mp (z.2.resolve_right (by nofun))⟩)] at e
  unfold Abi.heard Abi.results at e
  rw [ite_eq_right x,ite_eq_right c]
  by_cases z : data.length = 0
  · have : data = [] := List.length_eq_zero_iff.mp z
    subst this
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩] at e
    change Reply.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [1]) = r at e; subst e
    exact Eq.trans (ite_congr rfl (fun _ => rfl) fun _ => rfl) (ite_eq_right (fun x => x.1 rfl)).symm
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
    change Reply.failed [] = r at e; subst e
    exact (ite_eq_right id).trans (ite_eq_left ⟨z,l⟩).symm
  · rw [ite_eq_right l] at e
    change Reply.returned _ = r at e; subst e
    exact Eq.trans (ite_congr rfl (fun _ => rfl) fun _ => rfl) (ite_eq_right (fun x => l x.2)).symm

theorem play_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay wide : Bool} {args : List Nat} {trust : Trust} {k b : Reply → Flow}
    (strict : outs.map (·.wire) ≠ [.ack]) :
    play says w (⟨a,ok,code,data,[],st,none,none⟩ :: xs) (.call (.call t v ⟨name,ins,outs,view,pay,wide⟩ args trust) none
      fun _ r => if r.Ok outs then k r else b r) =
      open Classical in if Agreed a (if view then .staticCall else .call v,t,
          EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args) then
        if ok = 0 then play says w xs (b (.failed data)) else
        if code = 0 ∧ (data.length = 0 ∨ outs = []) then play says w xs (b (.failed [])) else
        if data.length < 32 * Abi.words outs then play says w xs (b (.failed [])) else
        if accepts outs (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))) then
          heeding (says (.call t v ⟨name,ins,outs,view,pay,wide⟩ args trust)
              (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))))))
            (play says w xs (k (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))))))) w
        else play says w xs (b (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))))))
      else .stuck := by
  rw [play]
  have same := meets (st := st) (a := a) (ok := ok) (code := code) (data := data)
    (q := .call t v ⟨name,ins,outs,view,pay,wide⟩ args trust) nofun
    (b := (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) rfl
  by_cases h : Agreed a (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)
  · rw [ite_eq_left (same.mpr h),ite_eq_left h]
    exact play_answer.trans (reply_call (k := fun r => heeding (says _ r) (play says w xs (k r)) w) (b := fun r => play says w xs (b r)) strict rfl)
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

theorem play_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay wide : Bool} {args : List Nat} {trust : Trust} {k b : Reply → Flow} :
    play says w (⟨a,ok,code,data,[],st,none,none⟩ :: xs) (.call (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay,wide⟩ args trust) none
      fun _ r => if r.Ok [⟨out,ty,.ack,none⟩] then k r else b r) =
      open Classical in if Agreed a (if view then .staticCall else .call v,t,
          EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args) then
        if ok = 0 then play says w xs (b (.failed data)) else
        if code = 0 ∧ data.length = 0 then play says w xs (b (.failed [])) else
        if data.length ≠ 0 ∧ data.length < 32 then play says w xs (b (.failed [])) else
        if accepts [⟨out,ty,.ack,none⟩] (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data]) then
          heeding (says (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay,wide⟩ args trust)
              (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data])))
            (play says w xs (k (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data])))) w
        else play says w xs (b (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data])))
      else .stuck := by
  rw [play]
  have same := meets (st := st) (a := a) (ok := ok) (code := code) (data := data)
    (q := .call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay,wide⟩ args trust) nofun
    (b := (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) rfl
  by_cases h : Agreed a (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)
  · rw [ite_eq_left (same.mpr h),ite_eq_left h]
    exact play_answer.trans (reply_ack (k := fun r => heeding (says _ r) (play says w xs (k r)) w) (b := fun r => play says w xs (b r)) rfl)
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

/-! ### After a call that left methods open

That the specification came to the end of such a call is known, so nothing before it
has to be shown again. What it tested on the way becomes a fact. -/

/-- `Q` holds of what remains of the flow after these answers. Where the flow ends
before them, nothing is claimed. -/
noncomputable def passed (p : Core.Spec) (Q : Flow → Prop) : List Heard → Flow → Prop
  | [], f => Q f
  | x :: xs, .call q none k => passed p Q xs (k x.state (x.reply q))
  | x :: xs, .call q (some u) k => p.Stills u.methods u.state x.state → passed p Q xs (k x.state (x.reply q))
  | _ :: _, _ => True

theorem passed_sound {p : Core.Spec} {Q : Flow → Prop} {f : Flow} (h : passed p Q xs f) : Passed p xs Q f := by
  intro g to stays
  induction to with
  | nil => exact h
  | call _ _ _ ih => exact ih h stays.2
  | window _ _ _ _ ih => exact ih (h (stays.1 _ rfl)) stays.2

section
variable {p : Core.Spec} {Q : Flow → Prop}

theorem passed_nil {f : Flow} : passed p Q [] f = Q f := rfl
theorem passed_fail {why : Failure} : passed p Q (x :: xs) (.fail why) = True := rfl
theorem passed_settle {vs : List Nat} {ls : List Log} {c : Commit} : passed p Q (x :: xs) (settle vs ls c) = True := by
  cases c <;> rfl
theorem passed_ite {q : Prop} [Decidable q] {a b : Flow} : passed p Q (x :: xs) (if q then a else b) =
    ((q → passed p Q (x :: xs) a) ∧ (¬ q → passed p Q (x :: xs) b)) := by
  split <;> simp_all
theorem passed_named {v : Nat} {k : Nat → Flow} :
    passed p Q (x :: xs) (Spec.named v k) = Spec.named v fun v => passed p Q (x :: xs) (k v) := rfl
theorem passed_choice {c : Choice} {R : Nat → Prop} {k : Nat → Flow} :
    passed p Q (x :: xs) (choice c R k) = ∀ n, c.Picks R n → passed p Q (x :: xs) (k n) := by
  by_cases h : ∃ n, c.Picks R n
  · obtain ⟨n,h⟩ := h
    rw [choice_eq h]
    exact propext ⟨fun a m g => Choice.Picks.unique h g ▸ a,fun a => a n h⟩
  · unfold choice
    rw [dite_eq_right h]
    refine propext ⟨fun _ n g => absurd ⟨n,g⟩ h,fun _ => ?_⟩
    split <;> trivial

theorem passed_send {t v ok code : Nat} {gas : Option Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {k : State → Reply → Flow} :
    passed p Q (⟨a,ok,code,data,ds,st,mk,gs⟩ :: xs) (.call (.send t v gas) none k) =
      passed p Q xs (if ok = 0 then k st (.failed data) else k st (.returned [])) := by
  change passed p Q xs (k st (Heard.reply _ _)) = _
  unfold Heard.reply; dsimp only
  split <;> rfl

theorem passed_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay wide : Bool} {args : List Nat} {trust : Trust} {k b : State → Reply → Flow} (strict : outs.map (·.wire) ≠ [.ack]) :
    passed p Q (⟨a,ok,code,data,ds,st,mk,gs⟩ :: xs) (.call (.call t v ⟨name,ins,outs,view,pay,wide⟩ args trust) none
      fun s r => if r.Ok outs then k s r else b s r) = passed p Q xs (
        if ok = 0 then b st (.failed data) else
        if code = 0 ∧ (data.length = 0 ∨ outs = []) then b st (.failed []) else
        if data.length < 32 * Abi.words outs then b st (.failed []) else
        if accepts outs (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))) then
          k st (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))))
        else b st (.returned (Abi.cuts wide outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))))) :=
  congrArg (passed p Q xs) (reply_call (k := k st) (b := b st) strict rfl)

theorem passed_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay wide : Bool} {args : List Nat} {trust : Trust} {k b : State → Reply → Flow} :
    passed p Q (⟨a,ok,code,data,ds,st,mk,gs⟩ :: xs) (.call (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay,wide⟩ args trust) none
      fun s r => if r.Ok [⟨out,ty,.ack,none⟩] then k s r else b s r) = passed p Q xs (
        if ok = 0 then b st (.failed data) else
        if code = 0 ∧ data.length = 0 then b st (.failed []) else
        if data.length ≠ 0 ∧ data.length < 32 then b st (.failed []) else
        if accepts [⟨out,ty,.ack,none⟩] (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data]) then
          k st (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data]))
        else b st (.returned (Abi.cuts wide [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data]))) :=
  congrArg (passed p Q xs) (reply_ack (k := k st) (b := b st) rfl)

theorem passed_create {v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String} {ins : List Slot}
    {args : List Nat} {k : State → Reply → Flow} :
    passed p Q (⟨a,ok,code,data,ds,st,mk,gs⟩ :: xs) (.call (.create name ins args v) none k) =
      passed p Q xs (if ok = 0 then k st (.failed data) else k st (.returned [ok])) := by
  change passed p Q xs (k st (Heard.reply _ _)) = _
  unfold Heard.reply; dsimp only
  split <;> rfl

/-- The commit before the call is over. What the open methods cannot write is still as it left it. -/
theorem passed_opened {ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {ms : List String} {q : Request}
    {k : State → Reply → Flow} {c : Commit} : passed p Q (⟨a,ok,code,data,ds,st,mk,gs⟩ :: xs) (opened ms q k c) =
      (∀ t, c = .ok t → p.Stills ms t st → passed p Q (⟨a,ok,code,data,ds,st,mk,gs⟩ :: xs) (.call q none k)) := by
  cases c with
  | ok t => exact propext ⟨fun h _ e s => by cases e; exact h s,fun h s => h t rfl s⟩
  | fail | stuck => exact propext ⟨fun _ _ e => (nomatch e),fun _ => trivial⟩

theorem named_intro {v : Nat} {k : Nat → Prop} (h : ∀ x, x = v → k x) : Spec.named v k := h v rfl
end

theorem born_failed {said : List UInt8} : (Reply.failed said).Born = False := rfl
theorem born_returned {a : Nat} : (Reply.returned [a]).Born = (a ≠ 0 ∧ a < 2^160) := rfl
theorem nth_returned {rs : List Nat} {i : Nat} : (Reply.returned rs).nth i = rs.getD i 0 := rfl
theorem fails_failed {said : List UInt8} : (Reply.failed said).Fails = True := rfl
theorem fails_returned {rs : List Nat} : (Reply.returned rs).Fails = False := rfl
theorem said_failed {said : List UInt8} : (Reply.failed said).said = said := rfl
theorem said_returned {rs : List Nat} : (Reply.returned rs).said = [] := rfl

/-- An acknowledgement is only asked whether it is zero. -/
theorem ack_zero {q : Prop} [Decidable q] {w : Nat} : ((if q then 1 else w) = 0) ↔ ¬ q ∧ w = 0 := by
  split <;> simp_all

section
variable [H : Hash] (σ : Val)
@[core_word] theorem tsel_value (e : Nat) (k : W) : (W.tsel e k).den σ = σ.tstore e (k.den σ) := by rw [W.den]
@[core_flow] theorem buf_reply (i : Nat) : σ.buf (.reply i) = σ.reply i := rfl

/-! The path only knows how long an answer is. Lengths get names early, and `reply_long` keeps what the name stands for. -/

/-- The length of an answer. -/
def Val.long (σ : Val) (i : Nat) : Nat := (σ.reply i).length

theorem reply_long (i : Nat) : (σ.reply i).length = σ.long i := rfl
@[core_flow] theorem reply_none (i : Nat) : (σ.reply i = []) = (σ.long i = 0) := propext List.length_eq_zero_iff.symm
@[core_flow] theorem none_reply (i : Nat) : ([] = σ.reply i) = (σ.long i = 0) := (propext eq_comm).trans (reply_none σ i)

@[core_word] theorem reply_size (i : Nat) : (W.size (.reply i)).den σ = (σ.reply i).length := by rw [W.den]; rfl
@[core_word] theorem reply_value (i off : Nat) :
    (W.word (.reply i) off).den σ = read 32 ((σ.reply i).drop off) := by rw [W.den]; rfl
end

end Exec
end Hence.Core
