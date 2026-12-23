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
  | .failed => False
  | .returned rs => accepts outs rs = true

instance {outs : List Slot} : (r : Reply) → Decidable (r.Ok outs)
  | .failed => .isFalse id
  | .returned rs => inferInstanceAs (Decidable (accepts outs rs = true))

/-- A creation answered with an address. -/
def Reply.Born : Reply → Prop
  | .returned [a] => a < 2^160
  | _ => False

instance : (r : Reply) → Decidable r.Born
  | .returned [a] => inferInstanceAs (Decidable (a < 2^160))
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
            by_cases lt : a < 2^160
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
    (m : String) (ms : List String) :
    (Step.call target sig es value trust (m :: ms)).run p first c f next =
      given (f.eval c target) (.fail .empty) fun a => given (f.evalAll c es) (.fail .empty) fun vs =>
        given (f.eval c value) (.fail .empty) fun v =>
          if accepts sig.inputs vs then
            if v < 2^256 then
              opened (m :: ms) (.call a v sig vs trust) (fun s r =>
                if r.Ok sig.outputs then
                  next ⟨s,f.env ++ (List.range (flat sig.outputs).length).map r.nth,[],f.logs⟩
                else .fail .empty) (commit p first f.state f.updates)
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

open Classical in
/-- The flow after these answers. Every call must be the one it asks for. No method
was open during them, see `passed` for the others. -/
noncomputable def play : List Heard → Flow → Flow
  | [], f => f
  | x :: xs, .call q none k =>
    if x.during = [] ∧ x.Meets q then play xs (k x.state (x.reply q)) else .stuck
  | _ :: _, .fail why => .fail why
  | _ :: _, _ => .stuck

variable {xs : List Heard} {x : Heard} {ds : List String} {st : State} {mk : Option String}

theorem play_nil {f : Flow} : play [] f = f := by unfold play; rfl

theorem play_done {f : Flow} {r : Outcome} (h : play xs f = .done r) : Follows f xs (.done r) := by
  induction xs generalizing f with
  | nil => rw [play_nil] at h; rw [h]; exact .nil _
  | cons x xs ih =>
    unfold play at h
    split at h
    · next e => cases e
    · next e =>
      cases e
      split at h
      · next sends => exact .call sends.1 sends.2 (ih h)
      · contradiction
    · contradiction
    · contradiction

theorem play_fails {f : Flow} {why : Failure} (h : (play xs f).Fails why) :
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
        obtain ⟨n,g,to,fails⟩ := ih h
        exact ⟨n+1,g,.call sends.1 sends.2 to,fails⟩
      · cases h
    · exact ⟨0,_,.nil _,h⟩
    · cases h

theorem play_asks {f : Flow} {q : Request} {w : Window} {k : State → Reply → Flow}
    (h : play xs f = .call q (some w) k) : Follows f xs (.call q (some w) k) := by
  induction xs generalizing f with
  | nil => rw [play_nil] at h; rw [h]; exact .nil _
  | cons x xs ih =>
    unfold play at h
    split at h
    · next e => cases e
    · next e =>
      cases e
      split at h
      · next sends => exact .call sends.1 sends.2 (ih h)
      · contradiction
    · contradiction
    · contradiction

/-! The same function on flows in normal form. -/

theorem play_fail {why : Failure} : play xs (.fail why) = .fail why := by
  cases xs <;> unfold play <;> rfl
theorem play_ite {q : Prop} [Decidable q] {a b : Flow} :
    play xs (if q then a else b) = if q then play xs a else play xs b := by split <;> rfl

theorem play_named {v : Nat} {k : Nat → Flow} : play xs (Spec.named v k) = Spec.named v fun v => play xs (k v) := rfl

/-- A request that is no creation. -/
theorem meets {ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {q : Request}
    (h : ∀ name ins args v, q ≠ .create name ins args v) {b : World.Kind × Nat × Bytes} (sent : Abi.sent q = some b) :
    (([] : List String) = [] ∧ (⟨a,ok,code,data,[],st,none⟩ : Heard).Meets q) ↔ Agreed a b := by
  have : (⟨a,ok,code,data,[],st,none⟩ : Heard).Meets q ↔ Abi.sent q = some a := by
    cases q with
    | create name ins args v => exact absurd rfl (h name ins args v)
    | call | send => exact ⟨fun x => x.2,fun x => ⟨rfl,x⟩⟩
  rw [this,sent]
  exact ⟨fun x => (Option.some.inj x.2).symm,fun x => ⟨rfl,congrArg some (Eq.symm x)⟩⟩

/-- The created package is the one that the specification names. -/
theorem play_create {v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String} {ins : List Slot}
    {args : List Nat} {k : State → Reply → Flow} :
    play (⟨a,ok,code,data,[],st,some name⟩ :: xs) (.call (.create name ins args v) none k) =
      open Classical in if Agreed a (.call v,0,Abi.encode ins args) then
        if ok = 0 then play xs (k st .failed) else play xs (k st (.returned [ok]))
      else .stuck := by
  rw [play]
  have this : (([] : List String) = [] ∧ (⟨a,ok,code,data,[],st,some name⟩ : Heard).Meets (.create name ins args v)) ↔
      Agreed a (.call v,0,Abi.encode ins args) := ⟨fun x => x.2.2,fun x => ⟨rfl,rfl,x⟩⟩
  by_cases h : Agreed a (.call v,0,Abi.encode ins args)
  · rw [ite_eq_left (this.mpr h),ite_eq_left h]
    unfold Heard.reply; dsimp only
    split <;> rfl
  · rw [ite_eq_right (fun e => h (this.mp e)),ite_eq_right h]

/-- The answers wait until the number is chosen. -/
theorem play_choice {c : Choice} {P : Nat → Prop} {k : Nat → Flow} :
    play xs (Spec.choice c P k) = Spec.choice c P fun n => play xs (k n) := by
  unfold Spec.choice
  split
  · rfl
  · split
    · cases xs <;> unfold play <;> rfl
    · exact play_fail

theorem play_send {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {k : State → Reply → Flow} :
    play (⟨a,ok,code,data,[],st,none⟩ :: xs) (.call (.send t v) none k) =
      open Classical in if Agreed a (.call v,t,[]) then
        if ok = 0 then play xs (k st .failed) else play xs (k st (.returned []))
      else .stuck := by
  rw [play]
  have same := meets (st := st) (a := a) (ok := ok) (code := code) (data := data) (q := .send t v) nofun rfl
  by_cases h : Agreed a (.call v,t,[])
  · rw [ite_eq_left (same.mpr h),ite_eq_left h]
    unfold Heard.reply; dsimp only
    split <;> rfl
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

/-- What an answer means that has to be there. -/
theorem reply_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {k : Reply → Flow}
    (strict : outs.map (·.wire) ≠ [.ack]) {r : Reply}
    (is : Heard.reply ⟨a,ok,code,data,ds,st,mk⟩ (.call t v ⟨name,ins,outs,view,pay⟩ args trust) = r) :
    (if r.Ok outs then k r else .fail .empty) =
      if ok = 0 then .fail .empty else
      if code = 0 ∧ (data.length = 0 ∨ outs = []) then .fail .empty else
      if data.length < 32 * Abi.words outs then .fail .empty else
      if accepts outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))) then
        k (.returned (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))))
      else .fail .empty := by
  have e := is
  unfold Heard.reply at e; dsimp only at e
  have empty : data = [] ↔ data.length = 0 := List.length_eq_zero_iff.symm
  by_cases x : ok = 0
  · rw [ite_eq_left (.inl x)] at e; subst e
    rw [ite_eq_left x]; exact ite_eq_right id
  by_cases b : code = 0 ∧ (data.length = 0 ∨ outs = [])
  · rw [ite_eq_left (.inr ⟨b.1,b.2.imp_left empty.mpr⟩)] at e; subst e
    rw [ite_eq_right x,ite_eq_left b]; exact ite_eq_right id
  rw [ite_eq_right (fun z => z.elim x fun z => b ⟨z.1,z.2.imp_left empty.mp⟩)] at e
  unfold Abi.results at e
  rw [ite_eq_right (fun z => strict z.2.1)] at e
  rw [ite_eq_right x,ite_eq_right b]
  by_cases l : data.length < 32 * Abi.words outs
  · rw [ite_eq_left l] at e
    change Reply.failed = r at e; subst e
    exact (ite_eq_right id).trans (ite_eq_left l).symm
  · rw [ite_eq_right l] at e
    change Reply.returned _ = r at e; subst e
    exact Eq.trans (ite_congr rfl (fun _ => rfl) fun _ => rfl) (ite_eq_right l).symm

/-- An acknowledgement may be missing if there is code. -/
theorem reply_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {k : Reply → Flow} {r : Reply}
    (is : Heard.reply ⟨a,ok,code,data,ds,st,mk⟩ (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust) = r) :
    (if r.Ok [⟨out,ty,.ack,none⟩] then k r else .fail .empty) =
      if ok = 0 then .fail .empty else
      if code = 0 ∧ data.length = 0 then .fail .empty else
      if data.length ≠ 0 ∧ data.length < 32 then .fail .empty else
      if accepts [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data] then
        k (.returned [if data.length = 0 then 1 else read 32 data])
      else .fail .empty := by
  have e := is
  unfold Heard.reply at e; dsimp only at e
  have empty : data = [] ↔ data.length = 0 := List.length_eq_zero_iff.symm
  by_cases x : ok = 0
  · rw [ite_eq_left (.inl x)] at e; subst e
    rw [ite_eq_left x]; exact ite_eq_right id
  by_cases b : code = 0 ∧ data.length = 0
  · rw [ite_eq_left (.inr ⟨b.1,.inl (empty.mpr b.2)⟩)] at e; subst e
    rw [ite_eq_right x,ite_eq_left b]; exact ite_eq_right id
  rw [ite_eq_right (fun z => z.elim x fun z => b ⟨z.1,empty.mp (z.2.resolve_right (by nofun))⟩)] at e
  unfold Abi.results at e
  rw [ite_eq_right x,ite_eq_right b]
  by_cases z : data.length = 0
  · have : data = [] := List.length_eq_zero_iff.mp z
    subst this
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩] at e
    change Reply.returned [1] = r at e; subst e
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
    change Reply.failed = r at e; subst e
    exact (ite_eq_right id).trans (ite_eq_left ⟨z,l⟩).symm
  · rw [ite_eq_right l] at e
    change Reply.returned _ = r at e; subst e
    exact Eq.trans (ite_congr rfl (fun _ => rfl) fun _ => rfl) (ite_eq_right (fun x => l x.2)).symm

theorem play_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {k : Reply → Flow}
    (strict : outs.map (·.wire) ≠ [.ack]) :
    play (⟨a,ok,code,data,[],st,none⟩ :: xs) (.call (.call t v ⟨name,ins,outs,view,pay⟩ args trust) none
      fun _ r => if r.Ok outs then k r else .fail .empty) =
      open Classical in if Agreed a (if view then .staticCall else .call v,t,
          EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args) then
        if ok = 0 then .fail .empty else
        if code = 0 ∧ (data.length = 0 ∨ outs = []) then .fail .empty else
        if data.length < 32 * Abi.words outs then .fail .empty else
        if accepts outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))) then
          play xs (k (.returned (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i))))))
        else .fail .empty
      else .stuck := by
  rw [play]
  have same := meets (st := st) (a := a) (ok := ok) (code := code) (data := data)
    (q := .call t v ⟨name,ins,outs,view,pay⟩ args trust) nofun
    (b := (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) rfl
  by_cases h : Agreed a (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)
  · rw [ite_eq_left (same.mpr h),ite_eq_left h,reply_call strict rfl]
    simp only [play_ite,play_fail]
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

theorem play_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {k : Reply → Flow} :
    play (⟨a,ok,code,data,[],st,none⟩ :: xs) (.call (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust) none
      fun _ r => if r.Ok [⟨out,ty,.ack,none⟩] then k r else .fail .empty) =
      open Classical in if Agreed a (if view then .staticCall else .call v,t,
          EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args) then
        if ok = 0 then .fail .empty else
        if code = 0 ∧ data.length = 0 then .fail .empty else
        if data.length ≠ 0 ∧ data.length < 32 then .fail .empty else
        if accepts [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data] then
          play xs (k (.returned [if data.length = 0 then 1 else read 32 data]))
        else .fail .empty
      else .stuck := by
  rw [play]
  have same := meets (st := st) (a := a) (ok := ok) (code := code) (data := data)
    (q := .call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust) nofun
    (b := (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) rfl
  by_cases h : Agreed a (if view then .staticCall else .call v,t,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)
  · rw [ite_eq_left (same.mpr h),ite_eq_left h,reply_ack rfl]
    simp only [play_ite,play_fail]
  · rw [ite_eq_right (fun e => h (same.mp e)),ite_eq_right h]

/-! ### After a call that left methods open

That the specification came to the end of such a call is known, so nothing before it
has to be shown again. What it tested on the way becomes a fact. -/

/-- `Q` holds of what remains of the flow after these answers. Where the flow ends
before them, nothing is claimed. -/
noncomputable def passed (Q : Flow → Prop) : List Heard → Flow → Prop
  | [], f => Q f
  | x :: xs, .call q _ k => passed Q xs (k x.state (x.reply q))
  | _ :: _, _ => True

theorem passed_sound {Q : Flow → Prop} {f : Flow} (h : passed Q xs f) : Passed xs Q f := by
  intro g to
  induction to with
  | nil => exact h
  | call _ _ _ ih | window _ _ _ _ ih => exact ih h

section
variable {Q : Flow → Prop}

theorem passed_nil {f : Flow} : passed Q [] f = Q f := rfl
theorem passed_fail {why : Failure} : passed Q (x :: xs) (.fail why) = True := rfl
theorem passed_settle {vs : List Nat} {ls : List Log} {c : Commit} : passed Q (x :: xs) (settle vs ls c) = True := by
  cases c <;> rfl
theorem passed_ite {q : Prop} [Decidable q] {a b : Flow} : passed Q (x :: xs) (if q then a else b) =
    ((q → passed Q (x :: xs) a) ∧ (¬ q → passed Q (x :: xs) b)) := by
  split <;> simp_all
theorem passed_named {v : Nat} {k : Nat → Flow} :
    passed Q (x :: xs) (Spec.named v k) = Spec.named v fun v => passed Q (x :: xs) (k v) := rfl
theorem passed_choice {c : Choice} {R : Nat → Prop} {k : Nat → Flow} :
    passed Q (x :: xs) (choice c R k) = ∀ n, c.Picks R n → passed Q (x :: xs) (k n) := by
  by_cases h : ∃ n, c.Picks R n
  · obtain ⟨n,h⟩ := h
    rw [choice_eq h]
    exact propext ⟨fun a m g => Choice.Picks.unique h g ▸ a,fun a => a n h⟩
  · unfold choice
    rw [dite_eq_right h]
    refine propext ⟨fun _ n g => absurd ⟨n,g⟩ h,fun _ => ?_⟩
    split <;> trivial

theorem passed_send {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {w : Option Window}
    {k : State → Reply → Flow} :
    passed Q (⟨a,ok,code,data,ds,st,mk⟩ :: xs) (.call (.send t v) w k) =
      passed Q xs (if ok = 0 then k st .failed else k st (.returned [])) := by
  change passed Q xs (k st (Heard.reply _ _)) = _
  unfold Heard.reply; dsimp only
  split <;> rfl

theorem passed_call {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String}
    {ins outs : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {w : Option Window}
    {k : State → Reply → Flow} (strict : outs.map (·.wire) ≠ [.ack]) :
    passed Q (⟨a,ok,code,data,ds,st,mk⟩ :: xs) (.call (.call t v ⟨name,ins,outs,view,pay⟩ args trust) w
      fun s r => if r.Ok outs then k s r else .fail .empty) = passed Q xs (
        if ok = 0 then .fail .empty else
        if code = 0 ∧ (data.length = 0 ∨ outs = []) then .fail .empty else
        if data.length < 32 * Abi.words outs then .fail .empty else
        if accepts outs (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))) then
          k st (.returned (Abi.values (flat outs) ((List.range (Abi.words outs)).map fun i => read 32 (data.drop (32*i)))))
        else .fail .empty) :=
  congrArg (passed Q xs) (reply_call (k := k st) strict rfl)

theorem passed_ack {t v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name out : String}
    {ty : Ty} {ins : List Slot} {view pay : Bool} {args : List Nat} {trust : Trust} {w : Option Window}
    {k : State → Reply → Flow} :
    passed Q (⟨a,ok,code,data,ds,st,mk⟩ :: xs) (.call (.call t v ⟨name,ins,[⟨out,ty,.ack,none⟩],view,pay⟩ args trust) w
      fun s r => if r.Ok [⟨out,ty,.ack,none⟩] then k s r else .fail .empty) = passed Q xs (
        if ok = 0 then .fail .empty else
        if code = 0 ∧ data.length = 0 then .fail .empty else
        if data.length ≠ 0 ∧ data.length < 32 then .fail .empty else
        if accepts [⟨out,ty,.ack,none⟩] [if data.length = 0 then 1 else read 32 data] then
          k st (.returned [if data.length = 0 then 1 else read 32 data])
        else .fail .empty) :=
  congrArg (passed Q xs) (reply_ack (k := k st) rfl)

theorem passed_create {v ok code : Nat} {a : World.Kind × Nat × Bytes} {data : Bytes} {name : String} {ins : List Slot}
    {args : List Nat} {w : Option Window} {k : State → Reply → Flow} :
    passed Q (⟨a,ok,code,data,ds,st,mk⟩ :: xs) (.call (.create name ins args v) w k) =
      passed Q xs (if ok = 0 then k st .failed else k st (.returned [ok])) := by
  change passed Q xs (k st (Heard.reply _ _)) = _
  unfold Heard.reply; dsimp only
  split <;> rfl

/-- The commit before the call is over, and what it gave does not matter any more. -/
theorem passed_opened {ms : List String} {q : Request} {k : State → Reply → Flow} {c : Commit} :
    passed Q (x :: xs) (opened ms q k c) = ((∃ t, c = .ok t) → passed Q (x :: xs) (.call q none k)) := by
  cases c with
  | ok t => exact propext ⟨fun h _ => h,fun h => h ⟨t,rfl⟩⟩
  | fail | stuck => exact propext ⟨fun _ ⟨_,h⟩ => (nomatch h),fun _ => trivial⟩

theorem named_intro {v : Nat} {k : Nat → Prop} (h : ∀ x, x = v → k x) : Spec.named v k := h v rfl
end

theorem born_failed : Reply.failed.Born = False := rfl
theorem born_returned {a : Nat} : (Reply.returned [a]).Born = (a < 2^160) := rfl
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
