import Hence.IR.Auto.Upgrade

namespace Hence.IR.Auto
open EVM

/-- Decoding any derived field must ignore warmth, transient data,
    logs and refunds. Arbitrary functions in a layout need this proof. -/
def Durable : Layout → Prop
  | [] => True
  | (_, .direct _) :: rest | (_, .low _ _) :: rest | (_, .bank _) :: rest
  | (_, .wide _ _) :: rest => Durable rest
  | (_, .derived f) :: rest =>
      (∀ a b : Storage.State, a.current = b.current → f a = f b) ∧ Durable rest

variable {d : DSL.Contract} {l : Layout} {s t : Storage.State} {code : Bytes}

theorem Durable.same (ok : Durable l) (reset : s.current = t.current) :
    state l s = state l t := by
  funext k
  cases k with
  | scalar x =>
    induction l with
    | nil => rfl
    | cons item rest ih =>
      obtain ⟨y,h⟩ := item
      by_cases eq : x = y
      · subst y
        cases h with
        | direct n | low n _ | bank n | wide n _ => simp [state,List.lookup,reset]
        | derived f =>
          have stable := (show (∀ a b : Storage.State, a.current = b.current → f a = f b) ∧
            Durable rest from ok).1
          simp [state,List.lookup,stable s t reset]
      · have tail : Durable rest := by
          cases h <;> simp only [Durable] at ok <;> first | exact ok | exact ok.2
        have different : (x == y) = false := by simp [eq]
        simpa [state,List.lookup,different] using ih tail
  | field _ _ => simp [state,reset]
  | relation _ _ _ => rfl

theorem Ready.reset (h : Ready d l s) (stable : Durable l)
    (same : s.current = t.current) : Ready d l t := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [Storage.State.Valid,same] using h.1.1
  · rw [← stable.same same]; exact h.1.2
  · simpa only [Vacant,same] using h.2

/-- Sequences may cross transaction boundaries. The transient parts
    can change arbitrarily between calls, even just before migration. -/
inductive Transactions (code : Bytes) (start : Storage.State) : Storage.State → Prop where
  | nil : Transactions code start start
  | boundary {last next} :
      Transactions code start last → last.current = next.current → Transactions code start next
  | call {prev} (i : Input) (e : Storage.Env) (gas : Nat) :
      Transactions code start prev → e.Valid → Transactions code start (Storage.run code i e gas prev).2

theorem History.transactions (history : History code s t) : Transactions code s t := by
  induction history with
  | nil => exact .nil
  | next i e gas _ valid ih => exact .call i e gas ih valid

theorem Runtime.transactions (v : Runtime d l code) (stable : Durable l) (ok : Ready d l s)
    (steps : Transactions code s t) : Ready d l t := by
  induction steps with
  | nil => exact ok
  | boundary _ same ih => exact ih.reset stable same
  | call i e gas _ valid ih => exact v.ready i gas valid ih

end Hence.IR.Auto
