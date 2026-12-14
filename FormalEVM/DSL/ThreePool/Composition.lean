import FormalEVM.DSL.ThreePool.Tokens

namespace FormalEVM.DSL.ThreePool.Tokens
open CurveLP

abbrev Ledger := Nat → Option State
abbrev Logs := List (Nat × String × List Nat)

def put (l : Ledger) (a : Nat) (s : State) : Ledger :=
  fun k => if k = a then some s else l k

def Installed (l : Ledger) : Prop := ∀ a s, l a = some s → Valid s

def response (o : Outcome) : Fixed.Reply :=
  match o.result with
  | .success n => .returned [n]
  | .failure _ => .reverted

def logs (a : Nat) (o : Outcome) : Logs := o.logs.map (a,·)

/-- No external observations are trusted. The evidence identifies which
    contract answered and includes the precise reply expected by the parent. -/
inductive Realized (caller : Nat) : Ledger → Fixed.Transcript → Ledger → Logs → Prop where
  | nil (l) : Realized caller l [] l []
  | cons {l next : Ledger} {req : Fixed.Request} {op : Op} {s t : State}
      {o : Outcome} {tail : Fixed.Transcript} {events : Logs}
      (installed : l req.target = some s) (valid : decode req = some op)
      (allowed : Admits s caller req o t)
      (rest : Realized caller (put l req.target t) tail next events) :
      Realized caller l ((req,response o) :: tail) next (logs req.target o ++ events)

def check (caller : Nat) (l : Ledger) : Fixed.Transcript → Option (Ledger × Logs)
  | [] => some (l,[])
  | (req,r) :: tail => do
    let s ← l req.target
    let op ← decode req
    let (o,t) := op.result s caller
    guard (r = response o)
    let (next,events) ← check caller (put l req.target t) tail
    return (next,logs req.target o ++ events)

variable {caller a : Nat} {s : State} {l next : Ledger} {steps : Fixed.Transcript} {events : Logs}

theorem Installed.put (valid : Installed l) (h : Valid s) : Installed (Tokens.put l a s) := by
  intro k t hit
  unfold Tokens.put at hit
  split at hit
  · cases Option.some.inj hit
    exact h
  · exact valid k t hit

theorem sound (who : caller < 2^160) (valid : Installed l)
    (ok : check caller l steps = some (next,events)) :
    Realized caller l steps next events ∧ Installed next := by
  induction steps generalizing l events with
  | nil =>
    cases Option.some.inj ok
    exact ⟨.nil _,valid⟩
  | cons p tail ih =>
    rcases p with ⟨req,r⟩
    cases hs : l req.target with
    | none => simp [check,hs] at ok
    | some s =>
      cases hd : decode req with
      | none => simp [check,hs,hd] at ok
      | some op =>
        have v := valid _ _ hs
        have vok := valid.put (a := req.target) (op.preserves v caller)
        have spec := (admitted v who hd (o := (op.result s caller).1)
          (t := (op.result s caller).2)).mpr rfl
        cases hr : check caller (put l req.target (op.result s caller).2) tail with
        | none => simp [check,hs,hd,hr,guard] at ok
        | some z =>
          rcases z with ⟨n,more⟩
          by_cases eq : r = response (op.result s caller).1
          case neg => simp [check,hs,hd,hr,guard,eq] at ok; cases ok
          simp [check,hs,hd,hr,guard,eq] at ok
          subst r
          obtain ⟨rfl,rfl⟩ := ok
          have h := ih vok hr
          exact ⟨.cons hs hd spec h.1,h.2⟩

theorem complete (who : caller < 2^160) (valid : Installed l)
    (h : Realized caller l steps next events) :
    check caller l steps = some (next,events) := by
  induction h with
  | nil => rfl
  | @cons l next req op s t o tail events hs hd spec _ ih =>
    have v := valid _ _ hs
    have eq := (admitted v who hd).mp spec
    have post : Valid t := by simpa [← eq] using op.preserves v caller
    simp [check,hs,hd,← eq,ih (valid.put post),guard]

end FormalEVM.DSL.ThreePool.Tokens
