import FormalEVM.DSL.Examples.LiquidityHistory

namespace FormalEVM.DSL.Examples.Liquidity

/- These rules concern the published specification alone. Clients can
   reconstruct an LP ledger from successful public requests without the
   pool's storage, logs, child calls, prices, or intermediate states. -/
structure LPCall where
  name : String
  args : List Nat
  sender : Nat
  deriving DecidableEq

namespace LPCall

def received (q : LPCall) (who : Nat) : Nat :=
  if q.name = "transfer" then
    if q.args.head? = some who then q.args[1]?.getD 0 else 0
  else if (q.name = "seed" ∨ q.name = "provide") ∧ q.sender = who then
    q.args.head?.getD 0
  else 0

def spent (q : LPCall) (who : Nat) : Nat :=
  if q.sender = who then
    if q.name = "transfer" then q.args[1]?.getD 0
    else if q.name = "remove" then q.args.head?.getD 0 else 0
  else 0

def keeps (q : LPCall) (who : Nat) := q.spent who ≤ q.received who

def noTrade (q : LPCall) := q.name ∉ ["swapA","swapB","buyA","buyB"]

theorem other {q : LPCall} {who : Nat} (h : q.sender ≠ who) : q.keeps who := by
  simp [keeps,spent,h]

theorem self (who m : Nat) :
    (LPCall.mk "transfer" [who,m] who).keeps who := by simp [keeps,spent,received]

end LPCall

variable {s t : State} {who sender m : Nat} {name : String} {args : List Nat}
  {static : Bool} {rs : List Reply} {p : Plan} {qs : List LPCall}

/-- The conservation equation also handles an aliased source and destination. -/
theorem transfer_self (fits : m ≤ U s who) : transfer s who who m = s := by
  funext k
  by_cases atOwner : Key.field "units" who = k
  · subst k
    simpa [transfer,move,credit,replace,U] using Nat.sub_add_cancel fits
  · simp [transfer,move,credit,replace,atOwner]

theorem Success.balance (h : Success s sender name args static rs p t) (pre : Valid s)
    (who : Nat) :
    let q : LPCall := ⟨name,args,sender⟩
    U t who + q.spent who = U s who + q.received who := by
  cases h with
  | seed _ _ empty =>
    have vacant : U s who = 0 := Nat.eq_zero_of_le_zero (empty ▸ pre.limit who)
    simp [LPCall.received,LPCall.spent,U,Liquidity.seed,resize,replace] at vacant ⊢
    simp [vacant]
  | provide =>
    by_cases actor : sender = who <;>
      simp [LPCall.received,LPCall.spent,U,Liquidity.provide,resize,replace,actor]
  | remove _ _ _ _ fits =>
    by_cases actor : sender = who
    · subst sender
      simp [LPCall.received,LPCall.spent,U,Liquidity.remove,resize,replace,Nat.sub_add_cancel
        (show _ ≤ s (.field "units" who) from fits)]
    · simp [LPCall.received,LPCall.spent,U,Liquidity.remove,resize,replace,actor]
  | @transfer dst n _ _ _ _ _ fits =>
    by_cases same : sender = dst
    · subst dst
      rw [transfer_self fits]
      simp [LPCall.received,LPCall.spent]
    by_cases source : sender = who
    · subst sender
      simp [LPCall.received,LPCall.spent,U,Liquidity.transfer,move,credit,replace,Ne.symm same,
        Nat.sub_add_cancel (show n ≤ s (.field "units" who) from fits)]
    by_cases dest : dst = who
    · subst dst
      simp [LPCall.received,LPCall.spent,U,Liquidity.transfer,move,credit,replace,source]
    · simp [LPCall.received,LPCall.spent,U,Liquidity.transfer,move,credit,replace,dest,source]
  | swap d | buy d =>
    cases d <;> simp [LPCall.received,LPCall.spent,V1.Direction.swap,V1.Direction.buy,
      V1.Direction.update,V1.Direction.input,V1.Direction.output,U,credit,replace]
  | read found body =>
    have never : name ∉ ["seed","provide","remove","transfer"] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl) <;> cases found <;> contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at never
    simp [LPCall.received,LPCall.spent,never.1,never.2.1,never.2.2.1,never.2.2.2]

/-- This relation quantifies over all reply witnesses and full DSL
    transitions. Its only visible labels are successful LP requests. -/
inductive Activity : State → List LPCall → State → Prop
  | nil (s : State) : Activity s [] s
  | cons {s t u : State} {q : LPCall} {rest : List LPCall} {rs : List Reply}
      {out : Outcome} {static : Bool} :
      Liquidity.admits q.name {args := q.args,sender := q.sender,read := s,static} rs out t →
      (∃ n, out.result = .success n) → Activity t rest u → Activity s (q::rest) u

namespace Activity

theorem reconcile (h : Activity s qs t) (pre : Valid s) (who : Nat) :
    U t who + (qs.map (·.spent who)).sum = U s who + (qs.map (·.received who)).sum := by
  induction h with
  | nil => rfl
  | @cons s t u q rest rs out static spec ok _ ih =>
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    have head := step.balance pre who
    have tail := ih (step.solved pre).1
    simp only [List.map_cons,List.sum_cons]
    change U t who + q.spent who = U s who + q.received who at head
    omega

end Activity

/-- A public condition on requests, allowing even partial exits and
    outgoing transfers if the holder always retains the chosen lot. -/
def Retained (qs : List LPCall) (who balance lot : Nat) : Prop :=
  ∀ before after, qs = before ++ after →
    lot + (before.map (·.spent who)).sum ≤ balance + (before.map (·.received who)).sum

namespace Retained

variable {balance : Nat}

theorem initial (h : Retained qs who balance m) : m ≤ balance := by
  simpa using h [] qs rfl

theorem rest {q : LPCall} {next : Nat} (h : Retained (q::qs) who balance m)
    (head : next + q.spent who = balance + q.received who) :
    Retained qs who next m := by
  intro before after eq
  have all := h (q::before) after (by rw [eq]; rfl)
  simp only [List.map_cons,List.sum_cons] at all
  omega

theorem passive (own : m ≤ balance) (holds : ∀ q ∈ qs, LPCall.keeps q who) :
    Retained qs who balance m := by
  intro before after eq
  subst qs
  induction before with
  | nil => simpa using own
  | cons q rest ih =>
    have ok : q.spent who ≤ q.received who := holds q (by simp)
    have tail := ih fun x mem => holds x (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons,List.sum_cons]
    omega

end Retained

private theorem rates {q : LPCall} (pre : Valid s)
    (step : Success s q.sender q.name q.args static rs p t) (free : q.noTrade) : Rates s t := by
  obtain ⟨name,args,lp⟩ := q
  change Success s lp name args static rs p t at step
  change name ∉ ["swapA","swapB","buyA","buyB"] at free
  cases step with
  | seed _ _ vacant => exact rates_seed pre _ _ _ vacant
  | provide _ _ _ active => exact rates_provide _ _ active
  | remove => exact rates_remove _ _ _
  | transfer => exact rates_transfer _ _ _ _
  | read => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | swap d | buy d => cases d <;> exact False.elim (free (by decide))

/-- Exact integral amounts for one retained lot. Both are independently
    redeemable in the same call, subject to the pool's positive-sum check. -/
def Claims (s t : State) (m : Nat) : Prop :=
  payout (X s) m (S s) ≤ payout (X t) m (S t) ∧
  payout (Y s) m (S s) ≤ payout (Y t) m (S t)

/-- Passive LP protection for an arbitrary interval, starting at any
    valid specification state. The positive-supply premise at every
    intermediate step is a consequence of retention and conservation. -/
theorem Activity.protect (h : Activity s qs t) (pre : Valid s) (pos : 0 < m)
    (held : Retained qs who (U s who) m) :
    Valid t ∧ m ≤ U t who ∧ NoDilution s t ∧
    ((∀ q ∈ qs, LPCall.noTrade q) → Claims s t m) := by
  induction h with
  | nil => exact ⟨pre,held.initial,.refl _,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  | @cons s t u q rest rs out static spec ok _ ih =>
    have user : q.sender < 2^160 := by simpa [Ty.fits] using spec.2.1
    obtain ⟨_,step,_⟩ := (success_iff pre user).mp ⟨spec,ok⟩
    have next := (step.solved pre).1
    have carry := held.rest (next := U t who) (step.balance pre who)
    have start := Nat.lt_of_lt_of_le pos (Nat.le_trans held.initial (pre.limit who))
    have active := Nat.lt_of_lt_of_le pos (Nat.le_trans carry.initial (next.limit who))
    obtain ⟨final,units,joint,claims⟩ := ih next carry
    refine ⟨final,units,(step.noDilution pre).trans joint active,fun quiet => ?_⟩
    have both := (rates pre step (quiet q (by simp))).claims start active m
    have tail := claims fun x mem => quiet x (List.mem_cons_of_mem _ mem)
    exact ⟨Nat.le_trans both.1 tail.1,Nat.le_trans both.2 tail.2⟩

/-- The two minimum amounts chosen before the interval still work. The
    returned DSL execution includes the exact transfer requests. -/
theorem Activity.redeem {a b : Nat} (h : Activity s qs t) (pre : Valid s)
    (user : who < 2^160) (valid : who ≠ 0) (other : who ≠ 256)
    (pos : 0 < m) (held : Retained qs who (U s who) m)
    (quiet : ∀ q ∈ qs, LPCall.noTrade q)
    (minA : a ≤ payout (X s) m (S s)) (minB : b ≤ payout (Y s) m (S s))
    (payable : 0 < payout (X s) m (S s) + payout (Y s) m (S s))
    (wire : S t < 2^256) (left : X t < 2^256) (right : Y t < 2^256) :
    Liquidity.admits "remove" {sender := who,args := [m,a,b],read := t} V1.replies
      (exiting t who m).toOutcome (remove t who m) := by
  obtain ⟨post,units,_,claims⟩ := h.protect pre pos held
  obtain ⟨betterA,betterB⟩ := claims quiet
  have enough := Nat.le_trans units (post.limit who)
  have fitA := Nat.lt_of_le_of_lt (payout_le enough _) left
  have fitB := Nat.lt_of_le_of_lt (payout_le enough _) right
  have fa := Nat.le_trans minA betterA
  have fb := Nat.le_trans minB betterB
  have result : Success t who "remove" [m,a,b] false V1.replies (exiting t who m) (remove t who m) :=
    .remove (Nat.lt_of_le_of_lt enough wire) (Nat.lt_of_le_of_lt fa fitA) (Nat.lt_of_le_of_lt fb fitB)
      pos units valid other fa fb (Nat.lt_of_lt_of_le payable (Nat.add_le_add betterA betterB)) fitA fitB
  exact ((success_iff post user).mpr ⟨_,result,rfl⟩).1

end FormalEVM.DSL.Examples.Liquidity
