import FormalEVM.Upgrade.Third.Paths
import FormalEVM.DSL.Examples.QuotaReport
import FormalEVM.Upgrade.Rights

namespace FormalEVM.Upgrade.Third
open EVM World.Examples.Quota
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

inductive Request where
  | legacy (method : Method)
  | rebase
  | report
  deriving DecidableEq, Repr

abbrev migration := DSL.Examples.QuotaRebase
abbrev reporting := DSL.Examples.QuotaReport

def Request.methodOf : Request → DSL.Method
  | .legacy m => method m
  | .rebase => migration.methods[0]'(by decide +kernel)
  | .report => reporting.methods[2]'(by decide +kernel)

def Request.id : Request → Nat
  | .legacy m => (header m).sig
  | .rebase => 2937324844
  | .report => 3260853814

theorem binding (r : Request) : r.id = methodID r.methodOf.toSignature.canonical := by
  cases r with
  | legacy m => exact Upgrade.binding m
  | _ => decide +kernel

theorem interfaces :
    migration.methods = [Request.rebase.methodOf] ∧
    reporting.methods.map DSL.Method.toSignature =
      [method .consume, method .available, Request.report.methodOf].map DSL.Method.toSignature :=
  ⟨rfl,rfl⟩

def Request.inputs (r : Request) (i : Input) :=
  (List.range r.methodOf.inputs.length).map (arg i)

def Hits (r : Request) (i : Input) : Prop :=
  i.value = 0 ∧ 4 + 32 * r.methodOf.inputs.length ≤ i.data.length ∧
  read 4 i.data = methodID r.methodOf.toSignature.canonical ∧
  r.methodOf.toSignature.accepts (r.inputs i) = true

theorem legacy_iff {i : Input} {m : Method} : Hits (.legacy m) i ↔ Matches m i := Iff.rfl

theorem unique {i : Input} {r t : Request} (a : Hits r i) (b : Hits t i) : r = t := by
  have h := (a.2.2.1.symm.trans b.2.2.1)
  rw [← binding,← binding] at h
  cases r <;> cases t <;> simp [Request.id] at h ⊢
  all_goals first | exact congrArg _ (Upgrade.unique (legacy_iff.mp a) (legacy_iff.mp b))
                  | exact Upgrade.unique (legacy_iff.mp a) (legacy_iff.mp b)
                  | rename_i m; cases m <;> contradiction

inductive Decision where
  | ok (r : Request)
  | invalid (fee : Nat)
  | nonpayableRebase
  deriving DecidableEq, Repr

def dispatch (i : Input) : Decision :=
  if 269060821 = read 4 i.data then
    if arg i 0 < 2^160 ∧ i.value = 0 ∧ 36 ≤ i.data.length then .ok (.legacy .available) else .invalid 83
  else if 1212101035 = read 4 i.data then
    if i.value = 0 ∧ 36 ≤ i.data.length then .ok (.legacy .consume) else .invalid 83
  else if 2937324844 = read 4 i.data then
    if i.value = 0 then .ok .rebase else .nonpayableRebase
  else if arg i 0 < 2^160 ∧ (i.value = 0 ∧ 36 ≤ i.data.length) ∧ 3260853814 = read 4 i.data
    then .ok .report else .invalid 134


def Request.live : Request → Prop
  | .legacy .setLimit | .legacy .upgrade => False
  | _ => True

theorem report_iff (i : Input) : Hits .report i ↔
    i.value = 0 ∧ 36 ≤ i.data.length ∧ read 4 i.data = 3260853814 ∧ arg i 0 < 2^160 := by
  rw [Hits,← binding]
  simp [Request.id,Request.methodOf,Request.inputs,reporting,DSL.Examples.QuotaReport,
    DSL.Signature.accepts,DSL.Ty.fits]

theorem rebase_iff (i : Input) : Hits .rebase i ↔
    i.value = 0 ∧ 4 ≤ i.data.length ∧ read 4 i.data = 2937324844 := by
  rw [Hits,← binding]
  simp [Request.id,Request.methodOf,Request.inputs,migration,DSL.Examples.QuotaRebase,
    DSL.Signature.accepts]

theorem dispatch_iff (r : Request) (i : Input) :
    dispatch i = .ok r ↔ Hits r i ∧ r.live := by
  have long := fullSelector (i:=i) (sig:=2937324844) (by decide)
  cases r with
  | legacy m =>
    rw [legacy_iff, ← Upgrade.dispatch_iff]
    cases m <;> simp [Request.live,dispatch,Upgrade.dispatch] <;> grind
  | report => simp [report_iff,Request.live,dispatch]; grind
  | rebase => simp [rebase_iff,Request.live,dispatch]; grind

def Located (i : Input) (e : Storage.Env) (s : Storage.State) : Decision → Prop
  | .ok (.legacy .available) => Storage.Plain code i e {} s 83 ⟨84,[arg i 0],[]⟩ s
  | .ok (.legacy .consume) => Storage.Plain code i e {} s 83 ⟨35,[],[]⟩ s
  | .ok .rebase => Storage.Plain code i e {} s 84 ⟨167,[1],[]⟩ s
  | .ok .report => Storage.Plain code i e {} s 137 ⟨140,[1,arg i 0],[]⟩ s
  | .ok _ => False
  | .invalid fee => ∃ stk : List Nat, stk.length ≤ 2 ∧
      Storage.Plain code i e {} s fee ⟨reject,stk,[]⟩ s

  | .nonpayableRebase => ∃ fee t, Storage.Plain code i e {} s fee ⟨reject,[],[]⟩ t

theorem locate (i : Input) (e : Storage.Env) (s : Storage.State) :
    Located i e s (dispatch i) := by
  have r := Paths.routeRead i e s
  rw [List.drop_zero,selector,show read 4 (code.drop 7) = 269060821 by decide +kernel] at r
  unfold dispatch
  split
  next ok =>
    rw [ite_eq_left ok] at r
    have t := Storage.join r (Paths.readEntry _ _ _ _)
    simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,
      Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff,show ¬(2:Nat)^160 = 0 by decide,
      false_or,show read 32 (i.data.drop 4) = arg i 0 from rfl] at t
    split
    next yes => rw [ite_eq_left yes] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[arg i 0],by simp,t⟩
  rename_i bad
  rw [ite_eq_right bad] at r
  have v := Storage.join r (Paths.routeSpend _ _ _ _)
  rw [show read 4 (code.drop 17) = 1212101035 by decide +kernel] at v
  simp only [Proof.xor_zero] at v
  split
  next ok =>
    rw [ite_eq_left ok] at v
    have t := Storage.join v (Paths.spendEntry _ _ _ _)
    simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at t
    split
    next yes => rw [ite_eq_left yes] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[],by decide,t⟩
  rename_i bad
  rw [ite_eq_right bad] at v
  have b := Storage.join v (Paths.more _ _ _ _)
  rw [show read 4 (code.drop 105) = 2937324844 by decide +kernel] at b
  split
  next ok =>
    rw [ite_eq_left ok] at b
    have q := Storage.join (Storage.join b (Paths.rebaseEntry _ _ _ _)) (Paths.rebaseAdmin _ _ _)
    split
    · exact q
    next bad =>
      have d := Storage.join q (Storage.loadStep rfl (by simp))
      have t := Storage.join d (Paths.rebaseCheck _ _ _ _)
      rw [ite_eq_right (fun h => bad (Nat.or_eq_zero_iff.mp h).1)] at t
      exact ⟨_,_,t⟩
  rename_i bad
  rw [ite_eq_right bad] at b
  have t := Storage.join b (Paths.routeReport _ _ _ _)
  rw [show read 4 (code.drop 114) = 3260853814 by decide +kernel] at t
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,Proof.xor_zero,
    Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff,show ¬(2:Nat)^160 = 0 by decide,
    false_or,show read 32 (i.data.drop 4) = arg i 0 from rfl] at t
  split
  next yes =>
    rw [ite_eq_left yes] at t
    exact Storage.join t (Paths.reportAdmin _ _ _ _)
  next bad => rw [ite_eq_right bad] at t; exact ⟨[arg i 0],by simp,t⟩

variable {i : Input} {e : Storage.Env} {st t : Storage.State}
  {fee : Nat} {stk : List Nat}

theorem located {r : Request} (hit : Hits r i) (live : r.live) (e : Storage.Env)
    (st : Storage.State) : Located i e st (.ok r) := by
  rw [← (dispatch_iff _ _).mpr ⟨hit,live⟩]
  exact locate i e st

theorem rejected (small : stk.length ≤ 2)
    (p : Storage.Plain code i e {} st fee ⟨reject,stk,[]⟩ t) (gas : Nat) :
    Storage.run code i e gas st =
      if gas < fee+5 then (.exception,st) else (.done true [] (gas-(fee+5)),st) := by
  have r : Storage.Plain code i e ⟨reject,stk,[]⟩ t 5 ⟨189,0::0::stk,[]⟩ t := by
    refine Storage.first (g := 1) (b := ⟨187,stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨188,0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨189,0::0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    exact .refl _ _
  exact Storage.stop (r := true) (data := []) (Storage.join p r) rfl gas

theorem inactive (bad : ∀ r, Hits r i → ¬r.live) (e : Storage.Env) (st : Storage.State) :
    ∃ cost, ∀ gas, Storage.run code i e gas st =
      if gas < cost then (.exception,st) else (.done true [] (gas-cost),st) := by
  have run := locate i e st
  cases h : dispatch i with
  | ok r =>
    obtain ⟨hit,live⟩ := (dispatch_iff _ _).mp h
    exact False.elim (bad _ hit live)
  | nonpayableRebase =>
    rw [h] at run
    obtain ⟨_,_,p⟩ := run
    exact ⟨_,rejected (by simp) p⟩
  | invalid _ =>
    rw [h] at run
    obtain ⟨stk,small,p⟩ := run
    exact ⟨_,rejected small p⟩

end FormalEVM.Upgrade.Third
