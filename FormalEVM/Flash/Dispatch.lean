import FormalEVM.Flash.EntryPaths
import FormalEVM.Flash.Admission

namespace FormalEVM.Flash
open EVM EVM.Storage
set_option maxRecDepth 12000

def body : Method → Frame
  | .fees => ⟨65,[0],[]⟩
  | .loan => ⟨58,[0,closed],[]⟩
  | .repay => ⟨107,[0,closed],[]⟩

def cost : Method → Nat
  | .fees => 16 + 28 + 33 + 5
  | .loan => 16 + 28 + 33 + 45 + 11
  | .repay => 16 + 55 + 11

def Accepts (lock : Nat) (i : Input) (e : Env) (m : Method) :=
  Decodes m i ∧ Gate lock e.caller m

private theorem matchActive (lock : Nat) (i : Input) (e : Env) (s : State) :
    Plain code i e ⟨76,[lock],[]⟩ s 55
      ⟨if (id .repay = read 4 i.data ∧ 36 ≤ i.data.length ∧ i.value = 0 ∧ e.caller = lock)
        then 101 else 72,[],[]⟩ s := by
  have p := Entry.active i e s lock
  simp only [show read 4 (code.drop 92) = id .repay by decide +kernel,
    List.drop_zero,selector,
    Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero,Nat.not_lt] at p
  exact p

private theorem matchIdle (i : Input) (e : Env) (s : State) :
    Plain code i e ⟨6,[0],[]⟩ s 28
      ⟨if (i.value = 0 ∧ 4 ≤ i.data.length) then 16 else 72,[],[]⟩ s := by
  have p := Entry.idle i e s
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at p
  exact p

private theorem matchRoute (i : Input) (e : Env) (s : State) :
    Plain code i e ⟨16,[],[]⟩ s 33
      ⟨if id .fees = read 4 i.data then 62 else 31,[read 4 i.data],[]⟩ s := by
  have p := Entry.route i e s
  simp only [show read 4 (code.drop 23) = id .fees by decide +kernel,
    List.drop_zero,selector] at p
  exact p

private theorem matchLoan (i : Input) (e : Env) (s : State) :
    Plain code i e ⟨31,[read 4 i.data],[]⟩ s 45
      ⟨if (arg i 4 >>> 160 = 0 ∧ 68 ≤ i.data.length ∧ id .loan = read 4 i.data)
        then 52 else 72,[],[]⟩ s := by
  have p := Entry.how i e s (read 4 i.data)
  simp only [show read 4 (code.drop 32) = id .loan by decide +kernel,
    Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero,Nat.not_lt] at p
  exact p

variable {lock : Nat} {i : Input} {e : Env} {m : Method}

theorem matched (ok : Accepts lock i e m) (s : State) :
    Plain code i e ⟨2,[lock],[]⟩ s (cost m) (body m) s := by
  have a := Entry.phase i e s lock
  obtain ⟨dec,gate⟩ := ok
  cases m with
  | repay =>
    obtain ⟨nz,caller⟩ := gate
    obtain ⟨val,len,sel⟩ := (repay_iff _).mp dec
    have b := matchActive lock i e s
    rw [ite_eq_right nz] at a
    rw [ite_eq_left ⟨sel,len,val,caller⟩] at b
    exact join (join a b) (Entry.lockRepay i e s)
  | fees =>
    change lock = 0 at gate
    subst lock
    obtain ⟨val,len,sel⟩ := (fees_iff _).mp dec
    have b := matchIdle i e s
    have c := matchRoute i e s
    rw [ite_eq_left ⟨val,len⟩] at b
    rw [ite_eq_left sel] at c
    exact join (join (join a b) c) (Entry.fees i e s _)
  | loan =>
    change lock = 0 at gate
    subst lock
    obtain ⟨val,len,sel,clean⟩ := (loan_iff _).mp dec
    have diff : id .fees ≠ read 4 i.data := by rw [←sel]; decide
    have b := matchIdle i e s
    have c := matchRoute i e s
    have d := matchLoan i e s
    rw [ite_eq_left ⟨val,show 4 ≤ i.data.length by omega⟩] at b
    rw [ite_eq_right diff] at c
    rw [ite_eq_left ⟨clean,len,sel⟩] at d
    exact join (join (join (join a b) c) d) (Entry.lockLoan i e s)

theorem missed (no : ∀ m, ¬ Accepts lock i e m) (s : State) :
    ∃ gas, Plain code i e ⟨2,[lock],[]⟩ s gas ⟨75,[0,0],[]⟩ s := by
  have a := Entry.phase i e s lock
  have last := Entry.deny i e s
  by_cases nz : lock = 0
  · subst lock
    have b := matchIdle i e s
    split at b
    next header =>
      have c := matchRoute i e s
      rw [ite_eq_right (fun sel => no .fees ⟨(fees_iff _).mpr
        ⟨header.1,header.2,sel⟩,rfl⟩)] at c
      have d := matchLoan i e s
      rw [ite_eq_right (fun ok => no .loan ⟨(loan_iff _).mpr
        ⟨header.1,ok.2.1,ok.2.2,ok.1⟩,rfl⟩)] at d
      exact ⟨_,join (join (join (join a b) c) d) last⟩
    next => exact ⟨_,join (join a b) last⟩
  · rw [ite_eq_right nz] at a
    have b := matchActive lock i e s
    rw [ite_eq_right (fun ok => no .repay ⟨(repay_iff _).mpr
      ⟨ok.2.2.1,ok.2.1,ok.1⟩,nz,ok.2.2.2⟩)] at b
    exact ⟨_,join (join a b) last⟩

end FormalEVM.Flash
