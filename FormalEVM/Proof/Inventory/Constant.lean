import FormalEVM.Proof.Inventory.Derived

/- A single conserved coordinate is always equal to the total. The runtime
   checks the selector and payment together, then returns a checked literal.
   A nonzero low byte excludes every short calldata prefix. -/
namespace FormalEVM.Proof.Inventory.Constant
open EVM IR.Region DSL.Inventory
set_option maxHeartbeats 1000000

structure Route where
  name : String
  fail : Nat
  resultPC : Nat

def gate (c : Bytes) (tag fail : Nat) :=
  sees c 5 [.lit 4 tag,.op 0x18,.op 0x34,.op 0x17,.lit 1 fail,.op 0x57]

def check (d : Scheme) (cfg : Derived.Config) (c : Bytes) (t : Route) :=
  let m : Entry := ⟨t.name,.read cfg.hidden⟩
  decide (d.slots = [cfg.hidden] ∧ d.methods = [m] ∧ selectorOf m % 256 ≠ 0 ∧ t.resultPC = 16) &&
  header c && reject c t.fail && gate c (selectorOf m) t.fail &&
  Boot.literal c t.resultPC d.total &&
  sees c (Boot.advance t.resultPC d.total) [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3]

variable {d : Scheme} {cfg : Derived.Config} {c : Bytes} {table : Route}

theorem dispatch {tag fail : Nat} (i : Input) (head : header c = true)
    (bad : reject c fail = true) (h : gate c tag fail = true) :
    Path c i {} 35 ⟨if i.value = 0 ∧ sig i = tag then 16 else fail,[],[]⟩ := by
  simp only [gate,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,d,f,⟨k,w⟩,j,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  refine Path.trans (extract head) (extra := 24) ?_
  refine Path.first (Steps.push4 a v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨11,[tag ^^^ sig i],[]⟩) ?_ (by simp) ?_
  · simp only [EVM.step,b]
  refine Path.first (g := 2) (b := ⟨12,[i.value,tag ^^^ sig i],[]⟩) ?_ (by simp) ?_
  · simp only [EVM.step,d]
  refine Path.first (g := 3) (b := ⟨13,[i.value ||| (tag ^^^ sig i)],[]⟩) ?_ (by simp) ?_
  · simp only [EVM.step,f]
  refine Path.first (Steps.push1 k w) (by simp) ?_
  refine Path.first (Steps.conditional j valid) (by simp) ?_
  simp only [Nat.or_eq_zero_iff,Proof.xor_zero,eq_comm (a := tag)]
  exact .refl _

theorem run (ok : d.Valid) (bytes : check d cfg c table = true) :
    Refines d (Derived.rep d cfg) c := by
  intro i e s st ev model
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at bytes
  obtain ⟨⟨⟨⟨⟨⟨slots,methods,nz,pc⟩,head⟩,bad⟩,gateCode⟩,literal⟩,send⟩ := bytes
  let m : Entry := ⟨table.name,.read cfg.hidden⟩
  have one (j : Entry) (h : j ∈ d.methods) : j = m := by simpa [methods,m] using h
  have pre := dispatch i head bad gateCode
  by_cases matchTag : i.value = 0 ∧ sig i = selectorOf m
  · rw [ite_eq_left matchTag] at pre
    rw [pc] at literal send
    have enough := Compact.fullSelector (i := i) (by rw [matchTag.2]; exact nz)
    have h : Accepts d i m := ⟨by simp [m,methods],matchTag.2,matchTag.1,enough⟩
    have conserved : balance d.slots st = d.total := model.2.1
    have eq : DSL.Inventory.get st cfg.hidden = d.total := by simpa [balance,slots] using conserved
    let fee := 35 + Boot.pushFee d.total + 13
    refine Or.inr ⟨m,h,fun j a => one j a.1,readOutcome (DSL.Inventory.get st cfg.hidden),
      st,s,⟨fee,fee⟩,fun _ _ => DSL.Inventory.read ok h.1 ev.1 model.2.1,
      model,⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,Or.inl ⟨_,rfl⟩,?_⟩
    intro gas
    rw [eq]
    obtain ⟨tail,halt⟩ := sendWithTail (i := i) (tail := []) (v := d.total) (by simp) send
    have path := (pre.trans (Boot.push literal (by simp))).trans tail
    exact Storage.stop (Storage.Path.ofPure path) (Storage.step_halt halt) gas
  · rw [ite_eq_right matchTag] at pre
    refine Or.inl ⟨?_,40,abort bad (by simp) (Storage.Path.ofPure pre)⟩
    intro j h
    exact matchTag ⟨h.2.2.1,h.2.1.trans (congrArg selectorOf (one j h.1))⟩

theorem compact {raw : List Nat} {creation runtime : Bytes}
    (src : Translation raw d) (valid : Derived.Valid d cfg)
    (boot : Boot.checked (Derived.physical d cfg) cfg.slot creation runtime = true)
    (methods : check d cfg runtime table = true) :
    Certified raw d (Derived.rep d cfg) creation runtime :=
  certify src (fun addr access =>
      ⟨Boot.cost (Derived.physical d cfg) cfg.slot runtime addr access,
       Boot.post (Derived.physical d cfg) cfg.slot addr access,Derived.models src.valid valid addr access,
       fun sender value gas => Boot.runFresh boot sender addr value gas access
         (Derived.fresh src.valid valid addr access)⟩)
    (run src.valid methods) (Derived.refresh d cfg) (fun _ _ h => h.2.1)

end FormalEVM.Proof.Inventory.Constant
