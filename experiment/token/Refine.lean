import token.Ledger

namespace Fixed
open Dispatch (M flag)
open ERC20 (supply unlimited)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem same (x y : Nat) : (x ^^^ y = 0) ↔ x = y := by
  constructor
  · intro h
    have w := congrArg (· ^^^ y) h
    simpa [Nat.xor_assoc] using w
  · rintro rfl; exact Nat.xor_self _

theorem safeSub {n x : Nat} (hn : n ≤ x) (hx : x < M) : sub256 x n = x - n := by
  unfold sub256
  rw [show x+M-n = M+(x-n) by omega, Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

variable {u : List Nat} {e : Env} {st : Store} {b : Book} {s d n : Nat}

theorem pay_raw (sep : Separated e.hash u) (w : Well u b) (hs : s ∈ u) (hd : d ∈ u)
    (ws : Writes)
    (readS : commit (key e.hash) st ws (B e.hash s) = bal b s)
    (readD : commit (key e.hash) st ws (B e.hash d) = bal b d) :
    movement e (commit (key e.hash) st ws) s d n =
      realize e.hash st (payment e b s d n ws) := by
  unfold movement
  simp only [readS, payment, same]
  by_cases dz : d = 0
  · simp [dz,flag,realize,invalidReceiver]
  by_cases nz : n = 0
  · cases he : e.static <;> simp [dz,nz,flag,he,emitMove,realize,deltasOf]
  by_cases low : bal b s < n
  · simp [flag,dz,nz,low,realize,insufficientBalance]
  by_cases eq : s = d
  · subst s; cases he : e.static <;> simp [flag,dz,nz,low,he,emitMove,realize,deltasOf]
  have diff : B e.hash d ≠ B e.hash s := by
    intro h
    exact eq (Slot.balance.inj (sep (.balance s) (.balance d) hs hd h.symm))
  have le := two_le b hs hd eq
  rw [w.total] at le
  have fits : supply < M := by decide
  have sub := safeSub (Nat.le_of_not_lt low) (show bal b s < M by omega)
  have add : (bal b d+n)%M = bal b d+n := Nat.mod_eq_of_lt (by omega)
  have rd : put (commit (key e.hash) st ws) (B e.hash s) (bal b s - n) (B e.hash d) = bal b d :=
    (ite_eq_right diff).trans readD
  cases he : e.static <;>
    simp [flag,dz,nz,low,eq,he,emitMove,realize,deltasOf,sub,rd,add] <;>
    simp [commit,List.foldl_append,key]

theorem transfer_body (sep : Separated e.hash u) (rep : Represents e.hash u st b)
    (w : Well u b) (c : Covers u e.caller (.transfer (e.input.load 4) (e.input.load 36))) (r : Nat) :
    body e st 694 [r] = realize e.hash st (spec e b (.transfer (e.input.load 4) (e.input.load 36))) := by
  rw [transfer_raw]
  by_cases z : e.caller = 0
  · simp [flag,z,spec,realize,invalidSender]
  simp only [flag,z,ite_false,ite_true,spec]
  exact pay_raw sep w c.1 c.2 [] (rep (.balance e.caller) c.1) (rep (.balance (e.input.load 4)) c.2)

theorem approve_body (e : Env) (st : Store) (b : Book) (r : Nat) :
    body e st 440 [r] = realize e.hash st (spec e b (.approve (e.input.load 4) (e.input.load 36))) := by
  rw [approve_raw]
  by_cases h : e.caller = 0
  · simp [flag,h,spec,realize,invalidApprover]
  by_cases g : e.input.load 4 = 0
  · simp [flag,h,g,spec,realize,invalidSpender]
  cases hs : e.static <;> simp [flag,h,g,hs,spec,realize,commit,key]

theorem from_body (sep : Separated e.hash u) (rep : Represents e.hash u st b)
    (w : Well u b) (c : Covers u e.caller (.transferFrom (e.input.load 4) (e.input.load 36) (e.input.load 68))) (r : Nat) :
    body e st 572 [r] =
    realize e.hash st (spec e b (.transferFrom (e.input.load 4) (e.input.load 36) (e.input.load 68))) := by
  rw [from_raw]
  simp only [spec]
  generalize e.input.load 4 = s, e.input.load 36 = d, e.input.load 68 = n at c ⊢
  obtain ⟨hs,hd,hc⟩ := c
  have ra : st (A e.hash s e.caller) = allow b s e.caller := rep (.allowance s e.caller) ⟨hs,hc⟩
  have noDebit := pay_raw (n := n) (st := st) sep w hs hd [] (rep (.balance s) hs) (rep (.balance d) hd)
  by_cases z : n = 0
  · by_cases os : s = 0
    · simp [flag,z,os,realize,invalidApprover]
    by_cases cs : e.caller = 0
    · simp [flag,z,os,cs,realize,invalidSpender]
    simpa [flag,z,os,cs,spendWrites,commit] using noDebit
  rw [ra]
  by_cases low : allow b s e.caller < n
  · simp [flag,z,low,realize,insufficientAllowance]
  have pos : allow b s e.caller ≠ 0 := by omega
  have os : s ≠ 0 := fun h => pos (w.zeroAllow _ _ (.inl h))
  have cs : e.caller ≠ 0 := fun h => pos (w.zeroAllow _ _ (.inr h))
  have bd := w.bound s e.caller
  have mx : M-1 = unlimited := rfl
  have inf : (M-1-allow b s e.caller = 0) ↔ allow b s e.caller = unlimited := by rw [mx]; omega
  simp only [flag,z,low,os,cs,inf,ite_false,ite_true,spendWrites,false_or]
  by_cases full : allow b s e.caller = unlimited
  · simp [full]
    exact noDebit
  have lt : allow b s e.caller < M := by omega
  have sub := safeSub (Nat.le_of_not_lt low) lt
  cases ts : e.static
  · simp [full,sub]
    have rpt := rep_put sep rep (q := .allowance s e.caller) ⟨hs,hc⟩ (allow b s e.caller-n)
    exact pay_raw (st := st) sep w hs hd [(.allowance s e.caller,allow b s e.caller-n)]
      (rpt (.balance s) hs) (rpt (.balance d) hd)
  · simp [full,z,realize]

def entries : List (Nat × Nat) :=
  [(0xdd62ed3e,343),(0x095ea7b3,440),(0x70a08231,401),(0x313ce567,293),
   (0x06fdde03,249),(0x95d89b41,214),(0x18160ddd,309),(0xa9059cbb,694),(0x23b872dd,572)]

theorem dispatch_entries :
    Dispatch.erc20.plan.ms.map (fun m => (m.sel,m.body)) = entries := by rfl

theorem methods (sep : Separated e.hash u) (rep : Represents e.hash u st b)
    (w : Well u b) (m : Dispatch.Method) (hm : m ∈ Dispatch.erc20.plan.ms)
    (c : Covers u e.caller (parse e.input m.sel)) :
    body e st m.body [e.input.sig] = realize e.hash st (spec e b (parse e.input m.sel)) := by
  have mem := List.mem_map_of_mem (f := fun m : Dispatch.Method => (m.sel,m.body)) hm
  rw [dispatch_entries] at mem
  generalize m.sel = sig, m.body = pc at mem c ⊢
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : st (A e.hash (e.input.load 4) (e.input.load 36)) = allow b (e.input.load 4) (e.input.load 36) :=
      rep (.allowance _ _) c
    rw [allowance_raw,h]; rfl
  · exact approve_body _ _ _ _
  · have h : st (B e.hash (e.input.load 4)) = bal b (e.input.load 4) := rep (.balance _) c
    rw [balance_raw,h]; rfl
  · exact decimals_raw _ _ _
  · exact name_raw _ _ _
  · exact symbol_raw _ _ _
  · exact supply_raw _ _ _
  · exact transfer_body sep rep w c _
  · exact from_body sep rep w c _

theorem exact_call (sep : Separated e.hash u) (rep : Represents e.hash u st b)
    (w : Well u b) (c : Covers u e.caller (decode e.input)) :
    call e st = realize e.hash st (spec e b (decode e.input)) := by
  unfold call
  rw [Dispatch.correct Dispatch.erc20.certified]
  change (match Dispatch.bySelector Dispatch.erc20.plan.ms e.input with
    | .enter pc s => body e st pc s
    | .revert => Out.revert []
    | .invalid => Out.invalid) = _
  unfold decode lookup at c ⊢
  unfold Dispatch.bySelector
  cases he : Dispatch.erc20.plan.ms.find? (fun m => e.input.sig == m.sel) with
  | none => rfl
  | some m =>
    have hm := List.mem_of_find?_eq_some he
    cases hv : Dispatch.valid e.input m with
    | false => simp [hv,spec,realize]
    | true =>
      simp only [he,hv,ite_true] at c ⊢
      exact methods sep rep w m hm c

#print axioms exact_call
end Fixed
