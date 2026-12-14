import FormalEVM.IR.Ledger.Portions
import FormalEVM.LP.Meaning
import FormalEVM.DSL.Ledger.Distribute

/- Each addition reads the changed storage and proves its own range from a
   partial field total. No test or proof obligation for distinct addresses. -/
namespace FormalEVM.IR.Ledger.Allocate
open EVM Region DSL.Ledger
open Token (arg)
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

variable {c : Bytes} {i : Input} {e : Storage.Env} {st u : Storage.State}
  {g pc cap off a b n : Nat} {live : LP.Scope} {s : DSL.State}

theorem update (rep : LP.Represents live u s) (addr : a < 2^160) (e : Storage.Env) (n : Nat) :
    LP.Represents live ((u.touch (LP.units a)).store e (LP.units a) n)
      (DSL.replace s (.field "units" a) n) := by
  constructor
  · rw [Storage.State.store_other _ _ (show 1 ≠ LP.units a by unfold LP.units;omega)]
    exact rep.total
  · intro x hx
    by_cases same : x = a
    · subst x
      rw [Storage.State.store_at]
      simp [DSL.LP.balance,DSL.replace]
    · rw [Storage.State.store_other _ _ (show LP.units x ≠ LP.units a by simpa [LP.units] using same)]
      change u.current (LP.units x) = _
      simpa [DSL.LP.balance,DSL.replace,Ne.symm same] using rep.funds x hx
  · intro x y xy
    rw [Storage.State.store_other _ _ (Ne.symm (LP.distinct addr x y))]
    exact rep.limits x y xy

theorem debit (rep : LP.Represents live u s) (addr : a < 2^160) (e : Storage.Env) (n : Nat) :
    LP.Represents live (LP.debited u e a n) (Distribute.debit s a n) := by
  rw [LP.debited,rep.funds a addr]
  exact update rep addr _ _

def credit (c : Bytes) (pc off : Nat) :=
  sees c pc [.lit 1 off,.op 0x35,.lit 1 2,.op 1,.op 0x80,.op 0x54,.op 0x82,.op 1,.op 0x90,.op 0x55]

theorem creditPath (h : credit c pc off = true) (rw : e.static = false)
    (ha : arg i off < 2^160) (rep : LP.Represents live u s)
    (tot : DSL.FieldTotal (Distribute.give s (arg i off) a) "units" g) (small : g < modulus)
    (p : Reached c i e st cap ⟨pc,[a,b],[]⟩ u) :
    Reached c i e st (cap+24224) ⟨pc+12,[a,b],[]⟩ (LP.credited u e (arg i off) a) ∧
      LP.Represents live (LP.credited u e (arg i off) a) (Distribute.give s (arg i off) a) := by
  simp only [credit,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h,v⟩,r,⟨d,t⟩,m,f,l,w,y,z,j,_⟩ := h
  let k := LP.units (arg i off)
  have pre : Path c i ⟨pc,[a,b],[]⟩ 15 ⟨pc+7,[k,k,a,b],[]⟩ := by
    refine Path.first (Proof.Steps.push1 h v) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+3,[arg i off,a,b],[]⟩) ?_ (by simp) ?_
    · simp only [step,r,arg]
    refine Path.first (Proof.Steps.push1 d t) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+6,[k,a,b],[]⟩) ?_ (by simp) ?_
    · simp only [step,m,LP.unitKey ha,k]
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,f]
    rfl
  have add : a + u.current k < modulus := by
    rw [show u.current k = _ from rep.funds _ ha, Nat.add_comm]
    simpa [DSL.LP.balance,Distribute.give,DSL.credit,DSL.replace] using
      Nat.lt_of_le_of_lt (tot.bound (arg i off)) small
  have post : Path c i ⟨pc+8,[u.current k,k,a,b],[]⟩ 9 ⟨pc+11,[k,a+u.current k,a,b],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+9,[a,u.current k,k,a,b],[]⟩) ?_ (by simp) ?_
    · simp only [step,w];rfl
    refine Path.first (g := 3) (b := ⟨pc+10,[a+u.current k,k,a,b],[]⟩) ?_ (by simp) ?_
    · simp only [step,y,Nat.mod_eq_of_lt add]
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,z]
    rfl
  have q := (p.fixed (Storage.Path.ofPure pre)).load l (by simp)
  refine ⟨(q.fixed (Storage.Path.ofPure post)).store j rw (by simp),?_⟩
  rw [LP.credited,rep.funds _ ha,Nat.add_comm]
  exact update rep ha _ _

def check (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x80,.op 0x91,.op 3] && credit c (pc+3) 4 && sees c (pc+15) [.op 0x90] &&
    credit c (pc+16) 36

def paid (u : Storage.State) (e : Storage.Env) (i : Input) (n : Nat) :=
  LP.credited (LP.credited (LP.debited u e e.caller (arg i 68)) e (arg i 4) (arg i 68-n)) e
    (arg i 36) n

theorem path (h : check c pc = true) (rw : e.static = false) (src : e.caller < 2^160)
    (ha : arg i 4 < 2^160) (hb : arg i 36 < 2^160)
    (rep : LP.Represents live st s) (v : DSL.LP.Valid s)
    (funds : arg i 68 ≤ DSL.LP.balance s e.caller) (small : n ≤ arg i 68)
    (p : Reached c i e st cap ⟨pc,[n,arg i 68],[]⟩ (LP.debited st e e.caller (arg i 68))) :
    Reached c i e st (cap+48460) ⟨pc+28,[n,arg i 68-n],[]⟩ (paid st e i n) ∧
      LP.Represents live (paid st e i n)
        (Distribute.settled s e.caller (arg i 4) (arg i 36) (arg i 68) n) := by
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d,t,f,_⟩,a⟩,w,_⟩,b⟩ := h
  let x := arg i 68
  have split : Path c i ⟨pc,[n,x],[]⟩ 9 ⟨pc+3,[x-n,n],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+1,[n,n,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,d];rfl
    refine Path.first (g := 3) (b := ⟨pc+2,[x,n,n],[]⟩) ?_ (by simp) ?_
    · simp only [step,t];rfl
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,f,LP.subWord (v := x) (read_lt 32 _) small]
  have swap : Path c i ⟨pc+15,[x-n,n],[]⟩ 3 ⟨pc+16,[n,x-n],[]⟩ := by
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,w];rfl
  obtain ⟨q,mid⟩ := creditPath a rw ha (debit rep src _ _)
    (Distribute.first v funds small _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.fits)
    (p.fixed (Storage.Path.ofPure split))
  have after := Distribute.valid (a := arg i 4) (b := arg i 36) v funds small
  exact creditPath b rw hb mid after.issued after.fits (q.fixed (Storage.Path.ofPure swap))

end FormalEVM.IR.Ledger.Allocate
