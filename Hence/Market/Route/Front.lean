import Hence.Market.Layout
import Hence.Market.Route.Order
import Hence.Market.RouteEntryPaths
import Hence.World.GateWrites

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange (Exact)
open DSL.Exchange.Full.Route (Market)
open Peer (word)
open Paths
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

variable (k : Kind) (d : Snapshot)

private theorem gate (sig : Nat) : ReadPath code d ⟨k.pc,[sig],[]⟩ 29
    ⟨if k.size ≤ d.input.data.length ∧ d.input.value = 0 then k.pc+11 else 63,[],[]⟩ := by
  refine plain fun e s _ => ?_
  obtain ⟨m,w,t⟩ := k
  cases w <;> cases t <;> cases m
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateTSI d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateESI d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateTTI d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateETI d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateTSO d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateESO d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateTTO d.input e s sig
  · simpa only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] using! gateETO d.input e s sig

variable (m : Market) (w : Exact)

private theorem swapPath : let a := Kind.mk m w false;
    ReadPath code d ⟨a.pc+11,[],[]⟩ 30
      ⟨if word d.input 132 < 2^160 then a.lock else 63,[word d.input 132,d.caller],[]⟩ := by
  refine plain fun e s caller => ?_
  simp only [← caller,← clean_address]
  cases w <;> cases m
  · exact tokenSwapI _ _ _
  · exact exchangeSwapI _ _ _
  · exact tokenSwapO _ _ _
  · exact exchangeSwapO _ _ _

private theorem recipientPath : let a := Kind.mk m w true;
    ReadPath code d ⟨a.pc+11,[],[]⟩ 28
      ⟨if word d.input 132 < 2^160 then a.pc+21 else 63,[word d.input 132],[]⟩ := by
  refine plain fun e s _ => ?_
  simp only [← clean_address]
  cases w <;> cases m
  · exact tokenRecipientI _ _ _
  · exact exchangeRecipientI _ _ _
  · exact tokenRecipientO _ _ _
  · exact exchangeRecipientO _ _ _

private theorem selfPath (r : Nat) : ReadPath code d ⟨Layout.Path.duplicateI.start+offset w,[r],[]⟩ 21
    ⟨if d.owner = r then 63 else Layout.Path.selfCheckI.stop+offset w,[r],[]⟩ := by
  have dup : ReadPath code d ⟨Layout.Path.duplicateI.start+offset w,[r],[]⟩ 3 ⟨Layout.Path.duplicateI.stop+offset w,[r,r],[]⟩ := by
    refine plain fun e s _ => ?_
    cases w
    · exact duplicateI _ _ _ _
    · exact duplicateO _ _ _ _
  have addr := ReadPath.address (d:=d) (c:=code) (pc:=Layout.Path.duplicateI.stop+offset w)
    (m:=[]) (xs:=[r,r]) (by cases w <;> decide +kernel) (by simp)
  refine (dup.trans addr).trans (h:=16) (plain ?_)
  intro e s _
  cases w
  · exact selfCheckI _ _ _ _ _
  · exact selfCheckO _ _ _ _ _

private theorem targetPath (r : Nat) : let a := Kind.mk m w true;
    ReadPath code d ⟨a.lock-10,[r],[]⟩ 28
      ⟨if word d.input 164 < 2^160 then a.lock else 63,[word d.input 164,r],[]⟩ := by
  refine plain fun e s _ => ?_
  simp only [← clean_address]
  cases w <;> cases m
  · exact tokenAssetI _ _ _ _
  · exact exchangeTargetI _ _ _ _
  · exact tokenAssetO _ _ _ _
  · exact exchangeTargetO _ _ _ _

def Kind.fee (a : Kind) :=
  if a.transfer then if a.market = .exchange then 106 else 85 else 59

/-- Price through the last guard actually reached (exclusive of REVERT).
    A short request, dirty recipient, and self-recipient exit earlier. -/
def Kind.frontFee (a : Kind) (d : Snapshot) : Nat :=
  if a.size ≤ d.input.data.length ∧ d.input.value = 0 then
    if a.transfer then
      if word d.input 132 < 2^160 then
        if a.market = .exchange ∧ d.owner = word d.input 132 then 78 else a.fee
      else 57
    else a.fee
  else 29

/-- All four ABI layouts, including the self-recipient rule that only
    applies to direct exchanges, stop before the first transient write. -/
inductive Front (a : Kind) (x : Snapshot) (sig : Nat) : Prop where
  | passed (ok : a.Ready x)
      (path : ReadPath code x ⟨a.pc,[sig],[]⟩ a.fee (a.hit x))
  | denied (off : ¬ a.Ready x) {gas : Nat} {xs : List Nat}
      (fee : gas = a.frontFee x) (bound : gas ≤ a.fee) (room : xs.length ≤ 2)
      (path : ReadPath code x ⟨a.pc,[sig],[]⟩ gas ⟨63,xs,[]⟩)

private theorem transferLast {a : Kind} {sig : Nat} (tr : a.transfer = true)
    (paid : a.frontFee d = a.fee)
    (pre : ReadPath code d ⟨a.pc,[sig],[]⟩ (a.fee-28) ⟨a.lock-10,[word d.input 132],[]⟩)
    (ok : a.Ready d ↔ word d.input 164 < 2^160) : Front a d sig := by
  obtain ⟨market,w,t⟩ := a
  cases t
  · exact (Bool.false_ne_true tr).elim
  have h := pre.trans (targetPath d market w (word d.input 132))
  have enough : 28 ≤ (Kind.mk market w true).fee := by cases market <;> simp [Kind.fee]
  rw [Nat.sub_add_cancel enough] at h
  by_cases good : word d.input 164 < 2^160
  · simp only [good,↓reduceIte] at h
    exact Front.passed (ok.mpr good) h
  · simp only [good,↓reduceIte] at h
    exact .denied (mt ok.mp good) paid.symm (Nat.le_refl _) (by simp) h

theorem front (sig : Nat) : Front k d sig := by
  have h := gate k d sig
  have cheap : 29 ≤ k.fee := by unfold Kind.fee; split <;> (try split) <;> decide
  by_cases good : k.size ≤ d.input.data.length ∧ d.input.value = 0
  · rw [ite_eq_left good] at h
    obtain ⟨market,w,t⟩ := k
    cases t
    · have q := h.trans (swapPath d market w)
      have ok := Kind.ready ⟨market,w,false⟩ d
      simp only [good,true_and,Bool.false_eq_true,false_implies,and_true] at ok
      by_cases addr : word d.input 132 < 2^160
      · simp only [addr,↓reduceIte] at q
        exact .passed (ok.mpr addr) q
      · simp only [addr,↓reduceIte] at q
        exact .denied (mt ok.mp addr) (by simp [Kind.frontFee,good,Kind.fee]) (Nat.le_refl _) (by simp) q
    · have q := h.trans (recipientPath d market w)
      have ok := Kind.ready ⟨market,w,true⟩ d
      simp only [good,true_and,forall_const] at ok
      by_cases addr : word d.input 132 < 2^160
      · simp only [addr,↓reduceIte] at q
        cases market
        · rw [show (Kind.mk .token w true).pc + 21 = (Kind.mk .token w true).lock - 10 by cases w <;> rfl] at q
          exact transferLast d rfl (by simp [Kind.frontFee,good,addr]) q (by simpa [addr] using ok)
        · rw [show (Kind.mk .exchange w true).pc + 21 = Layout.Path.duplicateI.start + offset w by cases w <;> rfl] at q
          have r := q.trans (selfPath d w (word d.input 132))
          by_cases self : d.owner = word d.input 132
          · simp only [self,↓reduceIte] at r
            exact .denied (fun ready => (ok.mp ready).2.1 rfl self)
              (by simp [Kind.frontFee,good,addr,self]) (by simp [Kind.fee]) (by simp) r
          · simp only [self,↓reduceIte] at r
            rw [show Layout.Path.selfCheckI.stop + offset w = (Kind.mk .exchange w true).lock - 10 by cases w <;> rfl] at r
            exact transferLast d rfl (by simp [Kind.frontFee,good,addr,self]) r (by simpa [addr,self] using ok)
      · simp only [addr,↓reduceIte] at q
        exact .denied (fun ready => addr (ok.mp ready).1) (by simp [Kind.frontFee,good,addr])
          (by cases market <;> simp [Kind.fee]) (by simp) q
  · simp only [good,↓reduceIte] at h
    exact .denied (fun ok => good ((k.ready d).mp ok).1) (by simp [Kind.frontFee,good]) cheap (by simp) h

end Hence.Market.Route
