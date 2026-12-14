import FormalEVM.Token.Execute
import FormalEVM.Token.From
import FormalEVM.Proof.Fees

namespace FormalEVM.Token.MaxGas
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 350000

/-- A sufficient gas amount for either transfer method, including the
    highest SSTORE stipend guard. Refunds are not spent during execution. -/
def reserve : Nat := 34500

def Complete (i : Input) (e : Storage.Env) (entry : Storage.State) :=
  (Storage.run code i e reserve entry).1 ≠ .exception

private def Under (i : Input) (e : Storage.Env) (entry : Storage.State)
    (cap : Nat) (last : Frame) (st : Storage.State) :=
  ∃ cost need, Storage.Path code i e {} entry cost need last st ∧ need ≤ cap

variable {i : Input} {e : Storage.Env} {entry st t : Storage.State}
    {cap bound cost need n src dst : Nat} {last next : Frame} {m : Bytes}

private theorem Under.trans (p : Under i e entry cap last st)
    (q : Storage.Path code i e last st cost need next t) (small : need ≤ bound) :
    Under i e entry (cap+bound) next t := by
  obtain ⟨_,_,a,ok⟩ := p
  have le := a.cost_le_need
  exact ⟨_,_,a.trans q,by omega⟩

private theorem Under.fixed (p : Under i e entry cap last st)
    (q : Storage.Plain code i e last st cost next t) :
    Under i e entry (cap+cost) next t := p.trans q .refl

private theorem Under.finish {rev : Bool} {data : Bytes}
    (p : Under i e entry cap last st)
    (halt : Storage.step code i e last st = .halt 0 rev data)
    (ok : cap ≤ reserve) : Complete i e entry := by
  obtain ⟨_,_,path,small⟩ := p
  unfold Complete
  rw [Storage.finish path halt,Nat.add_zero,Nat.max_eq_left path.cost_le_need,
    ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans small ok))]
  nofun

private theorem emit (p : Under i e entry cap ⟨671,[n,src,dst],m⟩ st)
    (shape : Move.Shaped m) (room : cap + 23 + 1775 ≤ reserve) (rw : e.static = false) :
    Complete i e entry := by
  have prep : ∃ g tail, Storage.Plain code i e ⟨671,[n,src,dst],m⟩ st g
        ⟨591,[read 32 (code.drop 675),src,dst],write 32 n ++ tail⟩ st ∧ g ≤ 23 := by
    rcases shape with rfl | ⟨x,y,rfl⟩
    · refine ⟨23,[],?_,.refl⟩
      rw [List.append_nil]
      exact Move.emitEmpty i e st n src dst
    · exact ⟨_,_,Move.emitFull i e st n src dst x y,by decide⟩
  obtain ⟨_,tail,ready,small⟩ := prep
  have done := (p.trans ready small).fixed (logPath i e st _ _ _ _ tail rw)
  exact done.finish (logHalt i e _ tail) room

private theorem tail (p : Under i e entry 5350 ⟨615,[n,src,dst],m⟩ st)
    (shape : Move.Shaped m) (rw : e.static = false) : Complete i e entry := by
  have checked := Move.receiver i e st n src dst m
  by_cases bad : dst = 0
  · rw [ite_eq_left bad] at checked
    obtain ⟨_,path,halt⟩ := invalidReceiverPath i e st [n,src,dst] m (by simp) shape.small
    exact ((p.fixed checked).trans path (Nat.sub_le _ _)).finish halt (by decide)
  rw [ite_eq_right bad] at checked
  have test := Move.amount i e st n src dst m
  by_cases zero : n = 0
  · rw [ite_eq_left zero] at test
    exact emit ((p.fixed checked).fixed test) shape (by decide) rw
  rw [ite_eq_right zero] at test
  have prep : ∃ g, Storage.Plain code i e ⟨627,[n,src,dst],m⟩ st g
      ⟨639,[balanceSlot src,balanceSlot src,n,src,dst],write 32 src ++ write 32 0⟩ st ∧
      g ≤ 72 := by
    rcases shape with rfl | ⟨x,y,rfl⟩
    · exact ⟨_,Move.keyEmpty i e st n src dst,.refl⟩
    · exact ⟨_,Move.keyFull i e st n src dst x y,by decide⟩
  obtain ⟨_,key,small⟩ := prep
  have ready := ((p.fixed checked).fixed test).trans key small
  have load := ready.trans (Storage.loadStep rfl (by simp)) (Storage.readBound _)
  let a := balanceSlot src
  let u := st.touch a
  let m' := write 32 src ++ write 32 0
  have check := Move.check i e u (st.current a) a n src dst m'
  by_cases lack : st.current a < n
  · rw [ite_eq_left lack] at check
    obtain ⟨_,path,halt⟩ := lowBalancePath i e u (st.current a) a n src dst src 0
    exact ((load.fixed check).fixed path).finish halt (by decide)
  rw [ite_eq_right lack] at check
  have eq := Move.same i e u (st.current a) a n src dst m'
  by_cases alias : dst = src
  · rw [ite_eq_left alias] at eq
    have done := ((load.fixed check).fixed eq).fixed (Move.self i e u _ _ _ _ _ _)
    exact emit done (.inr ⟨src,0,rfl⟩) (by decide) rw
  rw [ite_eq_right alias] at eq
  let b := balanceSlot dst
  let v := (st.current a + modulus - n) % modulus
  let after := u.store e a v
  have debit := ((load.fixed check).fixed eq).fixed (Move.debit i e u _ _ _ _ _ _)
  have stored := debit.trans (Storage.writeStep rfl rw (by simp))
    (Nat.max_le.mpr ⟨by decide,Storage.writeDebit st e a v (by omega)⟩)
  have dest := stored.fixed (Move.destKey i e after n src dst)
  have read := dest.trans (Storage.loadStep rfl (by simp)) (Storage.readBound _)
  have add := read.fixed (Move.credit i e (after.touch b) (after.current b) b n src dst _)
  have done := add.trans (Storage.writeStep rfl rw (by simp))
    (Nat.max_le.mpr ⟨by decide,Storage.writeTouched _ _ _ _⟩)
  exact emit done (.inr ⟨dst,0,rfl⟩) (by decide) rw

theorem transfer (ok : Decodes .transfer i) (st : Storage.State)
    (caller : e.caller ≠ 0) (rw : e.static = false) : Complete i e st := by
  have pre : Storage.Plain code i e {} st 104 ⟨389,[arg i 4],[]⟩ st :=
    Storage.Path.ofPure (decoded ok)
  have check := Move.sender i e st (arg i 4)
  rw [ite_eq_right caller] at check
  have done := (pre.trans check).trans (Move.start i e st (arg i 4))
  exact tail ⟨_,_,done,by decide⟩ (.inl rfl) rw

theorem transferFrom (ok : Decodes .transferFrom i) (st : Storage.State)
    (caller : e.caller ≠ 0) (rw : e.static = false)
    (word : st.current (allowanceSlot (arg i 4) e.caller) < 2^256) :
    Complete i e st := by
  by_cases zero : arg i 68 = 0
  · by_cases bad : arg i 4 = 0
    · unfold Complete
      rw [From.badOwner i e st ok zero bad,Bill.settle,
        ite_eq_right (show ¬reserve < 202 by decide)]
      nofun
    exact tail ⟨_,_,From.zero i e st ok zero bad caller,by decide⟩ (.inl rfl) rw
  let key := allowanceSlot (arg i 4) e.caller
  let amount := st.current key
  have price := Storage.readBound (st.warm key)
  by_cases lack : amount < arg i 68
  · have paid : ¬ reserve < 373 + Storage.sloadCost (st.warm key) := by unfold reserve; omega
    unfold Complete
    rw [From.low i e st ok rfl lack,Bill.settle,ite_eq_right paid]
    nofun
  have shape : Move.Shaped (write 32 e.caller ++ write 32 (allowanceRoot (arg i 4))) :=
    .inr ⟨_,_,rfl⟩
  by_cases full : amount = 2^256-1
  · exact tail ⟨_,_,From.infinite i e st ok rfl zero full,by dsimp only [key] at price; omega⟩ shape rw
  have finite : amount < 2^256-1 := by
    change amount < 2^256 at word
    omega
  have debit := From.debit i e st ok rfl zero (Nat.le_of_not_gt lack) finite rw
  have write := Storage.writeDebit st e key (amount - arg i 68) (show amount ≠ 0 by omega)
  exact tail ⟨_,_,debit,by dsimp only [key,amount] at write price; omega⟩ shape rw

end FormalEVM.Token.MaxGas
