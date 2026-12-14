import FormalEVM.Proof.Account.Deferred.Backend

namespace FormalEVM.Proof.Account.Early
open EVM
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- The discarded invalid bit must exactly equal ISZERO of the ABI input.
    This is independent of the slot and includes every undefined subexpression.
    Overflow is still checked *after* SSTORE, as required by unguarded writes. -/
structure InlineInput (m : DSL.Method) (fragment : Bytes) (gas peak : Nat) : Prop where
  fits : 2 ≤ peak ∧ peak ≤ 1024
  execute : ∀ (a b : Nat), a < modulus → b < modulus →
    ∀ (prefixCode suffix mem : Bytes) (i : Input) (stack : List Nat), stack.length + peak ≤ 1024 →
      ∃ bad n, Cell.Deferred.Residue a b m.result (flag (b = 0)) bad n ∧
        Path (prefixCode ++ (fragment ++ suffix)) i
          ⟨prefixCode.length,a::b::stack,mem⟩ gas
          ⟨prefixCode.length + fragment.length,bad::n::stack,mem⟩

/-- The split gate reuses a zero input as REVERT's size. The fused gate already
    rejected zero at the ABI branch, so it proceeds directly to the load. -/
def gate (fused : Bool) : Bytes :=
  (if fused then [] else [0x80,0x60,63,0x57,0x5f,0xfd,0x5b]) ++ [0x33,0x54]
def front (fused : Bool) (r w : Nat) := Account.image r w (gate fused) fused
def runtime (fused : Bool) (r w : Nat) (fragment : Bytes) :=
  front fused r w ++ (fragment ++ Deferred.save 49)
def base (fused : Bool) : Nat := if fused then 74 else 82
def domainFee (fused : Bool) : Fin 20001 := if fused then ⟨77,by decide⟩ else ⟨81,by decide⟩
def prices (fused : Bool) : Prices :=
  ⟨106,base fused + 18,fun _ _ => 99,49 + gateGas fused + 5,true,some (domainFee fused)⟩

variable {r w fee peak : Nat} {m : DSL.Method} {b : Bytes} {fused : Bool}

private theorem checkInput (i : Input) (active : 63 ∈ jumpdests (front false r w ++ b)) :
    Path (front false r w ++ b) i ⟨57,[x i],[]⟩ 16 ⟨if x i = 0 then 61 else 63,[x i],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨58,[x i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨60,[63,x i,x i],[]⟩) rfl (by simp) ?_
  exact Path.first (g := 10) (b := ⟨if x i = 0 then 61 else 63,[x i],[]⟩)
    (branch rfl active) (by simp) (.refl _)

private theorem loaded (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (front false r w ++ b) i e ⟨63,[x i],[]⟩ s (3 + load s e.caller)
      ⟨66,[s.current e.caller,x i],[]⟩ (s.touch e.caller) := by
  refine Storage.first (g := 1) (b := ⟨64,[x i],[]⟩) (t := s) rfl (by simp; omega) ?_
  refine Storage.first (g := 2) (b := ⟨65,[e.caller,x i],[]⟩) (t := s) rfl (by simp) ?_
  rw [show 3 + load s e.caller - 1 - 2 = load s e.caller by omega]
  exact Storage.one rfl ⟨by unfold load Storage.sloadCost; split <;> decide,by simp⟩

private theorem inputFailure {i : Input}
    (active : (if fused then 53 else 63) ∈ jumpdests (front fused r w ++ b))
    (p : Path (front fused r w ++ b) i {} (49 + gateGas fused) ⟨nextPC fused i,[x i],[]⟩)
    (hz : x i = 0) (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run (front fused r w ++ b) i e gas s = refused s (domainFee fused).val gas := by
  cases fused
  · rw [show nextPC false i = 57 from rfl] at p
    have guard := checkInput (r := r) (w := w) (b := b) i active
    rw [ite_eq_left hz] at guard
    have head := Storage.join (Storage.Path.ofPure (e := e) (s := s) p) (Storage.Path.ofPure guard)
    rw [hz] at head
    have push : Path (front false r w ++ b) i ⟨61,[0],[]⟩ 2 ⟨62,[0,0],[]⟩ :=
      Path.first (g := 2) (b := ⟨62,[0,0],[]⟩) rfl (by simp) (.refl _)
    exact Storage.stop (Storage.join head (Storage.Path.ofPure push))
      (Storage.step_halt (g := 0) (r := true) (d := []) rfl) gas
  · rw [show nextPC true i = 49 by simp [nextPC,hz]] at p
    rw [show front true r w ++ b = image r w (gate true ++ b) true from List.append_assoc _ _ _] at p ⊢
    exact abort (Storage.Path.ofPure p) (by simp) gas

private theorem inputSuccess {i : Input}
    (active : (if fused then 53 else 63) ∈ jumpdests (front fused r w ++ b))
    (p : Path (front fused r w ++ b) i {} (49 + gateGas fused) ⟨nextPC fused i,[x i],[]⟩)
    (hz : x i ≠ 0) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (front fused r w ++ b) i e {} s (base fused + load s e.caller)
      ⟨(front fused r w).length,[s.current e.caller,x i],[]⟩ (s.touch e.caller) := by
  cases fused
  · rw [show nextPC false i = 57 from rfl] at p
    have guard := checkInput (r := r) (w := w) (b := b) i active
    rw [ite_eq_right hz] at guard
    have head := Storage.join (Storage.join (Storage.Path.ofPure p) (Storage.Path.ofPure guard))
      (loaded r w b i e s)
    rw [← Nat.add_assoc] at head
    exact head
  · rw [show nextPC true i = 60 by simp [nextPC,hz]] at p
    have prep : Storage.Plain (front true r w ++ b) i e ⟨60,[x i],[]⟩ s (2 + load s e.caller)
        ⟨62,[s.current e.caller,x i],[]⟩ (s.touch e.caller) := by
      refine Storage.first (g := 2) (b := ⟨61,[e.caller,x i],[]⟩) (t := s) rfl (by simp) ?_
      rw [Nat.add_sub_cancel_left]
      exact Storage.one rfl ⟨by unfold load Storage.sloadCost; split <;> decide,by simp⟩
    have head := Storage.join (Storage.Path.ofPure p) prep
    rw [← Nat.add_assoc] at head
    exact head

theorem run (fr : r < 2^32) (fw : w < 2^32)
    (reject : 49 ∈ jumpdests (runtime fused r w b))
    (setter : 53 ∈ jumpdests (runtime fused r w b))
    (active : (if fused then 53 else 63) ∈ jumpdests (runtime fused r w b))
    (inline : InlineInput m b fee peak)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current e.caller < modulus) :
    Storage.run (runtime fused r w b) i e gas s =
      receipt (prices fused) r w m.result fee i e gas s := by
  let body := b ++ Deferred.save 49
  refine Account.dispatch (fused := fused) (gate := gate fused) (b := body) fr fw reject setter
    i e gas s ⟨rfl,rfl,rfl⟩ ?_ word
  intro p small
  obtain ⟨bad,n,value,op⟩ := inline.execute (s.current e.caller) (x i) small (xWord i)
    (front fused r w) (Deferred.save 49) [] i [] (by simpa using inline.fits.2)
  change Storage.run (front fused r w ++ body) i e gas s = delayed (base fused + 18) s e fee gas
    (m.result.eval {args := [s.current e.caller,x i]}) (some (domainFee fused))
  by_cases hz : x i = 0
  · rw [value.absent (by simp [flag,hz])]
    exact inputFailure (fused := fused) (r := r) (w := w) (b := body) active p hz e s gas
  · have head := inputSuccess (fused := fused) (r := r) (w := w) (b := body) active p hz e s
    have path := Storage.join head (Storage.Path.ofPure op)
    have fail : Cell.Deferred.Reject (front fused r w ++ body) i 49 := by
      rw [show front fused r w ++ body = image r w (gate fused ++ body) fused from List.append_assoc _ _ _]
      exact rejected (fused := fused) r w (gate fused ++ body) i
    change 49 ∈ jumpdests (front fused r w ++ body) at reject
    unfold body at fail reject path ⊢
    rw [← List.append_assoc] at fail reject path ⊢
    rw [← List.length_append] at path
    have allowed : flag (x i = 0) = 0 := (flag_zero _).mpr hz
    have done := Deferred.result (mixed := false) (pre := front fused r w ++ b)
      (dest := 49) (cost := base fused) (stk := []) (fee := fee) fail reject (by decide) path
      _ value (fun _ => allowed) gas
    obtain ⟨v,eq,_⟩ := value.present allowed
    rw [eq] at done ⊢
    exact done

abbrev Certified (fused : Bool) := Package (prices fused)

theorem certify {c : DSL.Contract} {init rt fragment : Bytes}
    {intrinsic paid cost readSelector updateSelector : Nat}
    {slot viewName updateName : String} {guarded : Bool}
    (shape : DSL.Account.Shape c slot viewName updateName m.result guarded)
    (late : guarded = false)
    (inlined : InlineInput m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "(address)") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      rt = runtime fused readSelector updateSelector fragment ∧
      49 ∈ jumpdests rt ∧ 53 ∈ jumpdests rt ∧ (if fused then 53 else 63) ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (amounts : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified fused c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,rfl,reject,setter,active⟩ := check
  exact package (m := m) shape distinct (by change 106 ≤ 20000; decide)
    (by intro _; exact ⟨late,by cases fused <;> decide⟩)
    (.inr rfl) (run (methodID_lt _) (methodID_lt _) reject setter active inlined) creation amounts

end FormalEVM.Proof.Account.Early
