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

/-- DUP1 PUSH1 63 JUMPI. On failure reuse the zero input as REVERT's size. -/
def gate : Bytes := [0x80,0x60,63,0x57,0x5f,0xfd,0x5b,0x33,0x54]
def front (r w : Nat) := Account.image r w gate
def runtime (r w : Nat) (fragment : Bytes) := front r w ++ (fragment ++ Deferred.save 49)
def prices : Prices := ⟨106,100,fun _ _ => 99,68,true,some ⟨81,by decide⟩⟩

variable {r w fee peak : Nat} {m : DSL.Method} {b : Bytes}

private theorem checkInput (i : Input) (active : 63 ∈ jumpdests (front r w ++ b)) :
    Path (front r w ++ b) i ⟨57,[x i],[]⟩ 16 ⟨if x i = 0 then 61 else 63,[x i],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨58,[x i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨60,[63,x i,x i],[]⟩) rfl (by simp) ?_
  exact Path.first (g := 10) (b := ⟨if x i = 0 then 61 else 63,[x i],[]⟩)
    (branch rfl active) (by simp) (.refl _)

private theorem loaded (r w : Nat) (b : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (front r w ++ b) i e ⟨63,[x i],[]⟩ s (3 + load s e.caller)
      ⟨66,[s.current e.caller,x i],[]⟩ (s.touch e.caller) := by
  refine Storage.first (g := 1) (b := ⟨64,[x i],[]⟩) (t := s) rfl (by simp; omega) ?_
  refine Storage.first (g := 2) (b := ⟨65,[e.caller,x i],[]⟩) (t := s) rfl (by simp) ?_
  rw [show 3 + load s e.caller - 1 - 2 = load s e.caller by omega]
  exact Storage.one rfl ⟨by unfold load Storage.sloadCost; split <;> decide,by simp⟩

theorem run (fr : r < 2^32) (fw : w < 2^32)
    (reject : 49 ∈ jumpdests (runtime r w b))
    (setter : 53 ∈ jumpdests (runtime r w b))
    (active : 63 ∈ jumpdests (runtime r w b))
    (inline : InlineInput m b fee peak)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current e.caller < modulus) :
    Storage.run (runtime r w b) i e gas s =
      receipt prices r w m.result fee i e gas s := by
  let body := b ++ Deferred.save 49
  refine Account.dispatch (gate := gate) (b := body) fr fw reject setter i e gas s ⟨rfl,rfl,rfl⟩ ?_ word
  intro p small
  obtain ⟨bad,n,value,op⟩ := inline.execute (s.current e.caller) (x i) small (xWord i)
    (front r w) (Deferred.save 49) [] i [] (by simpa using inline.fits.2)
  change Path (front r w ++ body) i {} 63 ⟨57,[x i],[]⟩ at p
  have guard := checkInput (r := r) (w := w) (b := body) i active
  change Storage.run (front r w ++ body) i e gas s = delayed 100 s e fee gas
    (m.result.eval {args := [s.current e.caller,x i]}) prices.domain
  by_cases hz : x i = 0
  · rw [ite_eq_left hz] at guard
    have head := Storage.join (Storage.Path.ofPure (e := e) (s := s) p) (Storage.Path.ofPure guard)
    rw [hz] at head
    have push : Path (front r w ++ body) i ⟨61,[0],[]⟩ 2 ⟨62,[0,0],[]⟩ :=
      Path.first (g := 2) (b := ⟨62,[0,0],[]⟩) rfl (by simp) (.refl _)
    rw [value.absent (by simp [flag,hz])]
    exact Storage.stop (Storage.join head (Storage.Path.ofPure push))
      (Storage.step_halt (g := 0) (r := true) (d := []) rfl) gas
  · rw [ite_eq_right hz] at guard
    have head := Storage.join (Storage.join (Storage.Path.ofPure p) (Storage.Path.ofPure guard))
      (loaded r w body i e s)
    rw [← Nat.add_assoc] at head
    have path := Storage.join head (Storage.Path.ofPure op)
    have fail : Cell.Deferred.Reject (front r w ++ body) i 49 := by
      rw [show front r w ++ body = image r w (gate ++ body) from List.append_assoc _ _ _]
      exact rejected r w (gate ++ body) i
    change 49 ∈ jumpdests (front r w ++ body) at reject
    unfold body at fail reject path ⊢
    rw [← List.append_assoc] at fail reject path ⊢
    rw [← List.length_append] at path
    have allowed : flag (x i = 0) = 0 := (flag_zero _).mpr hz
    have done := Deferred.result (mixed := false) (pre := front r w ++ b)
      (dest := 49) (cost := 82) (stk := []) (fee := fee) fail reject (by decide) path
      _ value (fun _ => allowed) gas
    obtain ⟨v,eq,_⟩ := value.present allowed
    rw [eq] at done ⊢
    exact done

abbrev Certified := Package prices

theorem certify {c : DSL.Contract} {init rt fragment : Bytes}
    {intrinsic paid cost readSelector updateSelector : Nat}
    {slot viewName updateName : String} {guarded : Bool}
    (shape : DSL.Account.Shape c slot viewName updateName m.result guarded)
    (late : guarded = false)
    (inlined : InlineInput m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "(address)") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      rt = runtime readSelector updateSelector fragment ∧
      49 ∈ jumpdests rt ∧ 53 ∈ jumpdests rt ∧ 63 ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (amounts : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,rfl,reject,setter,active⟩ := check
  exact package (m := m) shape distinct (by change 106 ≤ 20000; decide)
    (by intro _; exact ⟨late,by decide⟩)
    (.inr rfl) (run (methodID_lt _) (methodID_lt _) reject setter active inlined) creation amounts

end FormalEVM.Proof.Account.Early
