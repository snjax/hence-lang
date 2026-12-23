import Hence.Core.Exec.Check
import Hence.Core.Sound.Creation

/-! The creation of a package reduced to one condition per path.

The initcode is followed like a runtime. Its arguments stand behind it, so a
condition speaks about words of the code. Whether the returned bytes are the
runtime is computed. -/
namespace Hence.Core
open EVM (Bytes Hash modulus read write)
open World hiding Bytes
open World.Execution Storage Sound

namespace Abi
open EVM
open Spec (Wire Slot)

/-- Every value of this wire type fits the words that carry it. -/
def fits : Wire → Bool
  | .uint bits | .int bits => bits ≤ 256
  | .string => false
  | _ => true

/-- The first `n` pieces of `w` bytes. -/
def split (w n : Nat) (data : Bytes) : List Nat :=
  (List.range n).map fun i => read w (data.drop (w*i))

theorem split_succ (w n : Nat) (data : Bytes) :
    split w (n+1) data = read w data :: split w n (data.drop w) := by
  unfold split
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,List.drop_zero]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  change read w (data.drop (w*(i+1))) = read w ((data.drop w).drop (w*i))
  rw [List.drop_drop,Nat.mul_succ,Nat.add_comm]

theorem read_front (n v : Nat) (rest : Bytes) : read n (write n v ++ rest) = v % 256^n := by
  rw [Exec.read_append n _ _ (Nat.le_of_eq (write_length n v).symm),read_write]

theorem write_split (m n v : Nat) : write (m+n) v = write m (v / 256^n) ++ write n v := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add,write,write,List.cons_append,ih,Nat.div_div_eq_div_mul,← Nat.pow_add,
      Nat.add_comm n m]

theorem carried {w : Wire} {v : Nat} (ok : Abi.fits w = true) (h : w.carries v = true) :
    if w = .pair then v < 2^512 else v < 2^256 := by
  have pow {a : Nat} (x : v < 2^a) (h : a ≤ 256) : v < 2^256 :=
    Nat.lt_of_lt_of_le x (Nat.pow_le_pow_right (by decide) h)
  cases w with
  | uint bits => exact pow (of_decide_eq_true h) (of_decide_eq_true ok)
  | int bits =>
    have : bits ≤ 256 := of_decide_eq_true ok
    exact pow (of_decide_eq_true h) (by omega)
  | address => exact pow (of_decide_eq_true h) (by decide)
  | bool => exact pow (a := 1) (of_decide_eq_true h) (by decide)
  | ack => exact pow (a := 1) (of_decide_eq_true h) (by decide)
  | bytes32 => exact of_decide_eq_true h
  | pair => exact of_decide_eq_true h
  | string => cases ok

private theorem word_mod {v n : Nat} (h : v < 2^256) (e : 256^n = 2^256) : v % 256^n = v := by
  rw [e]; exact Nat.mod_eq_of_lt h

private theorem front (w v n : Nat) (rest : Bytes) :
    split w (n+1) (write w v ++ rest) = v % 256^w :: split w n rest := by
  rw [split_succ,read_front]
  congr 2
  have := List.drop_left (l₁ := write w v) (l₂ := rest)
  rwa [write_length] at this

set_option exponentiation.threshold 600 in
private theorem halves {v : Nat} (h : v < 2^512) :
    v / 256^32 % 256^32 * modulus + v % 256^32 = v := by
  have e : (256:Nat)^32 = modulus := by decide
  have low : v / modulus < modulus := by
    refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h ?_)
    decide
  rw [e,Nat.mod_eq_of_lt low]
  exact Nat.div_add_mod' v modulus

/-- Encoded values come back. -/
theorem values_encoded (ss : List Slot) (vs : List Nat) (rest : Bytes)
    (ok : ∀ s ∈ ss, fits s.wire = true) (len : ss.length = vs.length)
    (h : ((ss.zip vs).all fun (s,n) => s.accepts n) = true) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) v) ++ rest)) = vs := by
  have e : (256:Nat)^32 = 2^256 := by rw [show 256 = 2^8 from rfl,← Nat.pow_mul]
  induction ss generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases len
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      have tail := ih vs (fun x m => ok x (List.mem_cons_of_mem _ m)) (Nat.succ.inj len) h.2
      have bound := carried (ok s List.mem_cons_self)
        (v := v) (by have := h.1; simp only [Slot.accepts,Bool.and_eq_true] at this; exact this.2)
      rw [List.zip_cons_cons,List.flatMap_cons,List.append_assoc,List.map_cons,List.sum_cons]
      dsimp only
      by_cases pair : s.wire = .pair
      · rw [ite_eq_left pair] at bound
        have words : Wire.words s.wire = 1+1 := by rw [pair]; rfl
        rw [words,Nat.mul_succ,Nat.mul_one,write_split,List.append_assoc,
          Nat.add_comm (1+1),← Nat.add_assoc,front,front]
        unfold values
        rw [pair]
        dsimp only
        rw [tail,halves bound]
      · rw [ite_eq_right pair] at bound
        have words : Wire.words s.wire = 1 := by
          unfold Wire.words; split
          · next x => exact absurd x pair
          · rfl
        rw [words,Nat.mul_one,Nat.add_comm 1,front,word_mod bound e]
        unfold values
        split
        · next x _ => exact absurd x pair
        · rw [tail]

end Abi

namespace Exec

/-- Words that an initcode of length `n` finds behind itself. -/
def supplied (P : Package) (n : Nat) (σ : Val) : List Nat :=
  Abi.values (Spec.flat P.spec.creation.inputs)
    ((List.range (Abi.words P.spec.creation.inputs)).map fun i =>
      read 32 ((σ.buf .code).drop (n+32*i)))

/-- What the prover owes for one path of the initcode. -/
def Leaf.Founds (P : Package) (l : Leaf) (rows : List Row) [Hash] (σ : Val) (args : List Nat) : Prop :=
  let flow := P.spec.create (ctx σ.base σ.frame) args
  match l.kind with
  | .fault => False
  | .reverted => ∃ why, flow.Fails why ∧ l.data.den σ = Abi.failure P.spec why
  | .returned => ∃ r, flow = .done r ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      r.state = post σ rows Spec.State.empty

/-- `n` is the length of the initcode without arguments. -/
def Founding (P : Package) (n : Nat) (l : Leaf) : Option Lowered → Prop
  | none => l.Void
  | some L => ∀ [Hash] (σ : Val), σ.WF → l.state.holds σ → L.Holds σ Spec.State.empty →
    σ.frame.readOnly = false →
    (σ.buf .code).length = n + 32 * Abi.words P.spec.creation.inputs →
    Spec.accepts P.spec.creation.inputs (supplied P n σ) = true →
    l.Founds P L.writes σ (supplied P n σ)

/-- The leaf returns the runtime, which stands inside the initcode. -/
def Leaf.carries (P : Package) (init : Bytes) (l : Leaf) : Bool :=
  match l.data with
  | [⟨.buf .code,off,n⟩] => n = P.runtime.length && off + n ≤ init.length &&
      (init.drop off).take n = P.runtime
  | _ => false

end Exec

open Exec in
/-- Everything about a creation that is computed. -/
def Package.checkInit (P : Package) (init : Bytes) (n need fuel : Nat) (part : Part) : Bool :=
  decide (init.length = n) && P.sane && (Spec.flat P.spec.creation.inputs).all (Abi.fits ·.wire) &&
  decide (init.length + 32 * Abi.words P.spec.creation.inputs ≤ 49152) &&
  EVM.Deployment.validCode P.runtime &&
  (match exec (Code.ofBytes init) fuel {} with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,L?) => l.plain && (l.owed.isNone && l.state.sent.isEmpty) && decide (l.state.need ≤ need) &&
    decide (l.state.cost + EVM.Deployment.deposit P.runtime ≤ need) &&
    (match L? with | some L => l.lowers P L | none => true) &&
    (l.kind != .returned || l.carries P init)

namespace Exec
variable [H : Hash] {P : Package} {init : Bytes} {l : Leaf} {σ : Val} {o : Order}

theorem Leaf.Presumes.code (h : l.Presumes P init σ o) : σ.buf .code = P.initcode init o := by
  unfold Val.buf
  rw [h.base,h.frame]
  exact ite_eq_left rfl

theorem Leaf.Presumes.supplied (wire : P.spec.creation.inputs.all Abi.Slot.static = true)
    (fits : (Spec.flat P.spec.creation.inputs).all (Abi.fits ·.wire) = true)
    (h : l.Presumes P init σ o) : Exec.supplied P init.length σ = o.args := by
  have ok := h.args
  unfold Spec.accepts at ok
  rw [Bool.and_eq_true,beq_iff_eq] at ok
  unfold Exec.supplied
  rw [h.code]
  have back := Abi.values_encoded _ o.args [] (List.all_eq_true.mp fits) ok.1 ok.2
  rw [List.append_nil] at back
  refine Eq.trans ?_ back
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  unfold Package.initcode
  rw [← List.drop_drop,List.drop_left,Abi.encode_static wire]

theorem Leaf.Presumes.blank (h : l.Presumes P init σ o) :
    σ.base.ledger.state.current σ.frame.owner = fun _ => 0 := by
  rw [h.base,h.frame]
  change (o.world.ledger.transfer _ _ _).state.current o.me = _
  have : (o.world.ledger.transfer o.sender o.me o.value).state = o.world.ledger.state := by
    unfold World.Calls.Ledger.transfer; split <;> rfl
  rw [this]; exact h.lawful.storage

theorem Leaf.Presumes.placed (h : l.Presumes P init σ o) : l.Placed P σ Spec.State.empty where
  wf := h.wf
  path := h.path
  asks := h.asks
  safe := h.safe
  stands := by
    unfold Package.Stands
    rw [h.blank]
    have : P.cells Spec.State.empty = fun _ => 0 := by
      funext c; unfold Package.cells; split <;> rfl
    rw [this]
    exact .empty
  tick := h.tick

theorem Leaf.Presumes.returns (h : l.Presumes P init σ o) (ok : l.carries P init = true) :
    l.data.den σ = P.runtime := by
  unfold Leaf.carries at ok
  split at ok
  · next off n e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨len,inside⟩,same⟩ := ok
    rw [e]
    change EVM.slice (σ.buf .code) off n ++ [] = _
    rw [List.append_nil,h.code]
    unfold EVM.slice Package.initcode
    have part : ((init ++ Abi.encode P.spec.creation.inputs o.args).drop off).take n = P.runtime := by
      rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length
        (by rw [List.length_drop]; omega),same]
    rw [part,len]
    dsimp only
    rw [Nat.sub_self]
    exact List.append_nil _
  · cases ok

end Exec

open Exec in
theorem Package.checkInit_sound {P : Package} {init : Bytes} {n need fuel : Nat} {part : Part}
    (ok : P.checkInit init n need fuel part = true)
    (all : ∀ y ∈ part, Founding P n y.1 y.2) : P.Built init need := by
  simp only [checkInit,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl,sane⟩,fits⟩,size⟩,deposit⟩,run⟩,each⟩ := ok
  have wire : P.spec.creation.inputs.all Abi.Slot.static = true := by
    simp only [Package.sane,Abi.static,Bool.and_eq_true] at sane
    exact sane.2.1.1.1.1.1.1.2
  refine ⟨size,deposit,wire,?_⟩
  split at run
  · next ls eq =>
    simp only [decide_eq_true_eq] at run
    subst run
    refine ⟨fuel,_,eq,fun l m => ?_⟩
    obtain ⟨⟨l,L⟩,my,rfl⟩ := List.mem_map.mp m
    have here := List.all_eq_true.mp each _ my
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.isEmpty_iff] at here
    obtain ⟨⟨⟨⟨⟨plain,none_⟩,cap⟩,price⟩,low⟩,out⟩ := here
    have once : l.loops = false := by unfold Leaf.loops; rw [none_.1]
    have none_ : l.epochs = [] := by
      unfold Leaf.epochs Leaf.past
      rw [once,none_.1,none_.2]; rfl
    refine ⟨plain,cap,price,fun {H} σ o h => ?_⟩
    have cond := all _ my
    match L, low, cond with
    | none, _, void => exact (void σ h.wf h.path).elim
    | some L, low, cond =>
    have lk := Leaf.lowers_is low
    have ⟨eqs,_,stand⟩ := lower_holds sane h.placed (fun e m => by rw [none_] at m; contradiction) lk
    have args := h.supplied wire fits
    have ask := cond σ h.wf h.path eqs (by rw [h.frame]; rfl)
      (by rw [h.code]; exact Package.initcode_length wire h.args) (by rw [args]; exact h.args)
    rw [args] at ask
    unfold Leaf.Founds at ask
    unfold Leaf.Begins
    dsimp only at ask ⊢
    cases k : l.kind with
    | fault => rw [k] at ask; exact ask
    | reverted => rw [k] at ask; exact ask
    | returned =>
      rw [k] at ask
      obtain ⟨r,flow,logs,state⟩ := ask
      have data := h.returns (by simpa [k] using out)
      refine ⟨data,r,flow,Spec.create_valid flow,logs,?_⟩
      rw [state]
      have epoch : l.state.epoch = 0 := by
        unfold Leaf.plain at plain
        simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
        exact plain.1.1
      have stand := stand once
      unfold Leaf.tables Val.tables at stand
      rw [epoch,ite_eq_left rfl] at stand
      rwa [show σ.store 0 = fun _ => 0 from h.blank] at stand
  · cases run

end Hence.Core
