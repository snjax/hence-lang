import Hence.Core.Sound.Creation
import Hence.Core.Exec.Opening
import Hence.Core.Exec.Check
import Hence.Core.Exec.Commit

/-! From paths of the initcode to a certified creation.

A constructor is one more method. It starts from empty tables, its arguments
follow the initcode, and it has to return the runtime. One computed check
covers exploration, gas, layout and the returned code. What it leaves open is
one `Opening` for each path. -/
namespace Hence.Core
open EVM (Bytes Hash modulus read write)
open World hiding Bytes
open World.Execution Storage Sound

/-! ### Arguments behind the code -/
namespace Abi
open Spec

/-- Every value of this type fits the words it travels in. -/
def Wire.fits : Wire → Bool
  | .uint bits | .int bits => bits ≤ 256
  | .string => false
  | _ => true

theorem after_succ (bs : Bytes) (n k : Nat) :
    after bs n (k+1) = read 32 (bs.drop n) :: after bs (n+32) k := by
  unfold after
  have next : ((List.range k).map fun i => read 32 (bs.drop (n+32*(i+1)))) =
      (List.range k).map fun i => read 32 (bs.drop (n+32+32*i)) :=
    List.map_congr_left fun i _ => by rw [show n+32*(i+1) = n+32+32*i by omega]
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,Nat.add_zero,← next]
  rfl

private theorem read_at (n : Nat) (pre bs : Bytes) (v : Nat) (h : v < 256^n) :
    read n ((pre ++ (write n v ++ bs)).drop pre.length) = v := by
  rw [List.drop_left,Exec.read_append _ _ _ (by rw [EVM.write_length]; exact Nat.le_refl _),
    EVM.read_write,Nat.mod_eq_of_lt h]

private theorem read_low (n : Nat) (pre hi bs : Bytes) (v : Nat) (len : hi.length = n) :
    read n ((pre ++ (hi ++ (write n v ++ bs))).drop (pre.length+n)) = v % 256^n := by
  have := read_at n (pre ++ hi) bs (v % 256^n) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rwa [Exec.write_mod,List.append_assoc,List.length_append,len] at this

private theorem pow_byte (n : Nat) : 2^(8*n) = 256^n := by rw [Nat.pow_mul]

private theorem modulus_byte : modulus = 256^32 := pow_byte 32

set_option exponentiation.threshold 600 in
private theorem values_from (ss : List Slot) (vs : List Nat) (pre : Bytes)
    (fit : ∀ s ∈ ss, Wire.fits s.wire = true) (len : ss.length = vs.length)
    (ok : ∀ x ∈ ss.zip vs, x.1.wire.carries x.2 = true) :
    values ss (after (pre ++ (ss.zip vs).flatMap fun (s,v) => write (32*Wire.words s.wire) v)
      pre.length ((ss.map fun s => Wire.words s.wire).sum)) = vs := by
  induction ss generalizing vs pre with
  | nil => cases vs with
    | nil => rfl
    | cons => cases len
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
    have here := ok (s,v) List.mem_cons_self
    have fits := fit s List.mem_cons_self
    have rest := fun pre => ih vs pre (fun x m => fit x (List.mem_cons_of_mem _ m)) (Nat.succ.inj len)
      (fun x m => ok x (List.mem_cons_of_mem _ m))
    simp only [List.zip_cons_cons,List.flatMap_cons,List.map_cons,List.sum_cons]
    by_cases two : s.wire = .pair
    · have small : v < 256^32 * 256^32 := by
        rw [two] at here
        exact Nat.lt_of_lt_of_eq (of_decide_eq_true here) (by rw [← Nat.pow_add,← pow_byte])
      have split : write 64 v = write 32 (v/256^32) ++ write 32 v := Exec.write_append 32 32 v
      rw [two,show Wire.words .pair = 2 from rfl,show 32*2 = 64 from rfl,split,Nat.add_comm,after_succ,after_succ,List.append_assoc,
        read_at 32 _ _ _ (Nat.div_lt_of_lt_mul small),read_low 32 _ _ _ _ (EVM.write_length ..)]
      have := rest (pre ++ write 32 (v/256^32) ++ write 32 v)
      simp only [List.append_assoc,List.length_append,EVM.write_length] at this
      unfold values
      rw [two]
      dsimp only
      rw [show pre.length+32+32 = pre.length+(32+32) by omega,this]
      refine congrArg (· :: vs) ?_
      rw [modulus_byte,Nat.mul_comm]; exact Nat.div_add_mod v (256^32)
    · have one : Wire.words s.wire = 1 := by
        cases h : s.wire <;> first | rfl | exact absurd h two
      have small : v < 256^32 := by
        have cap {b : Nat} (hb : b ≤ 256) (hv : v < 2^b) : v < 256^32 :=
          Nat.lt_of_lt_of_le hv (Nat.le_trans (Nat.pow_le_pow_right (by decide) hb) (Nat.le_of_eq (pow_byte 32)))
        cases h : s.wire <;> rw [h] at here fits two <;> simp only [Wire.fits,Wire.carries] at here fits
        · exact cap (of_decide_eq_true fits) (of_decide_eq_true here)
        · exact cap (Nat.le_trans (Nat.sub_le _ _) (of_decide_eq_true fits)) (of_decide_eq_true here)
        · exact cap (b := 160) (by decide) (of_decide_eq_true here)
        · exact cap (b := 1) (by decide) (of_decide_eq_true here)
        · exact cap (b := 256) (by decide) (of_decide_eq_true here)
        · exact absurd rfl two
        · cases fits
        · exact cap (b := 1) (by decide) (of_decide_eq_true here)
      rw [one,Nat.add_comm,after_succ,Nat.mul_one,read_at 32 _ _ _ small]
      have := rest (pre ++ write 32 v)
      simp only [List.append_assoc,List.length_append,EVM.write_length] at this
      unfold values
      split
      · next h _ => exact absurd h two
      · rw [this]

/-- Encoded arguments are read back. -/
theorem values_encode {slots : List Slot} {vs : List Nat} (pre : Bytes)
    (fit : (flat slots).all (Wire.fits ·.wire) = true) (ok : accepts slots vs = true) :
    values (flat slots) (after (pre ++ encode slots vs) pre.length (words slots)) = vs := by
  simp only [accepts,Slot.accepts,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  exact values_from _ _ _ (List.all_eq_true.mp fit) ok.1 fun x m => (ok.2 x m).2

end Abi

/-! ### The empty state -/
namespace Spec

theorem Ty.has_zero (t : Ty) (h : t.bound ≠ some 0) : t.has 0 = true := by
  unfold Ty.has
  cases e : t.bound with
  | none => rfl
  | some b => exact decide_eq_true (Nat.pos_of_ne_zero fun z => h (by rw [e,z]))

/-- A constructor ends in a valid state, although it does not start in one. -/
theorem flow_first {p : Core.Spec} {s : State} {c : Ctx} {m : Method} {args : List Nat} {r : Outcome}
    (h : m.flow p true s c args = .done r) : Valid p r.state := by
  have commit_ {s t : State} {us : List Update} (h : commit p true s us = .ok t) : Valid p t := by
    unfold commit at h
    split at h
    · next e => cases e.2
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · split at h
      · next e => cases h; exact e.choose_spec.1.2.1
      · split at h <;> contradiction
    · dsimp only at h
      split at h
      · contradiction
      split at h
      · next sol => cases h; exact sol.2.1
      · contradiction
  have finish_ {vs : List Nat} {f : Frame} (h : finish p true m.outputs vs f = .done r) :
      Valid p r.state := by
    unfold finish at h
    split at h
    · contradiction
    split at h
    · next e => cases h; exact commit_ e
    · contradiction
    · contradiction
  unfold Method.flow at h
  split at h
  · contradiction
  split at h
  · contradiction
  exact body_valid m.body (fun _ _ _ => finish_) (fun _ _ => finish_) h

end Spec

namespace Exec

/-! ### The returned code -/

/-- The bytes of a memory that does not depend on the call. -/
def Mem.known (init : Bytes) : Mem → Option Bytes
  | [] => some []
  | c :: m => do
    let rest ← known init m
    match c.src with
    | .zero => some (List.replicate c.len 0 ++ rest)
    | .word (.lit n) => some (EVM.slice (write 32 (n % modulus)) c.off c.len ++ rest)
    | .buf .code => if c.off+c.len ≤ init.length then some ((init.drop c.off).take c.len ++ rest) else none
    | _ => none

theorem Mem.known_den [Hash] {init tail : Bytes} {σ : Val} (code : σ.buf .code = init ++ tail) {m : Mem}
    {bs : Bytes} (h : m.known init = some bs) : Mem.den σ m = bs := by
  induction m generalizing bs with
  | nil => cases h; rfl
  | cons c m ih =>
    unfold known at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨rest,hr,h⟩ := h
    have cut : Mem.den σ (c :: m) = c.den σ ++ Mem.den σ m := rfl
    rw [cut,ih hr]
    unfold Chunk.den
    split at h
    · next e => cases h; rw [e]; exact congrArg (· ++ rest) (slice_nil _ _)
    · next e => cases h; rw [e]; simp only [Src.den,W.den]
    · next e =>
      split at h <;> cases h
      next inside =>
      rw [e]
      simp only [Src.den,code]
      refine congrArg (· ++ rest) ?_
      have len : (init ++ tail).length = init.length + tail.length := List.length_append
      rw [slice_pad,len,show c.len-(init.length+tail.length-c.off) = 0 by omega,List.replicate_zero,
        List.append_nil,List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · cases h

/-! ### One path -/

/-- The package without its invariants. Every state of the declared types is
    valid for it, so the lemmas about storage apply to a constructor. -/
def loose (P : Package) : Package := {P with spec := {P.spec with invariants := []}}

theorem builds [H : Hash] {P : Package} {init : Bytes} {l : Leaf} {L : Lowered} (sane : P.sane = true)
    (zero : ∀ t ∈ P.spec.tables, t.value.bound ≠ some 0)
    (fit : (Spec.flat P.spec.creation.inputs).all (Abi.Wire.fits ·.wire) = true)
    (code : l.kind = .returned → l.data.known init = some P.runtime)
    (low : l.lower P = .ok L) (ask : Opening P P.spec.creation init.length l L) {σ : Val} {o : Order}
    (pre : l.Presumes P init σ o) : l.Begins P σ o := by
  have buf : σ.buf .code = init ++ Abi.encode P.spec.creation.inputs o.args := by
    change σ.base.ledger.code σ.frame.codeAt = _
    rw [pre.base,pre.frame]
    exact ite_eq_left rfl
  have args : supplied P.spec.creation init.length σ = o.args := by
    unfold supplied; rw [buf]; exact Abi.values_encode init fit pre.args
  have size : (σ.buf .code).length = init.length + 32 * Abi.words P.spec.creation.inputs := by
    rw [buf]; exact Package.initcode_length (init := init) (o := o) pre.args
  have store : σ.store 0 = fun _ => 0 := by
    change σ.base.ledger.state.current σ.frame.owner = _
    rw [pre.base,pre.frame,o.entry_state]; exact pre.lawful.storage
  have cells : (loose P).cells .empty = fun _ => 0 := by
    funext c; unfold Package.cells; split <;> rfl
  have assumes : l.Assumes (loose P) σ .empty :=
    { wf := pre.wf
      valid := ⟨Spec.typed_empty fun t m => t.value.has_zero (zero t m),fun _ m => nomatch m⟩
      path := pre.path
      asks := pre.asks
      safe := pre.safe
      stands := by
        unfold Package.Stands
        change Represents P.layout σ.asked (σ.store 0) _
        rw [store,cells]; exact Represents.empty
      tick := pre.tick }
  have ⟨holds,stand⟩ := lower_holds (P := loose P) sane assumes low
  have start := ask σ .empty pre.wf rfl pre.path holds size (by rw [args]; exact pre.args)
  unfold Leaf.Starts at start
  unfold Leaf.Begins
  rw [args] at start
  rw [store] at stand
  cases k : l.kind <;> rw [k] at start <;> dsimp only at start ⊢
  · obtain ⟨r,flow,logs,state⟩ := start
    exact ⟨Mem.known_den buf (code k),r,flow,Spec.flow_first flow,logs,by rw [state]; exact stand⟩
  · exact start

/-! ### The computed part -/

def Leaf.founds (P : Package) (init : Bytes) (need : Nat) (l : Leaf) (L : Lowered) : Bool :=
  l.plain && decide (l.state.need ≤ need) &&
    decide (l.state.cost + EVM.Deployment.deposit P.runtime ≤ need) &&
    (match l.lower P with | .ok K => decide (K = L) | .error _ => false) &&
    (l.kind != .returned || decide (l.data.known init = some P.runtime))

end Exec

open Exec in
def Package.found (P : Package) (m : Spec.Method) (init : Bytes) (size need fuel : Nat) (part : Part) :
    Bool :=
  P.sane && decide (P.spec.creation = m) && decide (init.length = size) && P.spec.tables.all (fun t => decide (t.value.bound ≠ some 0)) &&
  (Spec.flat P.spec.creation.inputs).all (Abi.Wire.fits ·.wire) &&
  decide (init.length + 32 * Abi.words P.spec.creation.inputs ≤ 49152) &&
  EVM.Deployment.validCode P.runtime &&
  (match exec (Code.ofBytes init) fuel {} with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,L) => l.founds P init need L

open Exec in
theorem Package.found_sound {P : Package} {m : Spec.Method} {init : Bytes} {size need fuel : Nat}
    {part : Part} (ok : P.found m init size need fuel part = true) (all : ∀ x ∈ part, Opening P m size x.1 x.2) :
    P.Built init need := by
  simp only [found,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true (l := P.spec.tables),
    List.all_eq_true (l := part)] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sane,rfl⟩,rfl⟩,zero⟩,fit⟩,size⟩,deposit⟩,run⟩,leaves⟩ := ok
  refine ⟨size,deposit,?_⟩
  split at run
  · next ls eq =>
    have run := of_decide_eq_true run
    subst run
    refine ⟨fuel,_,eq,fun l m => ?_⟩
    obtain ⟨⟨l,L⟩,my,rfl⟩ := List.mem_map.mp m
    have here := leaves _ my
    simp only [Leaf.founds,Bool.and_eq_true,decide_eq_true_eq] at here
    obtain ⟨⟨⟨⟨pl,need⟩,cost⟩,low⟩,code⟩ := here
    refine ⟨pl,need,cost,?_⟩
    split at low
    · next K lk =>
      have := of_decide_eq_true low
      subst this
      intro H σ o pre
      refine builds sane zero fit (fun k => ?_) lk (all _ my) pre
      simpa [k] using code
    · cases low
  · cases run

end Hence.Core
