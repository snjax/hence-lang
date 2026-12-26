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
open Spec (Wire Slot flat accepts)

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

/-- What `received` can read: a string, or a value that fits its words. -/
def Slot.fits (s : Slot) : Bool := s.wire matches .string || Abi.fits s.wire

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

/-- Words come back if every value fits its own. -/
theorem values_written (ss : List Slot) (vs : List Nat) (rest : Bytes) (len : ss.length = vs.length)
    (h : ∀ x ∈ ss.zip vs, if x.1.wire = .pair then x.2 < 2^512 else x.2 < 2^256) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) v) ++ rest)) = vs := by
  have e : (256:Nat)^32 = 2^256 := by rw [show 256 = 2^8 from rfl,← Nat.pow_mul]
  induction ss generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases len
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      have tail := ih vs (Nat.succ.inj len) fun x m => h x (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ m)
      have bound := h (s,v) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      dsimp only at bound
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

/-- Encoded values come back. -/
theorem values_encoded (ss : List Slot) (vs : List Nat) (rest : Bytes)
    (ok : ∀ s ∈ ss, fits s.wire = true) (len : ss.length = vs.length)
    (h : ((ss.zip vs).all fun (s,n) => s.accepts n) = true) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) v) ++ rest)) = vs := by
  refine values_written ss vs rest len fun (s,v) m => ?_
  have here := List.all_eq_true.mp h _ m
  simp only [Slot.accepts,Bool.and_eq_true] at here
  exact carried (ok s (List.of_mem_zip m).1) here.2

/-- The words of the head fit, those that point to a string included. -/
theorem fronts_fit (xs : List (Slot × Nat)) (next : Nat) (ok : ∀ x ∈ xs, Slot.fits x.1 = true ∧ x.1.accepts x.2 = true)
    (small : next + (xs.flatMap fun (s,v) => tail s v).length < 2^64) :
    ∀ x ∈ (xs.map (·.1)).zip (fronts next xs), if x.1.wire = .pair then x.2 < 2^512 else x.2 < 2^256 := by
  induction xs generalizing next with
  | nil => nofun
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    rw [List.flatMap_cons,List.length_append,← Nat.add_assoc] at small
    intro y m
    rw [List.map_cons,fronts,List.zip_cons_cons] at m
    rcases List.mem_cons.mp m with rfl | m
    · have ⟨fit,ok⟩ := ok (s,v) List.mem_cons_self
      dsimp only at fit ok ⊢
      by_cases text : s.wire = .string
      · rw [text]
        exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) small)
          (show 2^64 < 2^256 by decide)
      · unfold Slot.fits at fit
        simp only [Slot.accepts,Bool.and_eq_true] at ok
        have here := carried (w := s.wire) (v := v)
          (by cases e : s.wire <;> first | (rw [e] at fit; exact fit) | exact absurd e text) ok.2
        have same : (match s.wire with | .string => next | _ => v) = v := by
          split
          · next e => exact absurd e text
          · rfl
        exact Eq.mpr (congrArg (fun n => if s.wire = .pair then n < 2^512 else n < 2^256) same) here
    · exact ih _ (fun x m => ok x (List.mem_cons_of_mem _ m)) small y m

/-- Decoding gives back the arguments, strings included. -/
theorem received_encoded {slots : List Slot} {args : List Nat} (fit : (flat slots).all Slot.fits = true)
    (typed : accepts slots args = true) (small : (encode slots args).length < 2^64) :
    lies slots (encode slots args) (split 32 (words slots) (encode slots args)) = true ∧
      received slots (encode slots args) (split 32 (words slots) (encode slots args)) = args := by
  unfold accepts at typed
  rw [Bool.and_eq_true,beq_iff_eq] at typed
  have one : ((flat slots).zip args).map (·.1) = flat slots := List.map_fst_zip (Nat.le_of_eq typed.1)
  have two : ((flat slots).zip args).map (·.2) = args := List.map_snd_zip (Nat.le_of_eq typed.1.symm)
  have sum : (((flat slots).zip args).map fun (s,_) => Wire.words s.wire).sum = words slots := by
    rw [zip_words typed.1]; rfl
  have good : ∀ x ∈ (flat slots).zip args, Slot.fits x.1 = true ∧ x.1.accepts x.2 = true := fun x m =>
    ⟨List.all_eq_true.mp fit _ (List.of_mem_zip m).1,List.all_eq_true.mp typed.2 x m⟩
  unfold lies received
  unfold encode layout at small ⊢
  rw [sum] at small ⊢
  generalize (flat slots).zip args = xs at *
  have long : (heads (32*words slots) xs).length = 32*words slots := by rw [heads_length,sum]
  have back := tails_back xs (heads (32*words slots) xs) small
  rw [List.length_append,long] at small
  have front := values_written (xs.map (·.1)) (fronts (32*words slots) xs) (xs.flatMap fun (s,v) => tail s v)
    (by rw [List.length_map,fronts_length]) (fronts_fit xs _ good small)
  rw [← heads_fronts,List.map_map] at front
  rw [show (List.map ((fun s => Wire.words s.wire) ∘ fun x => x.1) xs).sum = words slots from sum] at front
  rw [long,one,two] at back
  rw [one] at front
  rw [front]
  exact back

/-- So the usual creation code does what the specification says for its arguments. -/
theorem create_encoded {p : Core.Spec} (fit : (flat p.creation.inputs).all Slot.fits = true)
    (taken : p.creation.inputs.all Slot.taken = true) (small : size p.creation.inputs < 2^64) {args : List Nat}
    (typed : accepts p.creation.inputs args = true) (c : Spec.Ctx) :
    create p c (encode p.creation.inputs args) = p.create c args := by
  have same : (flat p.creation.inputs).length = args.length := by
    have typed := typed
    unfold accepts at typed
    rw [Bool.and_eq_true,beq_iff_eq] at typed
    exact typed.1
  have length := encode_length same
  have long : (encode p.creation.inputs args).length < 2^64 := by
    rw [length]; exact Nat.lt_of_le_of_lt (extent_le taken typed) small
  have ⟨inside,back⟩ := received_encoded fit typed long
  have enough : 32*words p.creation.inputs ≤ (encode p.creation.inputs args).length := by
    rw [length]; exact Nat.le_add_right _ _
  unfold create
  dsimp only
  rw [inside,back]
  exact ite_eq_right fun h => h.elim (Nat.not_lt_of_le enough) nofun

end Abi

namespace Exec

/-- The head of the arguments that an initcode of length `n` finds behind itself. -/
def behind (P : Package) (n : Nat) (σ : Val) : List Nat :=
  (List.range (Abi.words P.spec.creation.inputs)).map fun i => read 32 ((σ.buf .code).drop (n+32*i))

/-- These arguments. -/
def supplied (P : Package) (n : Nat) (σ : Val) : List Nat :=
  Abi.received P.spec.creation.inputs ((σ.buf .code).drop n) (behind P n σ)

/-- The bytes behind the initcode are too few for the arguments, or a string does not lie inside of them. -/
def Scant (P : Package) (n : Nat) (σ : Val) : Prop :=
  (σ.buf .code).length < n + 32*Abi.words P.spec.creation.inputs ∨
    Abi.lies P.spec.creation.inputs ((σ.buf .code).drop n) (behind P n σ) = false

instance (P : Package) (n : Nat) (σ : Val) : Decidable (Scant P n σ) := inferInstanceAs (Decidable (_ ∨ _))

/-- What the prover owes for one path of the initcode. -/
def Leaf.Founds (P : Package) (n : Nat) (l : Leaf) (rows : List Row) [Hash] (σ : Val) : Prop :=
  let flow := P.spec.create (ctx σ.base σ.frame) (supplied P n σ)
  match l.kind with
  | .fault => False
  | .reverted => (Scant P n σ ∧ l.data.den σ = []) ∨
      (¬ Scant P n σ ∧ ∃ why, flow.Fails why ∧ l.data.den σ = Abi.failure P.spec why)
  | .returned => ¬ Scant P n σ ∧ ∃ r, flow = .done r ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Wrote P σ rows Spec.State.empty r.state

/-- `n` is the length of the initcode without arguments. -/
def Founding (P : Package) (n : Nat) (l : Leaf) : Basis → Prop
  | .closed | .barred _ => False
  | .void => l.Void
  | .table L => ∀ [Hash] (σ : Val), σ.WF → l.state.holds σ → L.Holds σ Spec.State.empty →
    σ.frame.readOnly = false → n ≤ (σ.buf .code).length → P.Ticks σ.base.ledger.state.timestamp.val →
    l.Founds P n L.writes σ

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
  decide (init.length = n) && P.sane && (Spec.flat P.spec.creation.inputs).all Abi.Slot.fits &&
  decide (init.length + Abi.size P.spec.creation.inputs ≤ 49152) &&
  EVM.Deployment.validCode P.runtime &&
  (match exec (Code.ofBytes init) fuel {} with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,b) => l.plain && (l.owed.isNone && l.state.sent.isEmpty) && decide (l.state.need ≤ need) &&
    decide (l.state.cost + EVM.Deployment.deposit P.runtime ≤ need) &&
    (match b with | .table L => l.lowers P L | .closed | .void | .barred _ => true) &&
    (l.kind != .returned || l.carries P init)

namespace Exec
variable [H : Hash] {P : Package} {init : Bytes} {l : Leaf} {σ : Val} {o : Order}

theorem Leaf.Presumes.code (h : l.Presumes P init σ o) : σ.buf .code = P.initcode init o := by
  unfold Val.buf
  rw [h.base,h.frame]
  exact ite_eq_left rfl

/-- The specification decodes the bytes that the code finds behind the initcode. -/
theorem Leaf.Presumes.flow (h : l.Presumes P init σ o) (c : Spec.Ctx) : Abi.create P.spec c o.data =
    if Scant P init.length σ then .fail .empty else P.spec.create c (supplied P init.length σ) := by
  have words : behind P init.length σ = Abi.split 32 (Abi.words P.spec.creation.inputs) o.data := by
    unfold behind Abi.split
    refine List.map_congr_left fun i _ => ?_
    rw [h.code,Package.initcode,← List.drop_drop,List.drop_left]
  have size : (σ.buf .code).length < init.length + 32*Abi.words P.spec.creation.inputs ↔
      o.data.length < 32*Abi.words P.spec.creation.inputs := by
    rw [h.code,Package.initcode,List.length_append]; omega
  have scant : Scant P init.length σ ↔ o.data.length < 32*Abi.words P.spec.creation.inputs ∨
      Abi.lies P.spec.creation.inputs o.data (Abi.split 32 (Abi.words P.spec.creation.inputs) o.data) = false := by
    unfold Scant
    rw [size,words,h.code,Package.initcode,List.drop_left]
  unfold Exec.supplied
  rw [words]
  simp only [scant]
  rw [h.code,Package.initcode,List.drop_left]
  rfl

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
    rw [h.blank,h.bare]
    have : P.cells Spec.State.empty = fun _ => 0 := by
      funext c; unfold Package.cells; split
      · exact Piece.of_zero _
      · rfl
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
    have part : ((init ++ o.data).drop off).take n = P.runtime := by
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
  have wire : P.spec.creation.inputs.all Abi.Slot.taken = true := by
    simp only [Package.sane,Abi.static,Bool.and_eq_true] at sane
    exact sane.2.1.1.1.1.1.1.2
  have complete : P.housed = true := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.2
  have formed : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
  refine ⟨complete,formed,size,deposit,fun c args ok => Abi.create_encoded fits wire (by omega) ok c,?_⟩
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
    | .closed, _, no | .barred _, _, no => exact no.elim
    | .void, _, void => exact (void σ h.wf h.path).elim
    | .table L, low, cond =>
    have lk := Leaf.lowers_is low
    have ⟨eqs,_,stand⟩ := lower_holds sane h.placed .empty (fun e m => by rw [none_] at m; contradiction) lk
    have ask := cond σ h.wf h.path eqs (by rw [h.frame]; rfl)
      (by rw [h.code,Package.initcode,List.length_append]; omega) h.tick
    unfold Leaf.Founds at ask
    unfold Leaf.Begins
    dsimp only at ask ⊢
    rw [h.flow]
    cases k : l.kind with
    | fault => rw [k] at ask; exact ask
    | reverted =>
      rw [k] at ask
      rcases ask with ⟨scant,none_⟩ | ⟨full,ask⟩
      · rw [ite_eq_left scant]; exact ⟨.empty,.now,none_⟩
      · rw [ite_eq_right full]; exact ask
    | returned =>
      rw [k] at ask
      obtain ⟨full,r,flow,logs,state⟩ := ask
      rw [ite_eq_right full]
      have data := h.returns (by simpa [k] using out)
      refine ⟨data,r,flow,Spec.create_valid flow,logs,?_⟩
      rw [← state.holds]
      have epoch : l.state.epoch = 0 := by
        unfold Leaf.plain at plain
        simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
        exact plain.1.1
      have stand := stand once
      unfold Leaf.tables Val.tables at stand
      rw [epoch,ite_eq_left rfl,h.bare] at stand
      rwa [show σ.store 0 = fun _ => 0 from h.blank] at stand
  · cases run

end Hence.Core
