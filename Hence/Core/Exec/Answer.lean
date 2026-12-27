import Hence.Core.Exec.Abi

/-! What a caller reads from the answer of a contract. `results` is part of the statement of every certificate. The rest says when the caller
reads the values that the other one has returned. -/
namespace Hence.Core
open EVM (Bytes modulus)

namespace Abi

/-- Return data by its output types. An acknowledgement may be empty. -/
def results (outs : List Spec.Slot) (data : Bytes) : Option (List Nat) :=
  if data = [] ∧ outs.map (·.wire) = [.ack] ∧ (Spec.flat outs).length = 1 then some [1]
  else if data.length < 32 * words outs then none
  else some (values (Spec.flat outs)
    ((List.range (words outs)).map fun i => EVM.read 32 (data.drop (32*i))))

/-- What a caller makes of the bytes of an answer: it reads them by its own declaration, and old code cuts each value to its type. -/
def heard (sig : Spec.Signature) (data : Bytes) : Spec.Reply :=
  ((results sig.outputs data).map fun vs => .returned (cuts sig.wide sig.outputs vs)).getD (.failed [])

/-- Computed: an answer with these types can be read back without loss. -/
def plain (outs : List Spec.Slot) : Bool :=
  outs.all Slot.static && (Spec.flat outs).all fun s => fits s.wire

/-- The type allows every number that the wire carries, as `UInt` and `uint256` do in a word of 256 bits. -/
def Slot.wide (s : Spec.Slot) : Bool :=
  match s.ty.bound, s.wire with
  | none, _ => true
  | some b, .uint bits => 2^bits ≤ b
  | some b, .bytes32 => 2^256 ≤ b
  | _, _ => false

theorem Slot.wide_accepts {s : Spec.Slot} (h : Slot.wide s = true) (n : Nat) : s.accepts n = s.wire.carries n := by
  unfold Slot.wide at h
  unfold Spec.Slot.accepts Spec.Ty.has
  cases b : s.ty.bound with
  | none => rfl
  | some b' =>
    rw [b] at h
    cases w : s.wire <;> rw [w] at h <;> simp only [decide_eq_true_eq,Bool.false_eq_true] at h
    all_goals
      simp only [Option.all_some,Spec.Wire.carries,Bool.and_eq_right_iff_imp,decide_eq_true_eq]
      exact fun l => Nat.lt_of_lt_of_le l h

/-- The same values on the wire. Names do not matter, and a caller may take a truth value for an
    acknowledgement. -/
def Slot.like (mine theirs : Spec.Slot) : Bool :=
  (mine.ty == theirs.ty || Slot.wide mine && Slot.wide theirs) && mine.count == theirs.count &&
    (mine.wire == theirs.wire || mine.wire == .ack && theirs.wire == .bool)

def alike : List Spec.Slot → List Spec.Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => Slot.like a b && alike as bs
  | _, _ => false

end Abi

/-! ### What one contract hears of another one -/

namespace Spec

/-- The results that a contract declares for what is called. A plain payment has none. -/
def declares (q : Core.Spec) : Input → List Slot
  | .method sig _ => ((q.methods.find? (·.canonical == sig)).map (·.outputs)).getD []
  | .plain | .invalid => []

/-- The address that a request goes to. The address of a new contract is not known before. -/
def Request.to : Request → Option Nat
  | .call a .. | .send a .. => some a
  | .create .. => none

/-- The ether that goes along. -/
def Request.paid : Request → Nat
  | .call _ v .. | .send _ v _ | .create _ _ _ v => v

/-- What the contract `p` reads from the bytes of this request. A method is chosen by its selector, so it can have another name than the one
    that the caller has declared. -/
def Request.seen (p : Core.Spec) : Request → Input
  | .call _ _ sig args _ => Abi.input p (EVM.write 4 (EVM.methodID sig.canonical) ++ Abi.encode sig.inputs args)
  | .send .. => Abi.input p []
  | .create .. => .invalid

/-- What the caller gets when the other one returns the values `vs` and declares them as `outs`. The answer travels as bytes, and the caller
    reads them by its own declaration, as `Abi.reply` says for the chain. If it expects less, it does not see the rest. If there are too
    few bytes, its call fails. Old code cuts each value to its type. -/
def Request.hears (outs : List Slot) (vs : List Nat) : Request → Reply
  | .call _ _ sig _ _ => Abi.heard sig (Abi.encode outs vs)
  | .send .. => .returned []
  | .create .. => .failed []

end Spec

/-! ### The results of a method have the declared types -/

namespace Spec
variable {p : Core.Spec} {c : Ctx}

/-- Every end of the flow returns values of these types. -/
def Flow.Typed (outs : List Slot) : Flow → Prop
  | .done r => accepts outs r.values = true
  | .fail _ | .stuck => True
  | .call _ _ k => ∀ s a, (k s a).Typed outs

private theorem finish_typed {first : Bool} {outs : List Slot} {vs : List Nat} {f : Frame} :
    (finish p first outs vs f).Typed outs := by
  unfold finish
  split
  · trivial
  next ok => split <;> first | trivial | exact Classical.not_not.mp ok

private theorem step_typed {outs : List Slot} {first : Bool} {f : Frame} {next : Frame → Flow} (st : Step)
    (ok : ∀ g, (next g).Typed outs) : (st.run p first c f next).Typed outs := by
  cases st <;> unfold Step.run <;> dsimp only
  all_goals
    repeat' first
      | trivial
      | exact ok _
      | (intro s a; dsimp only)
      | split

private theorem body_typed {outs : List Slot} {first : Bool} (body : Body) : ∀ {f : Frame}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs g, (back vs g).Typed outs) →
    (∀ g, (next g).Typed outs) → (body.run p first c f back next).Typed outs := by
  induction body with
  | stop => intro f back next _ hn; exact hn _
  | ret es => intro f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih => intro f back next hb hn; rw [Body.run]; exact step_typed st fun g => ih hb hn
  | branch _ test yes no rest iy ino ir =>
    intro f back next hb hn
    rw [Body.run]
    split
    · trivial
    · exact ino hb fun g => ir hb hn
    · exact iy hb fun g => ir hb hn
  | inline _ _ _ args body rest ib ir =>
    intro f back next hb hn
    rw [Body.run]
    split
    · trivial
    · exact ib (fun vs g => ir hb hn) fun g => ir hb hn

theorem Flow.Typed.after {outs : List Slot} {g : Flow} {xs : List Exchange} : ∀ {f : Flow}, f.Typed outs →
    f.after xs = some g → g.Typed outs := by
  induction xs with
  | nil => intro f h e; cases f <;> cases e <;> exact h
  | cons x xs ih =>
    intro f h e
    cases f with
    | call q w k =>
      rw [Flow.after] at e
      split at e
      · exact ih (h _ _) e
      · contradiction
    | done | fail | stuck => cases e

theorem Method.flow_typed {m : Method} {first : Bool} {s : State} {args : List Nat} : (m.flow p first s c args).Typed m.outputs := by
  unfold Method.flow
  split
  · trivial
  split
  · trivial
  exact body_typed m.body (fun _ _ => finish_typed) fun _ => finish_typed

/-- A method returns values of its result types. -/
theorem enter_typed {s : State} {sig : String} {args : List Nat} {m : Method}
    (found : p.methods.find? (·.canonical == sig) = some m) : (p.enter s c (.method sig args)).Typed m.outputs := by
  unfold Spec.enter
  dsimp only
  rw [found]
  dsimp only
  exact m.flow_typed

end Spec

namespace Exec
open EVM

theorem read_append (n : Nat) (bs zs : Bytes) (h : n ≤ bs.length) :
    read n (bs ++ zs) = read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [EVM.read,List.cons_append,List.headD_cons,List.tail_cons]
      rw [ih bs (by simpa using h)]

end Exec

namespace Abi

section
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
    if w = .pair then v < 2^512 else Wire.word w v < 2^256 ∧ Wire.value w (Wire.word w v) = v := by
  have pow {a : Nat} (x : v < 2^a) (h : a ≤ 256) : v < 2^256 ∧ v = v :=
    ⟨Nat.lt_of_lt_of_le x (Nat.pow_le_pow_right (by decide) h),rfl⟩
  cases w with
  | uint bits => exact pow (of_decide_eq_true h) (of_decide_eq_true ok)
  | int bits =>
    have : bits ≤ 256 := of_decide_eq_true ok
    exact pow (of_decide_eq_true h) (by omega)
  | address => exact pow (of_decide_eq_true h) (by decide)
  | bool => exact pow (a := 1) (of_decide_eq_true h) (by decide)
  | ack => exact pow (a := 1) (of_decide_eq_true h) (by decide)
  | bytes32 => exact ⟨of_decide_eq_true h,rfl⟩
  | bytes count =>
    have small : v < 2^(8*count) := of_decide_eq_true h
    have most : count ≤ 32 := of_decide_eq_true ok
    have pos : 0 < 2^(8*(32-count)) := Nat.pow_pos (by decide)
    refine ⟨?_,?_⟩
    · refine Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right small pos) ?_
      rw [← Nat.pow_add]; congr 1; omega
    · change (if v * 2^(8*(32-count)) % 2^(8*(32-count)) = 0 then v * 2^(8*(32-count)) / 2^(8*(32-count)) else modulus) = v
      rw [ite_eq_left (Nat.mul_mod_left _ _),Nat.mul_div_cancel _ pos]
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
    (h : ∀ x ∈ ss.zip vs, if x.1.wire = .pair then x.2 < 2^512 else
      Wire.word x.1.wire x.2 < 2^256 ∧ Wire.value x.1.wire (Wire.word x.1.wire x.2) = x.2) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) (Wire.word s.wire v)) ++ rest)) = vs := by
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
        rw [words,show Wire.word s.wire v = v by rw [pair]; rfl,Nat.mul_succ,Nat.mul_one,write_split,List.append_assoc,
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
        rw [words,Nat.mul_one,Nat.add_comm 1,front,word_mod bound.1 e]
        unfold values
        split
        · next x _ => exact absurd x pair
        · rw [tail,bound.2]

/-- Encoded values come back. -/
theorem values_encoded (ss : List Slot) (vs : List Nat) (rest : Bytes)
    (ok : ∀ s ∈ ss, fits s.wire = true) (len : ss.length = vs.length)
    (h : ((ss.zip vs).all fun (s,n) => s.accepts n) = true) :
    values ss (split 32 ((ss.map fun s => Wire.words s.wire).sum)
      (((ss.zip vs).flatMap fun (s,v) => write (32 * Wire.words s.wire) (Wire.word s.wire v)) ++ rest)) = vs := by
  refine values_written ss vs rest len fun (s,v) m => ?_
  have here := List.all_eq_true.mp h _ m
  simp only [Slot.accepts,Bool.and_eq_true] at here
  exact carried (ok s (List.of_mem_zip m).1) here.2

end

private theorem encoded_length {ss : List Spec.Slot} {vs : List Nat} (len : ss.length = vs.length) :
    ((ss.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) (Wire.word s.wire v)).length =
      32 * (ss.map fun s => Wire.words s.wire).sum := by
  induction ss generalizing vs with
  | nil => rfl
  | cons s ss ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      rw [List.zip_cons_cons,List.flatMap_cons,List.length_append,EVM.write_length,ih (Nat.succ.inj len),
        List.map_cons,List.sum_cons,Nat.mul_add]

/-- The words of these values, and what they are read as. -/
theorem encode_back {ss : List Spec.Slot} {vs : List Nat} (ok : plain ss = true)
    (typed : Spec.accepts ss vs = true) : (encode ss vs).length = 32 * words ss ∧
      values (Spec.flat ss) (split 32 (words ss) (encode ss vs)) = vs := by
  unfold plain at ok
  rw [Bool.and_eq_true] at ok
  unfold Spec.accepts at typed
  rw [Bool.and_eq_true,beq_iff_eq] at typed
  have same := encode_static ok.1 vs
  have back := values_encoded (Spec.flat ss) vs [] (List.all_eq_true.mp ok.2) typed.1 typed.2
  rw [List.append_nil,← same] at back
  exact ⟨by rw [same]; exact encoded_length typed.1,back⟩

private theorem alike_flat {as bs : List Spec.Slot} (h : alike as bs = true) :
    alike (Spec.flat as) (Spec.flat bs) = true := by
  have many (a b : Spec.Slot) (e : Slot.like a b = true) (n : Nat) {xs ys : List Spec.Slot} (r : alike xs ys = true) :
      alike (List.replicate n {a with count := none} ++ xs) (List.replicate n {b with count := none} ++ ys) = true := by
    induction n with
    | zero => exact r
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,alike,Bool.and_eq_true]
      refine ⟨?_,ih⟩
      unfold Slot.like at e ⊢
      simp only [Bool.and_eq_true] at e ⊢
      exact ⟨⟨e.1.1,beq_self_eq_true _⟩,e.2⟩
  fun_induction alike as bs with
  | case1 => rfl
  | case2 a as b bs ih =>
    rw [Bool.and_eq_true] at h
    have count : a.count = b.count := by
      have := h.1; unfold Slot.like at this; simp only [Bool.and_eq_true,beq_iff_eq] at this; exact this.1.2
    unfold Spec.flat
    rw [List.flatMap_cons,List.flatMap_cons,count]
    exact many a b h.1 _ (ih h.2)
  | case3 => cases h

/-- Lists of single values that are alike carry, encode and decode the same. -/
private theorem alike_same {as bs : List Spec.Slot} (h : alike as bs = true) (vs ws : List Nat) :
    as.length = bs.length ∧
    ((as.zip vs).all fun (s,n) => s.accepts n) = ((bs.zip vs).all fun (s,n) => s.accepts n) ∧
    ((as.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) (Wire.word s.wire v)) =
      ((bs.zip vs).flatMap fun (s,v) => EVM.write (32 * Wire.words s.wire) (Wire.word s.wire v)) ∧
    (as.map fun s => Wire.words s.wire) = (bs.map fun s => Wire.words s.wire) ∧ values as ws = values bs ws := by
  fun_induction alike as bs generalizing vs ws with
  | case1 => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | case2 a as b bs ih =>
    rw [Bool.and_eq_true] at h
    obtain ⟨like,rest⟩ := h
    unfold Slot.like at like
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at like
    have words : Wire.words a.wire = Wire.words b.wire := by
      rcases like.2 with e | ⟨e,e'⟩
      · rw [e]
      · rw [e,e']; rfl
    have word (v : Nat) : Wire.word a.wire v = Wire.word b.wire v := by
      rcases like.2 with e | ⟨e,e'⟩
      · rw [e]
      · rw [e,e']; rfl
    have carries (n : Nat) : a.accepts n = b.accepts n := by
      have wires : a.wire.carries n = b.wire.carries n := by
        rcases like.2 with e | ⟨e,e'⟩
        · rw [e]
        · rw [e,e']; rfl
      rcases like.1.1 with e | ⟨e,e'⟩
      · unfold Spec.Slot.accepts; rw [e,wires]
      · rw [Slot.wide_accepts e,Slot.wide_accepts e',wires]
    refine ⟨congrArg (·+1) (ih rest [] []).1,?_,?_,?_,?_⟩
    · cases vs with
      | nil => rfl
      | cons v vs => simp only [List.zip_cons_cons,List.all_cons,carries,(ih rest vs []).2.1]
    · cases vs with
      | nil => rfl
      | cons v vs => simp only [List.zip_cons_cons,List.flatMap_cons,words,word,(ih rest vs []).2.2.1]
    · rw [List.map_cons,List.map_cons,words,(ih rest [] []).2.2.2.1]
    · cases ws with
      | nil => rfl
      | cons w ws =>
        have tail (ws) := (ih rest [] ws).2.2.2.2
        rcases like.2 with e | ⟨e,e'⟩
        · unfold values; rw [e]; split <;> simp only [tail]
        · unfold values; rw [e,e']; dsimp only; rw [tail]; rfl
  | case3 => cases h

/-- The caller encodes what the callee would encode. -/
theorem alike_encode {as bs : List Spec.Slot} (h : alike as bs = true) (ok : plain bs = true) (vs : List Nat) :
    encode as vs = encode bs vs := by
  have flat := alike_flat h
  have static_ : ∀ s ∈ Spec.flat as, Wire.static s.wire = true := by
    have there : ∀ s ∈ Spec.flat bs, fits s.wire = true := by
      unfold plain at ok
      rw [Bool.and_eq_true] at ok
      exact List.all_eq_true.mp ok.2
    generalize Spec.flat as = xs at flat
    generalize Spec.flat bs = ys at flat there
    fun_induction alike xs ys with
    | case1 => exact fun _ m => nomatch m
    | case2 a as b bs ih =>
      rw [Bool.and_eq_true] at flat
      refine List.forall_mem_cons.mpr ⟨?_,ih flat.2 fun s m => there s (List.mem_cons_of_mem _ m)⟩
      have fit := there b List.mem_cons_self
      have like := flat.1
      unfold Slot.like at like
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at like
      rcases like.2 with e | ⟨e,_⟩
      · rw [e]; revert fit; cases b.wire <;> first | exact fun _ => rfl | exact fun x => nomatch x
      · rw [e]; rfl
    | case3 => cases flat
  have both : plain bs = true := ok
  unfold plain at both
  rw [Bool.and_eq_true] at both
  rw [encode_static both.1 vs,← (alike_same flat vs []).2.2.1]
  exact layout_static fun a m => static_ _ (List.of_mem_zip m).1

theorem alike_accepts {as bs : List Spec.Slot} (h : alike as bs = true) (vs : List Nat) :
    Spec.accepts as vs = Spec.accepts bs vs := by
  have ⟨len,all,_⟩ := alike_same (alike_flat h) vs []
  unfold Spec.accepts
  rw [len,all]

/-- The caller reads the values that the callee returned. -/
theorem alike_results {as bs : List Spec.Slot} {vs : List Nat} (h : alike as bs = true) (ok : plain bs = true)
    (typed : Spec.accepts bs vs = true) : results as (encode bs vs) = some vs := by
  have ⟨size,back⟩ := encode_back ok typed
  have ⟨len,_,_,widths,_⟩ := alike_same (alike_flat h) [] []
  have words_ : words as = words bs := by unfold words; rw [widths]
  unfold results
  rw [ite_eq_right,ite_eq_right (by omega),words_,(alike_same (alike_flat h) [] _).2.2.2.2]
  · exact congrArg some back
  rintro ⟨empty,wire,one⟩
  -- one acknowledgement takes one word, so there is an answer
  have : words as = 1 := by
    clear h size back len widths words_ empty
    rcases as with _ | ⟨s,_ | ⟨u,rest⟩⟩
    · cases wire
    · have wire : s.wire = .ack := (List.cons.inj wire).1
      unfold Spec.flat at one
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_replicate] at one
      unfold words Spec.flat
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,one,List.replicate_succ,List.replicate_zero,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wire]
      rfl
    · cases (List.cons.inj wire).2
  have := congrArg List.length empty
  rw [size,List.length_nil] at this
  omega

/-- The caller hears the values that the callee returned. They have its types, so old code cuts nothing. -/
theorem heard_alike {sig : Spec.Signature} {outs : List Spec.Slot} {vs : List Nat} (h : alike sig.outputs outs = true)
    (ok : plain outs = true) (typed : Spec.accepts outs vs = true) : heard sig (encode outs vs) = .returned vs := by
  unfold heard
  rw [alike_results h ok typed]
  simp only [Option.map_some,Option.getD_some,cuts_accepts ((alike_accepts h vs).trans typed)]

/- A selector is a concrete Keccak hash. Nothing here depends on its value. -/
section
attribute [local irreducible] EVM.methodID

/-- The callee reads the method and the arguments that the caller asked for. -/
theorem input_encode {p : Core.Spec} {m : Spec.Method} {args : List Nat} (mem : m ∈ p.methods)
    (apart : (p.methods.map fun m => EVM.methodID m.canonical).Nodup) (ok : plain m.inputs = true)
    (typed : Spec.accepts m.inputs args = true) :
    input p (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args) = .method m.canonical args := by
  have ⟨size,back⟩ := encode_back ok typed
  have four := EVM.write_length 4 (EVM.methodID m.canonical)
  have sel : EVM.read 4 (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args) = EVM.methodID m.canonical := by
    rw [read_front]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (EVM.methodID_lt _) (show (2:Nat)^32 = 256^4 by decide))
  have found : p.methods.find? (fun x => EVM.methodID x.canonical = EVM.methodID m.canonical) = some m := by
    generalize p.methods = ms at mem apart
    induction ms with
    | nil => cases mem
    | cons x xs ih =>
      rw [List.map_cons,List.nodup_cons] at apart
      by_cases e : EVM.methodID x.canonical = EVM.methodID m.canonical
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact List.find?_cons_of_pos (by simp)
        · exact absurd (e ▸ List.mem_map_of_mem mem) apart.1
      · rw [List.find?_cons_of_neg (by simpa using e)]
        rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd rfl e
        · exact ih mem apart.2
  unfold input
  rw [ite_eq_right (fun e => by
    have := congrArg List.length e
    rw [List.length_append,four,List.length_nil] at this; omega)]
  unfold target
  rw [ite_eq_right (by rw [List.length_append,four]; omega),sel,found]
  dsimp only
  have static : m.inputs.all Slot.static = true := by
    unfold plain at ok; rw [Bool.and_eq_true] at ok; exact ok.1
  rw [lies_static static,received_static static,ite_eq_right (by rw [List.length_append,four,size]; rintro (⟨h,_⟩ | h); omega; cases h)]
  refine congrArg (Spec.Input.method m.canonical)
    ((congrArg (trim p.decoding m.inputs) (Eq.trans (congrArg (values _) ?_) back)).trans (trim_accepts typed))
  unfold head split
  refine List.map_congr_left fun i _ => ?_
  rw [← List.drop_drop,show (EVM.write 4 (EVM.methodID m.canonical) ++ encode m.inputs args).drop 4 = encode m.inputs args from
    by have := List.drop_left (l₁ := EVM.write 4 (EVM.methodID m.canonical)) (l₂ := encode m.inputs args); rwa [four] at this]

/-- No method has this selector, and there is no `receive any()`. -/
theorem input_none {p : Core.Spec} {sig : String} (closed : p.any = false) (none_ : ∀ m ∈ p.methods, EVM.methodID m.canonical ≠ EVM.methodID sig) (bs : Bytes) :
    input p (EVM.write 4 (EVM.methodID sig) ++ bs) = .invalid := by
  have four := EVM.write_length 4 (EVM.methodID sig)
  have sel : EVM.read 4 (EVM.write 4 (EVM.methodID sig) ++ bs) = EVM.methodID sig := by
    rw [read_front]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (EVM.methodID_lt _) (show (2:Nat)^32 = 256^4 by decide))
  unfold input
  rw [ite_eq_right (fun e => by
    have := congrArg List.length e
    rw [List.length_append,four,List.length_nil] at this; omega)]
  have : target p (EVM.write 4 (EVM.methodID sig) ++ bs) = none := by
    unfold target
    rw [ite_eq_right (by rw [List.length_append,four]; omega),sel]
    exact List.find?_eq_none.mpr fun m mem => by simpa using none_ m mem
  rw [this]
  simp [Spec.receiver,closed]
end

end Abi
end Hence.Core
