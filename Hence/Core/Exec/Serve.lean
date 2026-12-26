import Hence.Core.Exec.Solver

/-! From the certificate of a library to what the contract that asks it may use.

`Help.of` reads everything from the package of the library and its source. `Package.helped` computes that the
places in the code of the contract are those that its package names. The only thing left to prove is
arithmetic about the bounds of the arguments: the constraint has a greatest solution that fits the answer. -/
namespace Hence.Core
open World World.Execution
open World.Calls (precompile)
open EVM (Hash modulus)

/-- One word that carries a number. -/
def Spec.Slot.plain (s : Spec.Slot) : Bool := decide (s.ty = .uint) && decide (s.wire = .uint 256) && s.count.isNone

theorem Spec.Slot.plain_eq {s : Spec.Slot} (h : s.plain = true) : s.ty = .uint ∧ s.wire = .uint 256 ∧ s.count = none := by
  simp only [Spec.Slot.plain,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem Spec.flat_plain {slots : List Spec.Slot} (h : slots.all Spec.Slot.plain = true) : Spec.flat slots = slots := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have none_ := (Spec.Slot.plain_eq h.1).2.2
    obtain ⟨name,ty,wire,count⟩ := s
    cases none_
    unfold Spec.flat at ih ⊢
    rw [List.flatMap_cons,ih h.2]; rfl

theorem Spec.accepts_plain {slots : List Spec.Slot} (h : slots.all Spec.Slot.plain = true) {ws : List Nat}
    (len : ws.length = slots.length) (small : ∀ w ∈ ws, w < modulus) : Spec.accepts slots ws = true := by
  unfold Spec.accepts
  rw [Spec.flat_plain h]
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨len.symm,fun (s,w) m => ?_⟩
  have ⟨ms,mw⟩ := List.of_mem_zip m
  obtain ⟨ty,wire,_⟩ := Spec.Slot.plain_eq (List.all_eq_true.mp h s ms)
  unfold Spec.Slot.accepts Spec.Ty.has Spec.Ty.bound Spec.Wire.carries
  rw [ty,wire]
  simpa using small w mw

namespace Abi

theorem words_plain {slots : List Spec.Slot} (h : slots.all Spec.Slot.plain = true) : words slots = slots.length := by
  unfold words
  rw [Spec.flat_plain h]
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.sum_cons,ih h.2,(Spec.Slot.plain_eq h.1).2.1,List.length_cons]
    simp [Wire.words,Nat.add_comm]

theorem static_plain {slots : List Spec.Slot} (h : slots.all Spec.Slot.plain = true) : slots.all Slot.static = true :=
  List.all_eq_true.mpr fun s m => by
    unfold Slot.static; rw [(Spec.Slot.plain_eq (List.all_eq_true.mp h s m)).2.1]; rfl

theorem values_plain {slots : List Spec.Slot} (h : slots.all Spec.Slot.plain = true) {ws : List Nat}
    (len : ws.length = slots.length) : values (Spec.flat slots) ws = ws := by
  rw [Spec.flat_plain h]
  induction slots generalizing ws with
  | nil => cases ws with | nil => rfl | cons => cases len
  | cons s ss ih =>
    cases ws with
    | nil => cases len
    | cons w ws =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      unfold values
      rw [(Spec.Slot.plain_eq h.1).2.1]
      simp only [List.cons.injEq,true_and]
      exact ih h.2 (Nat.succ.inj len)

theorem encode_plain {slots : List Spec.Slot} (h : slots.all Spec.Slot.plain = true) {ws : List Nat}
    (len : ws.length = slots.length) : encode slots ws = ws.flatMap (EVM.write 32) := by
  have static : slots.all (fun s => Wire.static s.wire) = true := List.all_eq_true.mpr fun s m => by
    rw [(Spec.Slot.plain_eq (List.all_eq_true.mp h s m)).2.1]; rfl
  rw [encode_static static,Spec.flat_plain h]
  induction slots generalizing ws with
  | nil => cases ws with | nil => rfl | cons => cases len
  | cons s ss ih =>
    cases ws with
    | nil => cases len
    | cons w ws =>
      simp only [List.all_cons,Bool.and_eq_true] at h static
      rw [List.zip_cons_cons,List.flatMap_cons,List.flatMap_cons,ih h.2 (Nat.succ.inj len) static.2]
      dsimp only
      rw [(Spec.Slot.plain_eq h.1).2.1]; rfl

theorem head_length (data : EVM.Bytes) (n : Nat) : (head data n).length = n := by simp [head]

theorem head_small (data : EVM.Bytes) (n : Nat) : ∀ w ∈ head data n, w < modulus := by
  intro w m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact EVM.read_lt 32 _

/-- Words that were written can be read again. -/
theorem words_back {ws : List Nat} (small : ∀ w ∈ ws, w < modulus) :
    ((List.range ws.length).map fun i => EVM.read 32 ((ws.flatMap (EVM.write 32)).drop (32*i))) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    have first : EVM.read 32 (((w :: ws).flatMap (EVM.write 32)).drop (32*0)) = w := by
      rw [Nat.mul_zero,List.drop_zero,List.flatMap_cons]
      rw [Exec.read_append 32 _ _ (Nat.le_of_eq (EVM.write_length 32 w).symm),EVM.read_write]
      exact Nat.mod_eq_of_lt (small w List.mem_cons_self)
    rw [first]
    refine congrArg (w :: ·) (Eq.trans (List.map_congr_left fun i _ => ?_) (ih fun x m => small x (List.mem_cons_of_mem _ m)))
    rw [Function.comp_apply,List.flatMap_cons,Nat.mul_succ,Nat.add_comm,← List.drop_drop]
    congr 2

end Abi

namespace Exec

/-- The bounds under which the method was proved. -/
def Needs.law (N : Needs) (m : Spec.Method) : Law := (N.lookup m.canonical).getD .yes

/-- The constraint of the method has a greatest solution for all arguments within the bounds, and it fits the
answer. `top` is a number above it. -/
def Needs.Solvable (N : Needs) (m : Spec.Method) (top : Num) : Prop :=
  match Problem.of m.inputs.length 0 m.body with
  | .none => False
  | some (p,n) => ∀ args : List Nat, args.length = m.inputs.length → (∀ a ∈ args, a < modulus) →
    (N.law m).holds args 0 → (p.fits top n).holds args 0

/-- What a call of this method at `pc` gives, as the package of the library and its source say. -/
def Help.of (Q : Package) (N : Needs) (m : Spec.Method) (pc address : Nat) : Option Help :=
  match Problem.of m.inputs.length 0 m.body, Problem.of m.inputs.length (2+m.outputs.length) m.body with
  | some (_,n), some (q,k) =>
    if n = m.outputs.length ∧ k = n ∧ m.inputs.all Spec.Slot.plain ∧ m.outputs.all Spec.Slot.plain ∧
        Q.spec.methods.find? (fun x => EVM.methodID x.canonical = EVM.methodID m.canonical) = some m ∧
        Q.spec.methods.find? (·.canonical == m.canonical) = some m then
      some ⟨pc,address,EVM.methodID m.canonical,m.inputs.length,n,(Way.method m).claim Q,N.law m,q.says (joinAt 2 n)⟩
    else none
  | _, _ => none

/-- Computed: `law` is what the method expects, and `f` says that its constraint has a solution below `top`. -/
def Needs.poses (N : Needs) (m : Spec.Method) (top : Num) (law f : Law) : Bool :=
  match Problem.of m.inputs.length 0 m.body with
  | .none => false
  | some (p,n) => decide (N.law m = law) && decide (p.fits top n = f)

/-- What is left is a statement about numbers. -/
theorem Needs.Solvable.of {N : Needs} {m : Spec.Method} {top : Num} {law f : Law} (poses : N.poses m top law f = true)
    (all : ∀ args : List Nat, args.length = m.inputs.length → (∀ a ∈ args, a < modulus) → law.holds args 0 → f.holds args 0) :
    N.Solvable m top := by
  unfold Needs.poses at poses
  unfold Needs.Solvable
  split at poses
  · cases poses
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at poses
    intro args len small ok
    rw [poses.2]; exact all args len small (poses.1 ▸ ok)

/-- Statements about a list of numbers and about each number of it. -/
theorem listed_nil {P : List Nat → Prop} (h : P []) : ∀ args : List Nat, args.length = 0 → (∀ a ∈ args, a < modulus) → P args := by
  intro args len _
  cases args with
  | nil => exact h
  | cons => cases len

theorem listed_cons {P : List Nat → Prop} {k : Nat}
    (h : ∀ a, a < modulus → ∀ args : List Nat, args.length = k → (∀ a ∈ args, a < modulus) → P (a :: args)) :
    ∀ args : List Nat, args.length = k+1 → (∀ a ∈ args, a < modulus) → P args := by
  intro args len small
  cases args with
  | nil => cases len
  | cons a args =>
    exact h a (small a List.mem_cons_self) args (Nat.succ.inj len) fun x m => small x (List.mem_cons_of_mem _ m)

end Exec

open Exec in
/-- Computed: the places in the code that ask a library are the ones that the package names. -/
def Package.helped (P : Package) (helps : List Help) : Bool :=
  helps.all (fun h => P.text.byte h.pc == some 0xfa && !World.Calls.precompile (Fin.ofNat _ h.address)) &&
  P.libraries.all fun L => L.calls.all fun pc => helps.any (·.pc == pc)

open Exec in
theorem Package.Aided.of {P : Package} {helps : List Help} (ok : P.helped helps = true)
    (right : ∀ h ∈ helps, ∃ L, P.libraries.find? (·.calls.contains h.pc) = some L ∧ L.address = h.address ∧ h.Right L) :
    P.Aided helps := by
  simp only [Package.helped,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  refine ⟨fun h m => (ok.1 h m).1,fun h m => (ok.1 h m).2,fun found => ?_,fun none_ => ?_⟩
  · have pc := List.find?_some found
    have := right _ (List.mem_of_find?_eq_some found)
    rwa [of_decide_eq_true pc] at this
  · refine List.find?_eq_none.mpr fun L m asks => ?_
    have some_ := ok.2 L m _ (List.contains_iff_mem.mp asks)
    obtain ⟨h,mh,e⟩ := List.any_eq_true.mp some_
    exact List.find?_eq_none.mp none_ h mh (by simpa using e)

open Exec in
/-- The bytes of a library do what its source says, whoever created the account that holds them. -/
theorem Library.right {source : String} {Q : Package} {N : Needs} (lib : Library source Q N) {m : Spec.Method}
    {pc address : Nat} {h : Help} (of : Help.of Q N m pc address = some h) {top : Num} (solvable : N.Solvable m top)
    {L : LibraryAt} (same : L.runtime = Q.runtime) : h.Right L := by
  unfold Help.of at of
  split at of <;> try contradiction
  next p n q k read read' =>
  split at of <;> try contradiction
  next ok =>
  obtain ⟨rfl,rfl,inputs,outputs,select,named⟩ := ok
  cases of
  unfold Needs.Solvable at solvable
  rw [read] at solvable
  intro H j f b owner codeAt code words brief sane sized ro value len selector law ran
  dsimp only at owner len selector law ⊢
  have native : precompile f.owner = false := by
    unfold run at ran
    rw [codeAt] at ran
    cases e : precompile f.owner with
    | false => rfl
    | true => rw [e] at ran; contradiction
  have args := Abi.head_length f.data m.inputs.length
  have target : Abi.target Q.spec f.data = some m := by
    unfold Abi.target
    rw [ite_eq_right (by omega),selector]
    have : (fun x : Spec.Method => decide (EVM.methodID x.canonical = EVM.methodID m.canonical)) =
      fun x => decide (EVM.methodID m.canonical = EVM.methodID x.canonical) := by funext x; simp [eq_comm]
    first | exact select | (rw [← this]; exact select)
  have input : Abi.input Q.spec f.data = .method m.canonical (Abi.head f.data m.inputs.length) := by
    rw [Abi.input_strict (Package.computes_strict lib.computes)]
    rw [ite_eq_right (fun e => by rw [e] at len; simp at len; omega),target]
    dsimp only
    have static := Abi.static_plain inputs
    rw [Abi.lies_static static,Abi.words_plain inputs,ite_eq_right (fun h => h.elim (by omega) nofun),Abi.received_static static,
      Abi.values_plain inputs args]
  have needs : N.Hold Q.spec f.data := by
    intro m' l t e
    rw [target] at t; cases t
    rw [Abi.words_plain inputs]
    unfold Needs.law at law
    rw [e] at law; exact law
  have claim : Q.claim f.data = (Way.method m).claim Q := by unfold Package.claim; rw [target]; rfl
  obtain ⟨a,ψ,done,acts,cheap⟩ := lib.answers (asked := []) (me := f.owner) (by rw [code,same]) ⟨rfl,codeAt⟩ native sane
    (by rw [value]; exact Nat.zero_le _) sized (Storage.Collides.none_plain (Package.computes_plain lib.computes)) needs
  rw [ran] at done
  cases done
  refine ⟨(readOnly ran ro).1,?_⟩
  have fits := solvable _ args (Abi.head_small _ _) law
  rw [← args] at read read'
  obtain ⟨z,small,flow,says⟩ := Problem.solved (S := Q.spec) (s := Spec.State.empty.update []) (c := ctx j f) read fits value
    (Spec.accepts_plain inputs args (Abi.head_small _ _)) fun ws l s => Spec.accepts_plain outputs l s
  have flow : Q.flow (ctx j f) (Abi.input Q.spec f.data) (.idle (Spec.State.empty.update [])) =
      .done ⟨Spec.State.empty.update [],split m.outputs.length z,[]⟩ := by
    rw [input]
    unfold Package.flow Package.turn Core.Spec.enter
    dsimp only
    rw [named]
    exact flow
  cases acts with
  | short low exit =>
    rw [claim] at low
    exact .inl ⟨by rw [exit]; rfl,low⟩
  | static _ writes =>
    unfold Core.writes at writes
    rw [input] at writes
    dsimp only at writes
    rw [named] at writes
    have ok := lib.computes
    unfold Package.computes at ok
    simp only [Bool.and_eq_true] at ok
    have views := ok.1.1.1.1.1.2
    have := List.all_eq_true.mp views m (List.mem_of_find?_eq_some named)
    rw [Option.any_some,this] at writes; cases writes
  | unhelped asks =>
    have ok := lib.computes
    unfold Package.computes at ok
    simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
    exact absurd ok.1.1.1.1.1.1.1.1.2 asks
  | failed why n g walk fails =>
    rw [flow,show Q.foreign [] = [] from rfl,List.take_nil] at walk
    cases walk
    rcases fails with fails | fails
    · cases fails
    · exact fails.elim
  | done r walk exit =>
    rw [flow] at walk
    cases walk
    have long : (split m.outputs.length z).length = m.outputs.length := by simp [split]
    have few : ∀ w ∈ split m.outputs.length z, w < modulus := fun w m => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact Nat.mod_lt _ (Nat.two_pow_pos 256)
    have out : Abi.outputs Q.spec (Abi.input Q.spec f.data) = m.outputs := by
      rw [input]; unfold Abi.outputs; dsimp only; rw [named]; rfl
    rw [out,Abi.encode_plain outputs long] at exit
    refine .inr ⟨_,exit,?_,?_,?_⟩
    · have all : ∀ ws : List Nat, (ws.flatMap (EVM.write 32)).length = 32*ws.length := by
        intro ws
        induction ws with
        | nil => rfl
        | cons w ws ih => rw [List.flatMap_cons,List.length_append,ih,EVM.write_length,List.length_cons]; omega
      rw [all,long]
    · rw [← claim]; exact cheap (by rw [exit]; rfl)
    · have back := Abi.words_back few
      rw [long] at back
      rw [back]
      refine says _ (2+m.outputs.length) q _ ?_ read' ?_
      · intro i lt
        rw [show 2+m.outputs.length+i = (m.outputs.length+i)+1+1 by omega]
        rw [List.cons_append,List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_succ,
          List.getElem?_append_right (by rw [long]; omega),long,Nat.add_sub_cancel_left]
      · rw [join_den (z := z),Nat.mod_eq_of_lt small]
        intro i lt
        rw [show 2+i = i+1+1 by omega,List.cons_append,List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_succ,
          List.getElem?_append_left (by rw [long]; exact lt),split_get lt]

open Exec in
/-- Computed: the package names a library with the bytes of `Q` at this place, and `h` describes its method. -/
def Package.fits (P Q : Package) (N : Needs) (m : Spec.Method) (h : Help) : Bool :=
  match P.libraries.find? (·.calls.contains h.pc) with
  | some L => decide (L.address = h.address) && decide (L.runtime = Q.runtime) && decide (Help.of Q N m h.pc h.address = some h)
  | none => false

open Exec in
theorem Library.serves {source : String} {P Q : Package} {N : Needs} (lib : Library source Q N) {m : Spec.Method} {h : Help}
    {top : Num} (solvable : N.Solvable m top) (fits : P.fits Q N m h = true) :
    ∃ L, P.libraries.find? (·.calls.contains h.pc) = some L ∧ L.address = h.address ∧ h.Right L := by
  unfold Package.fits at fits
  split at fits
  · next L found =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    exact ⟨L,found,fits.1.1,lib.right fits.2 solvable fits.1.2⟩
  · cases fits

end Hence.Core
