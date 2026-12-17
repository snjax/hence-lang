import FormalEVM.IR.Auto.ServiceRefusal
import FormalEVM.IR.Auto.ServiceTimedPath
import FormalEVM.IR.Auto.ServiceAdmissionPath
import FormalEVM.World.Reject

/-! Bounds for rejected service calls. The selector table and checked headers
    determine the first two components of the cap. The third is certified by
    replay of the decoder for each endpoint, including interleaved guards. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution ServiceRoute

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}
  {p : Program} {j : State} {f : World.Frame} {cap : Nat}

/-- Unknown residual stack, possibly different on an early exit. -/
def BoundedReach (c : Bytes) (d : Snapshot) (a : EVM.Frame) (pc cap : Nat) :=
  ∃ g ≤ cap, ∃ xs : List Nat, xs.length ≤ 1022 ∧ ReadPath c d a g ⟨pc,xs,[]⟩

namespace BoundedReach
variable {d : Snapshot} {a b : EVM.Frame} {pc g : Nat}

theorem step (first : ReadPath code d a g b) (fits : g ≤ cap)
    (next : BoundedReach code d b pc (cap-g)) : BoundedReach code d a pc cap := by
  obtain ⟨t,le,xs,room,path⟩ := next
  exact ⟨g+t,by omega,xs,room,first.trans path⟩

theorem done {xs : List Nat} (room : xs.length ≤ 1022) :
    BoundedReach code d ⟨pc,xs,[]⟩ pc cap :=
  ⟨0,Nat.zero_le _,xs,room,ReadPath.refl _⟩

theorem weaken (h : BoundedReach code d a pc g) (le : g ≤ cap) :
    BoundedReach code d a pc cap := by
  obtain ⟨t,used,rest⟩ := h
  exact ⟨t,Nat.le_trans used le,rest⟩

theorem forget (h : BoundedReach code d a pc cap) : Reach code d a pc := by
  obtain ⟨g,_,rest⟩ := h
  exact ⟨g,rest⟩

/-- The lock costs 115. Both a locked entry and a normal rejection execute
    the shared five-gas denial. The frame can be read-only in either case. -/
theorem rejected (h : BoundedReach code (snapshot (start j f)) ⟨5,[],[]⟩ pc cap)
    (gate : Gate.Installed code pc) (img : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false)
    (paid : 115 + cap + 5 ≤ f.gas) :
    ∃ used ≤ 115 + cap + 5, World.Execution.run j f = some ⟨j,.reverted [],f.gas-used,[]⟩ := by
  subst code
  by_cases busy : Gate.locked j f.owner
  · refine ⟨120,by omega,?_⟩
    rw [gate.run_locked native busy, Gate.refusal, ite_eq_right (by omega)]
  obtain ⟨g,le,xs,room,steps⟩ := h
  have pre := Gate.Check.opened (p := start j f) gate.gate
    (by change (0:Nat) ≤ 1022; decide) (by simpa [Gate.locked,start] using busy)
  have trace := pre.trans (steps (Gate.opened (start j f)) rfl rfl rfl)
  refine ⟨115+g+5,by omega,?_⟩
  rw [World.Execution.run,native]
  simp only [Bool.false_eq_true,↓reduceIte]
  change eval j (start j f) = _
  rw [Gate.Deny.linear (q:=atEntry j f g pc xs) gate.deny trace rfl room j,
    Gate.rejected, ite_eq_right (show ¬ (start j f).env.gas < 115+g+5 by
      change ¬ f.gas < 115+g+5; omega)]
  rfl

end BoundedReach

theorem TimedPath.bounded {d a pc bad xs} {ok : Prop} [Decidable ok]
    (h : TimedPath code d a ok pc bad xs cap) (room : xs.length ≤ 1022) :
    BoundedReach code d a (if ok then pc else bad) cap := by
  unfold TimedPath at h
  split at h <;> rename_i pass
  · rw [ite_eq_left pass]
    exact ⟨cap,Nat.le_refl _,xs,room,h⟩
  · rw [ite_eq_right pass]
    exact h

def Decoder.Metered (r : Decoder) (c : Bytes) (bad cap : Nat) : Prop :=
  ∀ d : Snapshot, BoundedReach c d ⟨r.start,[],[]⟩
    (if fits r.types d.input ∧ r.extra d then r.finish else bad) cap

theorem Decoder.Metered.forget {r : Decoder} {bad : Nat} (h : r.Metered code bad cap) :
    r.Checked code bad := fun d => (h d).forget

def DeniedCosts (c : Bytes) (q : Bucket.Plan) (rs : List Decoder) (cap : Nat) : Prop :=
  ∀ r ∈ rs, r.Metered c (GatedBucket.rejectPC q) cap

private def peak {α : Type} (price : α → Nat) (xs : List α) :=
  xs.foldr (fun x r => max (price x) r) 0

private theorem below_peak {α : Type} {xs : List α} {x : α} (price : α → Nat)
    (mem : x ∈ xs) : price x ≤ peak price xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

private def depth (q : Bucket.Plan) :=
  if Packed.active q then 1
  else if GatedBucket.indexed q then peak (fun k => (Bucket.group q k).length) (List.range 32)
  else q.methods.length

private theorem depthBound (q : Bucket.Plan) : GatedBucket.bounded q (depth q) = true := by
  unfold GatedBucket.bounded depth
  split
  · rfl
  split
  · exact List.all_eq_true.mpr fun k m =>
      decide_eq_true (below_peak (fun k => (Bucket.group q k).length) m)
  · exact decide_eq_true (Nat.le_refl _)

private def prefixCap (q : Bucket.Plan) (hs : List Header) (cap : Nat) :=
  74 + 22 * depth q + peak Header.gas hs + cap

def refusalBudget (q : Bucket.Plan) (hs : List Header) (cap : Nat) :=
  115 + prefixCap q hs cap + 5

private theorem Decoding.namedBounded (a : Decoding raw deps code q ts receiver hs rs)
    (costs : DeniedCosts code q rs cap) (src : Translation raw deps p)
    {e : Endpoint} (member : e ∈ p.endpoints) (d : Snapshot) (hit : Region.sig d.input = tag e)
    (bad : decode e.types ((d.input.data.drop 4).map UInt8.toNat) = none ∨
      (p.payable e.name = false ∧ d.input.value ≠ 0)) :
    BoundedReach code d ⟨5,[],[]⟩ (GatedBucket.rejectPC q) (prefixCap q hs cap) := by
  obtain ⟨h,m,yes,path⟩ := a.admission.enter src member d hit
  have routing := GatedBucket.cost_bound a.admission.router.checked (depthBound q) d.input
  have header := below_peak Header.gas m
  have limit : GatedBucket.cost q d.input + h.gas + cap ≤ prefixCap q hs cap := by
    unfold prefixCap
    omega
  refine BoundedReach.step path (by omega) ?_
  by_cases allowed : h.accepts d = true
  case neg =>
    rw [ite_eq_right allowed]
    exact BoundedReach.done (by decide)
  rw [ite_eq_left allowed]
  obtain ⟨name,_,width,pay⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  have size := (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1).1
  rw [width] at size
  have long : 4 ≤ d.input.data.length := by omega
  have dirty : ¬fits e.types d.input := by
    intro clean
    rcases bad with malformed | ⟨closed,sent⟩
    · have parsed := (decode_iff long).mpr ⟨size,clean,rfl⟩
      rw [malformed] at parsed
      contradiction
    · simp [Header.accepts,pay,closed,sent] at allowed
  have linked := a.linked
  unfold decoders at linked
  rw [translated src] at linked
  have found := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp linked).2 h m) e member
  simp only [name,bne_self_eq_false,Bool.false_or] at found
  obtain ⟨r,mem,link⟩ := List.any_eq_true.mp found
  obtain ⟨_,types,start⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp link).1
  have body := costs r mem d
  simp only [start,types,dirty,false_and,ite_false] at body
  exact body.weaken (by omega)

/-- Includes malformed ABI, unknown nonempty calls and value sent to a
    nonpayable endpoint. Empty input is handled by the receiver instead. -/
theorem Decoding.deniedFunded (a : Decoding raw deps code q ts receiver hs rs)
    (costs : DeniedCosts code q rs cap) (src : Translation raw deps p)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (bad : denied p (World.Pure.input f)) (paid : refusalBudget q hs cap ≤ f.gas) :
    ∃ used ≤ refusalBudget q hs cap, World.Execution.run j f =
      some ⟨j,.reverted [],f.gas-used,[]⟩ := by
  have checked := a.admission.router.checked
  refine BoundedReach.rejected ?_ (GatedBucket.installed checked) img native paid
  obtain ⟨_,parsed,_,_,_,_,link⟩ := a.admission.router.elaborated
  cases Translation.unique src parsed
  have dispatch := a.admission.router.dispatch (roles:=p.endpoints) (describe:=id)
    (by unfold aligned; rw [translated src]; simp) src
  rcases dispatch.2 (World.Pure.input f) with
    invalid | ⟨_,empty,_⟩ | ⟨e,member,args,key,_,hit,_⟩
  · rcases (GatedService.invalid_iff checked link).mp invalid with
      ⟨nonempty,miss⟩ | ⟨m,selected,e,member,same,malformed⟩
    · refine ⟨_,?_,_,by simp,ReadPath.pure (GatedBucket.refused checked miss (.inl ?_))⟩
      · have := GatedBucket.cost_bound checked (depthBound q) (snapshot (start j f)).input
        unfold prefixCap
        omega
      · change (World.Pure.input f).data.length ≠ 0
        simpa using nonempty
    · have hit := ((GatedBucket.selected checked).mp selected).2.trans same
      exact a.namedBounded costs src member _ hit (.inl malformed)
  · simp [denied,empty] at bad
  · change route p (World.Pure.input f) = (.named e.name,args) at key
    simp only [denied,key] at bad
    exact a.namedBounded costs src member _ hit (.inr bad)

end FormalEVM.IR.Auto.ServiceReplay
