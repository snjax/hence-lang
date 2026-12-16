import FormalEVM.IR.Auto.Batch.Deploy
import FormalEVM.IR.Auto.Batch.Nonzero
import FormalEVM.IR.Auto.Batch.Distinct
import FormalEVM.IR.Auto.Batch.Deadline
import FormalEVM.World.Creation

/-! Fixed ABI constructors with an optional block-relative deadline. A plan describes
    source words, preconditions and final slots. Locations, gas charges and
    the failure path of each guard are derived from it. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM Region World.Execution.Creation
set_option maxHeartbeats 1200000

structure Plan where
  types : List DSL.Ty
  nonzero : List Nat
  delay : Nat
  slot : Nat
  writes : List Binding
  timed : Bool := true
  distinct : Distinct.Pairs := []
  allowSuffix : Bool := false

abbrev Plan.acceptsLength (p : Plan) (len : Nat) : Prop :=
  acceptsSize p.allowSuffix (32*p.types.length) len

theorem Plan.acceptsCanonical (p : Plan) : p.acceptsLength (32*p.types.length) := by
  simp [Plan.acceptsLength,acceptsSize]

def Plan.pairs (p : Plan) := Nonzero.after p.nonzero (after p.types 24)
def Plan.clock (p : Plan) := Distinct.after p.distinct p.pairs
def Plan.write (p : Plan) :=
  if p.timed then Deadline.after (p.clock+1) p.delay p.slot else p.clock
def Plan.clockFee (p : Plan) := if p.timed then 2 else 0
def Plan.keys (p : Plan) :=
  if p.timed then p.slot :: p.writes.map Binding.key else p.writes.map Binding.key
def Plan.schedule (p : Plan) (c : Bytes) :=
  if p.timed then
    site c p.clock [.op 0x42] && Deadline.checked c (p.clock+1) p.delay p.slot &&
      decide (p.slot ∉ p.writes.map Binding.key)
  else decide (p.delay = 0 ∧ p.slot = 0)
def Plan.stop (p : Plan) := endPC p.writes p.write

def checked (c rt : Bytes) (p : Plan) : Bool :=
  let off := p.stop + 5
  let n := p.types.length
  Deployment.validCode rt && decide (2301 ≤ Deployment.deposit rt) &&
    decide (c.length = off + rt.length) && decide (c.drop off = rt) &&
    decide (15 ≤ c.length) && decide (15 ∈ jumpdests c) && reject c denial &&
    site c 0 (head (c.length + 32*n) p.allowSuffix) && site c 15 (loader (rt.length + 32*n) off) &&
    guards c p.types 24 rt.length && Nonzero.guards c rt.length n p.nonzero (after p.types 24) &&
    Distinct.guards c rt.length n p.distinct p.pairs &&
    p.schedule c && stores c rt.length n p.writes p.write && site c p.stop (final rt.length) &&
    decide (p.writes.map Binding.key).Nodup

def start (r : Request) := Deployment.initial r.addr.val r.access
def stamp (p : Plan) (r : Request) :=
  if p.timed then (start r).store {} p.slot (r.now.val+p.delay) else start r
def state (p : Plan) (r : Request) (args : List Nat) :=
  apply r.sender.val args p.writes (stamp p r)

def writeFee (p : Plan) (r : Request) (args : List Nat) :=
  (if p.timed then Deadline.paid (start r) r.now.val p.delay p.slot else 0) +
    paid r.sender.val args p.writes (stamp p r) + 5

def receipt (c rt : Bytes) (p : Plan) (data : Bytes) (r : Request) : Deployment.Receipt :=
  let base := intrinsic (c ++ data) r
  let args := decode p.types.length data
  let abi := 29 + loadFee (rt.length + 32*p.types.length) + checks p.types args
  let tested := abi + Nonzero.checks p.nonzero args
  let uniqueFee := tested + Distinct.checks p.distinct args
  let deny := fun cost => Deployment.reject r.gas base (base + (cost+5)) []
  if 49152 < (c ++ data).length then .invalid
  else if r.value = 0 ∧ p.acceptsLength data.length then
    if clean p.types args then
      if Nonzero.clean p.nonzero args then
        if Distinct.clean p.distinct args then
          if r.now.val + p.delay < modulus then
            Deployment.install r.gas base (base + (uniqueFee + p.clockFee + writeFee p r args) +
              Deployment.deposit rt) rt (state p r args)
          else deny (uniqueFee + 2 + Deadline.fee p.delay)
        else deny uniqueFee
      else deny tested
    else deny abi
  else deny 29

variable {c rt : Bytes} {p : Plan} {r : Request}

theorem zeroRefund (distinct : p.timed = true → p.slot ∉ p.writes.map Binding.key)
    (keys : (p.writes.map Binding.key).Nodup) (args : List Nat) :
    (state p r args).refund = 0 := by
  unfold state
  rw [refund keys]
  · cases ht : p.timed
    · simp [stamp,ht,start,Deployment.initial]
    by_cases zero : r.now.val+p.delay = 0 <;>
      simp [stamp,start,Deployment.initial,Storage.State.store,Storage.refundDelta,zero,ht]
  · intro k mem
    cases ht : p.timed
    · simp [stamp,ht,start,Deployment.initial]
    have diff : k ≠ p.slot := fun eq => distinct ht (eq ▸ mem)
    simp only [stamp,ht,↓reduceIte]
    rw [Storage.State.store_other _ _ diff]; rfl

theorem run (ok : checked c rt p = true) (data : Bytes) (r : Request) :
    World.Execution.Creation.run (c ++ data) r = receipt c rt p data r := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨valid,deposit⟩,length⟩,suffix⟩,safe⟩,jump⟩,rejects⟩,h⟩,l⟩,g⟩,nz⟩,pairs⟩,schedule⟩,w⟩,f⟩,keys⟩ := ok
  have bad := rejectAppend data safe rejects
  have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  have arm : World.Execution.Gate.Deny (c ++ data) denial := by
    simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at bad
    exact ⟨bad.1.1,bad.1.2.1,bad.1.2.2.1,bad.1.2.2.2.1⟩
  have pre := entry (site.append h data) (destAppend data jump) r.value
  simp only [List.length_append,acceptsSize.add] at pre
  unfold receipt
  dsimp only
  split
  · next full => simp only [World.Execution.Creation.run,full,true_or,↓reduceIte]
  next small =>
    have size := Nat.le_of_not_gt small
    split
    · next admitted =>
      rw [ite_eq_left admitted] at pre
      -- The full input still determines CODESIZE, the initcode limit and
      -- intrinsic gas. Only the runtime and fixed words reach memory.
      let args := data.take (32*p.types.length)
      have enough : 32*p.types.length ≤ data.length := by
        have len := admitted.2
        unfold Plan.acceptsLength acceptsSize at len
        split at len <;> omega
      have words : args.length = 32*p.types.length := by
        rw [List.length_take,Nat.min_eq_left enough]
      have same := decodePrefix (data.drop (32*p.types.length)) words
      rw [show args ++ data.drop (32*p.types.length) = data from List.take_append_drop ..] at same
      rw [same]
      have copied : ((c ++ data).drop (p.stop + 5)).take (rt.length + 32*p.types.length)
          = rt ++ args := by
        rw [List.drop_append_of_le_length (by omega),suffix,List.take_append,
          List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
      have readWords := loadPrefix (i := ⟨[],r.value⟩) (site.append l data) copied
        (by rw [List.length_append,words])
      have path := (pre.trans readWords).trans (screen data g dest List.drop_left words)
      split
      · next canonical =>
        rw [ite_eq_left canonical] at path
        have guardsOk := path.trans (Nonzero.screen args nz dest words)
        split
        · next nonzero =>
          rw [ite_eq_left nonzero] at guardsOk
          have paired := guardsOk.trans (Distinct.screen args pairs dest words)
          split
          · next unique =>
            rw [ite_eq_left unique] at paired
            obtain ⟨out,halt⟩ := output (rt := rt) (data := args) (site.append f data)
            have input : Input.mk [] r.value = ⟨[],0⟩ := by rw [admitted.1]
            rw [← input] at out halt
            simp only [Plan.schedule] at schedule
            cases ht : p.timed
            · simp only [ht,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at schedule
              have fits : r.now.val + p.delay < modulus := by simp [schedule.1]
              rw [ite_eq_left fits]
              obtain ⟨_,rest,bound⟩ := save (i := ⟨[],r.value⟩) (s := stamp p r)
                r.sender.val r.addr.val w words data
              have all := rest.trans (Storage.Path.ofPure out)
              have empty := zeroRefund (p := p) (r := r) (by simp [ht]) keys (decode p.types.length args)
              simp only [Plan.stop,Plan.write,state,stamp,writeFee,Plan.clockFee,ht,Bool.false_eq_true,↓reduceIte,
                Nat.zero_add,Nat.add_zero] at all bound empty halt ⊢
              exact (Segment.pure r paired).install size valid empty (by omega) all halt
            simp only [ht,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at schedule
            obtain ⟨⟨clock,d⟩,distinct⟩ := schedule
            have tick := site.append clock data
            simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at tick
            have ready := (Segment.pure r paired).timestamp tick.1
            split
            · next fits =>
              obtain ⟨_,first,lim⟩ := Deadline.save (s := start r) (i := ⟨[],r.value⟩)
                (m := rt ++ args) r.sender.val r.addr.val data d dest r.now fits
              obtain ⟨_,rest,bound⟩ := save (i := ⟨[],r.value⟩) (s := stamp p r)
                r.sender.val r.addr.val w words data
              have empty := zeroRefund (p := p) (r := r) (fun _ => distinct) keys (decode p.types.length args)
              simp only [Plan.stop,Plan.write,state,stamp,writeFee,Plan.clockFee,ht,↓reduceIte] at rest bound out halt empty ⊢
              have all := (first.trans rest).trans (Storage.Path.ofPure out)
              exact ready.install size valid empty (by omega) all halt
            · next over =>
              have overflow := Deadline.overflow (i := ⟨[],r.value⟩) (m := rt ++ args)
                data d dest r.now (Nat.le_of_not_gt over)
              exact (ready.thenPure overflow).reject arm (by simp) size
          · next equal =>
            rw [ite_eq_right equal] at paired
            exact (Segment.pure r paired).reject arm (by simp) size
        · next zero =>
          rw [ite_eq_right zero] at guardsOk
          exact (Segment.pure r guardsOk).reject arm (by simp) size
      · next dirty =>
        rw [ite_eq_right dirty] at path
        exact (Segment.pure r path).reject arm (by simp) size
    · next invalid =>
      rw [ite_eq_right invalid] at pre
      exact (Segment.pure r pre).reject arm (by simp) size

end FormalEVM.IR.Auto.Batch.Timed
