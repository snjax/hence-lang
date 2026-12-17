import FormalEVM.IR.Auto.Batch.GuardedDelivery
import FormalEVM.IR.Auto.Batch.GuardedLocal

/-! Lift the gated dispatch rule from a single request to input journals.
    Execution always uses the original gas budget. Only the DSL audit views
    the frames after the host gate. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution Proof.Account.Proxy ServiceReplay PairHistory

set_option maxHeartbeats 500000
set_option maxRecDepth 4500
attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {α β : Type} {left : Model α} {right : Model β} {extend : α → β}
  {d : Config} {addr : World.Address} {entries : List PairScope.Key}
  {j k : State} {xs : List ServiceReplay.Request} {i : ServiceReplay.Request}
  {qs : List RecordedCall} {o : Outcome} {z : Sum α β} {origin : α}

/-- Support for the next call is required at reached prefixes only. No
    prefix result, target version, or existence of execution is an input. -/
def ReadySeries (left : Model α) (right : Model β) (extend : α → β) (d : Config)
    (addr : World.Address) (entries : List PairScope.Key) (j : State)
    (xs : List ServiceReplay.Request) (origin : α) : Prop :=
  ∀ before i after qs k z, xs = before ++ i :: after →
    driveJournal j before = some (qs,k) → k.ledger.code = j.ledger.code →
    Source left right extend origin z →
    Tracks left right (PairScope.scope entries) z (project k addr) →
    Ready left right d (i.credit k) i.frame z

def charge (q : RecordedCall) : RecordedCall := {q with frame := charged q.frame}

/-- Express the exact administrative gas threshold on *original* inputs. -/
def GatedControlled (d : Config) (qs : List RecordedCall) : Prop :=
  ∀ q ∈ qs, EVM.read 4 q.frame.data = Proof.Account.Proxy.selector →
    (q.receipt.exit.success = true ↔ MayUpgrade d q.frame ∧
      gatedAdminNeed q.entry q.frame ≤ q.frame.gas)

theorem GatedControlled.controlled (policy : GatedControlled d qs) :
    Controlled d (qs.map charge) := by
  intro q mem
  obtain ⟨raw,inside,rfl⟩ := List.mem_map.mp mem
  intro hit
  exact (policy raw inside hit).trans ((gated_activate_iff d raw.entry raw.frame hit).symm.trans
    (activate_iff d raw.entry (charged raw.frame) hit))

def GatedExecutes (left : Model α) (right : Model β) (extend : α → β) (d : Config)
    (addr : World.Address) (entries : List PairScope.Key)
    (j : State) (xs : List ServiceReplay.Request) (z : Sum α β) : Prop :=
  ∃ qs k last, driveJournal j xs = some (qs,k) ∧
    qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
    GatedControlled d (ServiceRoots.selected addr qs) ∧
    Audit left right extend d (PairScope.scope entries) z ((ServiceRoots.selected addr qs).map charge) last ∧
    Tracks left right (PairScope.scope entries) last (project k addr) ∧
    ∀ origin, Source left right extend origin z → Source left right extend origin last

/-- Solvency is tested before credit at the actual balance after each
    reached prefix. This does not assume that the next call succeeds. -/
def PayableRequests (addr : World.Address) (j : State) (xs : List ServiceReplay.Request) :=
  (∀ i ∈ xs, i.opening.isSome = true ∧ Coverage.Direct addr i.frame) ∧
  ∀ before i after qs k, xs = before ++ i :: after →
    driveJournal j before = some (qs,k) → i.payable k

def PayableInputs (addr : World.Address) (left : Model α) (right : Model β)
    (entries : List PairScope.Key) (j : State) (xs : List ServiceReplay.Request) :=
  PayableRequests addr j xs ∧ ∀ i ∈ xs, Supports left right entries i.frame

theorem Requests.payable (j : State) (h : Requests addr xs) : PayableRequests addr j xs := by
  refine ⟨fun i mem => (h i mem).2,?_⟩
  intro before i after _ k splitAt _
  have mem : i ∈ xs := by
    rw [splitAt]
    exact List.mem_append_right _ (.head _)
  exact (h _ mem).1.payable k

theorem Inputs.payable (j : State) (h : Inputs addr left right entries xs) :
    PayableInputs addr left right entries j xs :=
  ⟨Requests.payable j (fun i mem =>
    ⟨(h i mem).1,(h i mem).2.1,(h i mem).2.2.1⟩),fun i mem => (h i mem).2.2.2⟩

theorem PayableRequests.inputs (left : Model α) (right : Model β)
    (h : PayableRequests addr j xs) : PayableInputs addr left right (footprint left right xs) j xs :=
  ⟨h,fun i mem =>
    ⟨fun _ key => List.mem_flatMap.mpr ⟨i,mem,List.mem_append_left _ key⟩,
     fun _ key => List.mem_flatMap.mpr ⟨i,mem,List.mem_append_right _ key⟩⟩⟩

/-- Other roots must be locally terminating services. Only proxy requests
    contribute to the proxy's key domain, even if selectors coincide. -/
def LocalRequests (addr : World.Address) (j : State) (xs : List ServiceReplay.Request) :=
  (∀ i ∈ xs, i.opening.isSome = true ∧ i.frame.codeAt = i.frame.owner ∧
    (i.frame.owner ≠ addr → World.Calls.precompile i.frame.codeAt = false ∧
      World.Execution.Coverage.localOnly (j.ledger.code i.frame.codeAt) = true)) ∧
  ∀ before i after qs k, xs = before ++ i :: after →
    driveJournal j before = some (qs,k) → i.payable k

def mixedKeys (addr : World.Address) (left : Model α) (right : Model β)
    (xs : List ServiceReplay.Request) :=
  footprint left right (xs.filter fun i => i.frame.owner == addr)

def MixedInputs (addr : World.Address) (left : Model α) (right : Model β)
    (entries : List PairScope.Key) (j : State) (xs : List ServiceReplay.Request) :=
  LocalRequests addr j xs ∧ ∀ i ∈ xs, i.frame.owner = addr → Supports left right entries i.frame

theorem LocalRequests.inputs (left : Model α) (right : Model β) (h : LocalRequests addr j xs) :
    MixedInputs addr left right (mixedKeys addr left right xs) j xs := by
  refine ⟨h,?_⟩
  intro i mem own
  have hit : i ∈ xs.filter (fun i => i.frame.owner == addr) := List.mem_filter.mpr ⟨mem,by simp [own]⟩
  exact ⟨fun _ key => List.mem_flatMap.mpr ⟨i,hit,List.mem_append_left _ key⟩,
         fun _ key => List.mem_flatMap.mpr ⟨i,hit,List.mem_append_right _ key⟩⟩

theorem PayableRequests.toLocal (h : PayableRequests addr j xs) : LocalRequests addr j xs := by
  refine ⟨?_,h.2⟩
  intro i mem
  obtain ⟨fresh,image,owner⟩ := h.1 _ mem
  exact ⟨fresh,image.trans owner.symm,fun off => False.elim (off owner)⟩

private theorem prepend (pay : i.payable j) (ran : World.Execution.run (i.credit j) i.frame = some o)
    (tailRun : driveJournal (i.settle j o) xs = some (qs,k)) :
    driveJournal j (i::xs) = some (i.record j o::qs,k) := by
  simp only [driveJournal,pay,not_true_eq_false,ite_false,ran,bind,
    Option.bind,tailRun,pure,Pure.pure]

private theorem MixedInputs.tail (h : MixedInputs addr left right entries j (i::xs))
    (pay : i.payable j) (ran : World.Execution.run (i.credit j) i.frame = some o) :
    MixedInputs addr left right entries (i.settle j o) xs := by
  refine ⟨⟨?_,fun before next after _ k splitAt played =>
      h.1.2 (i::before) next after _ k (congrArg (List.cons i) splitAt) (prepend pay ran played)⟩,
    fun _ mem => h.2 _ (.tail _ mem)⟩
  rw [ServiceReplay.Request.installed ran]
  exact fun _ mem => h.1.1 _ (.tail _ mem)

private theorem ReadySeries.tail (ready : ReadySeries left right extend d addr entries j (i::xs) origin)
    (pay : i.payable j) (ran : World.Execution.run (i.credit j) i.frame = some o) :
    ReadySeries left right extend d addr entries (i.settle j o) xs origin := by
  intro before next after qs k z splitAt played code
  exact ready (i::before) next after _ k z (congrArg (List.cons i) splitAt)
    (prepend pay ran played) (code.trans (ServiceReplay.Request.installed ran))

theorem Delivers.mixedSeries (h : Delivers left right d extend)
    (code : Implementations d addr left.code right.code j.ledger)
    (host : j.ledger.code addr = d.gatedRuntime)
    (ok : apart entries = true) (inputs : MixedInputs addr left right entries j xs)
    (initial : Tracks left right (PairScope.scope entries) z (project j addr))
    (past : Source left right extend origin z)
    (ready : ReadySeries left right extend d addr entries j xs origin) :
    GatedExecutes left right extend d addr entries j xs z := by
  induction xs generalizing j z with
  | nil => exact ⟨[],j,z,rfl,rfl,by simp [GatedControlled,ServiceRoots.selected],.nil,initial,fun _ path => path⟩
  | cons i xs ih =>
    obtain ⟨fresh,direct,foreignCall⟩ := inputs.1.1 i (.head _)
    have pay := inputs.1.2 [] i xs [] j rfl rfl
    obtain ⟨a,b,c,native,one,two,first,second⟩ := code
    by_cases owner : i.frame.owner = addr
    case neg =>
      obtain ⟨off,leaf⟩ := foreignCall owner
      obtain ⟨o,ran,same⟩ := i.externalLocal owner off leaf
      have images := ServiceReplay.Request.installed ran
      obtain ⟨qs,k,last,played,order,control,path,endReady,source⟩ :=
        ih ⟨a,b,c,native,one,two,by rw [images,first],by rw [images,second]⟩
          (by rw [images,host]) (inputs.tail pay ran) (initial.same same) past (ready.tail pay ran)
      refine ⟨i.record j o :: qs,k,last,prepend pay ran played,congrArg (List.cons (i.frame,i.keep)) order,
        ?_,?_,endReady,source⟩
      · simpa [ServiceRoots.selected,ServiceReplay.Request.record,owner] using control
      · simpa [ServiceRoots.selected,ServiceReplay.Request.record,owner] using path
    have image := direct.trans owner
    have keys := inputs.2 i (.head _) owner
    have start : Tracks left right (PairScope.scope entries) z (project (i.credit j) i.frame.owner) :=
      initial.same (by simp only [project,i.slots,owner])
    have installed : Installed d.gatedRuntime (i.credit j) i.frame :=
      ⟨image.trans owner.symm,by rw [i.images,image,host],by rw [image,native]⟩
    have unlocked := clean (j := j) fresh
    obtain ⟨o,u,ran,step,post⟩ := h (keep := i.keep) installed
      (by rw [i.images,first]) (by rw [i.images,second]) one two unlocked ok keys start
      (ready [] i xs [] j z rfl rfl rfl past initial)
    have after : Tracks left right (PairScope.scope entries)
        (if i.keep then u else z) (i.record j o).after := by
      split
      next keep => rw [settled (q := i.record j o) ran keep]; exact post
      next drop => simp only [RecordedCall.after,ServiceReplay.Request.record,drop]; exact start
    have nextTracks := after.same (t := project (i.settle j o) addr) (by rw [i.stored,owner]; rfl)
    have advance : ∀ x, Source left right extend x z →
        Source left right extend x (if i.keep then u else z) := by
      intro x path
      split
      · exact step.advance path
      · exact path
    have images := ServiceReplay.Request.installed ran
    obtain ⟨qs,k,last,played,order,control,path,endReady,source⟩ :=
      ih ⟨a,b,c,native,one,two,by rw [images,first],by rw [images,second]⟩
        (by rw [images,host]) (inputs.tail pay ran) nextTracks
        (advance _ past) (ready.tail pay ran)
    refine ⟨i.record j o :: qs,k,last,prepend pay ran played,congrArg (List.cons (i.frame,i.keep)) order,
      ?_,?_,endReady,fun x history => source x (advance x history)⟩
    all_goals
      rw [show ServiceRoots.selected addr (i.record j o :: qs) =
        i.record j o :: ServiceRoots.selected addr qs by simp [ServiceRoots.selected,ServiceReplay.Request.record,owner]]
    case refine_2 => exact .cons start step post path
    intro q mem hit
    rcases List.mem_cons.mp mem with rfl|tail
    · have admin := gatedAdminRun (d := d) (j := i.credit j) (f := i.frame)
        installed.native installed.image (Classical.byContradiction unlocked) hit
      change o.exit.success = true ↔ _
      rw [Option.some.inj (ran.symm.trans admin)]
      exact gated_activate_iff d _ _ hit
    · exact control q tail hit

theorem Delivers.payableSeries (h : Delivers left right d extend)
    (code : Implementations d addr left.code right.code j.ledger)
    (host : j.ledger.code addr = d.gatedRuntime)
    (ok : apart entries = true) (inputs : PayableInputs addr left right entries j xs)
    (initial : Tracks left right (PairScope.scope entries) z (project j addr))
    (past : Source left right extend origin z)
    (ready : ReadySeries left right extend d addr entries j xs origin) :
    GatedExecutes left right extend d addr entries j xs z := by
  exact h.mixedSeries code host ok
    ⟨inputs.1.toLocal,fun i mem _ => inputs.2 i mem⟩ initial past ready

theorem Delivers.series (h : Delivers left right d extend)
    (code : Implementations d addr left.code right.code j.ledger)
    (host : j.ledger.code addr = d.gatedRuntime)
    (ok : apart entries = true) (inputs : Inputs addr left right entries xs)
    (initial : Tracks left right (PairScope.scope entries) z (project j addr))
    (past : Source left right extend origin z)
    (ready : ReadySeries left right extend d addr entries j xs origin) :
    GatedExecutes left right extend d addr entries j xs z :=
  h.payableSeries code host ok (inputs.payable j) initial past ready

end FormalEVM.IR.Auto.Batch.PairProxy
