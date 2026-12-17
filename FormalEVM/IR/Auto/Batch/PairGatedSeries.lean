import FormalEVM.IR.Auto.Batch.GuardedDelivery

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
    GatedControlled d qs ∧ Audit left right extend d (PairScope.scope entries) z (qs.map charge) last ∧
    Tracks left right (PairScope.scope entries) last (project k addr) ∧
    ∀ origin, Source left right extend origin z → Source left right extend origin last

private theorem prepend (free : i.free) (ran : World.Execution.run (i.credit j) i.frame = some o)
    (tailRun : driveJournal (i.settle j o) xs = some (qs,k)) :
    driveJournal j (i::xs) = some (i.record j o::qs,k) := by
  simp only [driveJournal,free.payable j,not_true_eq_false,ite_false,ran,bind,
    Option.bind,tailRun,pure,Pure.pure]

private theorem ReadySeries.tail (ready : ReadySeries left right extend d addr entries j (i::xs) origin)
    (free : i.free) (ran : World.Execution.run (i.credit j) i.frame = some o) :
    ReadySeries left right extend d addr entries (i.settle j o) xs origin := by
  intro before next after qs k z splitAt played code
  exact ready (i::before) next after _ k z (congrArg (List.cons i) splitAt)
    (prepend free ran played) (code.trans (ServiceReplay.Request.installed ran))

theorem Delivers.series (h : Delivers left right d extend)
    (code : Implementations d addr left.code right.code j.ledger)
    (host : j.ledger.code addr = d.gatedRuntime)
    (ok : apart entries = true) (inputs : Inputs addr left right entries xs)
    (initial : Tracks left right (PairScope.scope entries) z (project j addr))
    (past : Source left right extend origin z)
    (ready : ReadySeries left right extend d addr entries j xs origin) :
    GatedExecutes left right extend d addr entries j xs z := by
  induction xs generalizing j z with
  | nil => exact ⟨[],j,z,rfl,rfl,by simp [GatedControlled],.nil,initial,fun _ path => path⟩
  | cons i xs ih =>
    obtain ⟨free,fresh,⟨image,owner⟩,keys⟩ := inputs i (.head _)
    obtain ⟨a,b,c,native,one,two,first,second⟩ := code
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
        (by rw [images,host]) (fun _ mem => inputs _ (.tail _ mem)) nextTracks
        (advance _ past) (ready.tail free ran)
    refine ⟨i.record j o :: qs,k,last,prepend free ran played,congrArg (List.cons (i.frame,i.keep)) order,
      ?_,.cons start step post path,endReady,fun x history => source x (advance x history)⟩
    intro q mem hit
    rcases List.mem_cons.mp mem with rfl|tail
    · have admin := gatedAdminRun (d := d) (j := i.credit j) (f := i.frame)
        installed.native installed.image (Classical.byContradiction unlocked) hit
      change o.exit.success = true ↔ _
      rw [Option.some.inj (ran.symm.trans admin)]
      exact gated_activate_iff d _ _ hit
    · exact control q tail hit

end FormalEVM.IR.Auto.Batch.PairProxy
