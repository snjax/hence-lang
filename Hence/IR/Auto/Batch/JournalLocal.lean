import Hence.IR.Auto.Batch.JournalFunding
import Hence.IR.Auto.Batch.FlowEstimates
import Hence.IR.Auto.Batch.QueryGas
import Hence.IR.Auto.Progress

/-! Local Fixed methods after an arbitrary journal prefix. A normal execution
at a certified cap bounds the threshold of the independent all-gas progress
theorem. This covers both DSL success and rejection at the actual budget. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.Local
open FrameProof World.Execution DSL.Fixed
attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 1000000

def Normal (j : State) (f : World.Frame) (cap : Nat) :=
  ∃ o, World.Execution.run j {f with gas := cap} = some o ∧ o.exit ≠ .exception

theorem threshold {j : State} {f : World.Frame} {cap cost need : Nat} {t : State} {e : World.Exit}
    (checked : Coverage.Charge j f t e cost need)
    (safe : Normal j f cap) : need ≤ cap := by
  obtain ⟨o,runAt,ok⟩ := safe
  have eq := Option.some.inj (runAt.symm.trans (checked.2 cap))
  split at eq
  · exact False.elim (ok (by rw [eq]))
  · exact Nat.le_of_not_gt (by assumption)

private theorem normalGetter {j : State} {f : World.Frame} {cap : Nat}
    {rev : Bool} {data : EVM.Bytes} {t : EVM.Storage.State}
    (bill : Gate.Tariff j f cap rev data t) : Normal j f cap := by
  obtain ⟨_,_,_,enough,runAt⟩ := bill
  have actual := runAt cap
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at actual
  exact ⟨_,actual,by cases rev <;> simp⟩

structure Budget where
  signature : String
  body : Nat
  frame : Nat
  write : Bool
  deriving Repr, DecidableEq

variable {σ : Type} {pre source : σ → EVM.Storage.State → Prop} {c : EVM.Bytes}
    {p : Bucket.Plan} {ds : List (Endpoint σ)}

/-- A local method must finish in a DSL result, an empty rejection or a
    typed rejection. A rejection preserves the entire credited world. -/
def Matches (j t : State) (flow : DSL.Fixed.Flow (DSL.Fixed.Result σ)) (exit : World.Exit) : Prop :=
  match flow with
  | .done r => exit = .returned (FrameProof.payload r.values)
  | .fail => t = j ∧ exit = .reverted []
  | .reason msg => t = j ∧ exit = .reverted msg.encode
  | .call .. => False

private theorem quoteAll {j : State} {f : World.Frame} {acts : Bool}
    {flow : DSL.Fixed.Flow (DSL.Fixed.Result σ)} (meter : Coverage.Metered j f acts flow)
    (access : acts = false ∨ f.readOnly = false) :
    ∃ t e cost need, Coverage.Charge j f t e cost need ∧ Matches j t flow e := by
  cases meter with
  | returned _ _ bill =>
    obtain ⟨_,_,charge⟩ := bill
    exact ⟨_,_,_,_,charge,rfl⟩
  | rejected bill | explained _ bill =>
    obtain ⟨_,_,charge⟩ := bill
    exact ⟨_,_,_,_,charge,⟨rfl,rfl⟩⟩
  | staticViolation writes ro _ => simp [writes,ro] at access

def Bounded (c : EVM.Bytes) (pre : σ → EVM.Storage.State → Prop) (d : Endpoint σ) (b : Budget) :=
  ∀ {j : State} {f : World.Frame} {a : σ},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Coverage.Hit f d → Coverage.Allows f d →
    Remote.Ready j f b.write → pre a (project j f.owner) → Normal j f b.frame

abbrev Table (c : EVM.Bytes) (pre : σ → EVM.Storage.State → Prop) (ds : List (Endpoint σ)) :=
  Option {bs : List Budget // obligations (Bounded c pre) ds bs}

private theorem convert {α : Type} {P : Endpoint σ → α → Prop} {pack : α → Budget} {bs : List α}
    (one : ∀ {d b}, P d b → Bounded c pre d (pack b)) (checked : obligations P ds bs) :
    obligations (Bounded c pre) ds (bs.map pack) := by
  induction ds generalizing bs with
  | nil => cases bs <;> exact checked
  | cons _ _ ih =>
    cases bs with
    | nil => contradiction
    | cons => exact ⟨one checked.1,ih checked.2⟩

private def ofRows {α : Type} {P : Endpoint σ → α → Prop} (pack : α → Budget)
    (rows : Option {bs : List α // obligations P ds bs})
    (one : ∀ {d b}, P d b → Bounded c pre d (pack b)) : Table c pre ds :=
  rows.map fun v => ⟨v.val.map pack,convert (P:=P) (pack:=pack) one v.property⟩

def getters {layout : List (Surface.FieldRead σ)}
    (rows : {bs : List GetterEstimate // obligations (GetterEstimate.Valid c layout) ds bs})
    (lift : ∀ {a t}, pre a t → Surface.Represents layout a t) : Table c pre ds :=
  ofRows (fun b => ⟨b.signature,b.body,b.frame,false⟩) (some rows) (by
    intro d b proof j f a image native hit allow ready rep
    obtain ⟨_,_,_,_,bill⟩ := proof.2 j f a image native hit allow (not_not_intro ready.free) (lift rep)
    exact normalGetter bill)

def queries {slots : Query.Reads σ}
    (rows : Option {bs : List GetterEstimate //
      obligations (GetterEstimate.Computed c p source slots) ds bs})
    (lift : ∀ {a t}, pre a t → source a t) : Table c pre ds :=
  ofRows (fun b => ⟨b.signature,b.body,b.frame,false⟩) rows (by
    intro d b proof j f a image native hit allow ready rep
    obtain ⟨_,cost,rev,data,t,le,_,runAt⟩ := GetterEstimate.computedRuns proof
      (j:=j) (f:=f) image native hit allow (not_not_intro ready.free) (lift rep)
    exact normalGetter (rev:=rev) (data:=data) (t:=t) ⟨cost,cost,Nat.le_refl cost,le,runAt⟩)

def actions {α : Type} {post : PostFor σ} (flow : α → FrameProof.Flow)
    (tests : α → List WidthGuard.Test)
    (rows : Option {bs : List MoveEstimate // obligations (fun d b =>
      ∃ tr, LocalFunded c p source post d (flow tr) (tests tr) ∧
        priceWidths c p d.header (flow tr) (tests tr) = some b) ds bs})
    (lift : ∀ {a t}, pre a t → source a t) : Table c pre ds :=
  ofRows (fun b => ⟨b.signature,b.body,b.frame,true⟩) rows (by
    intro d b proof j f a image native hit allow ready rep
    obtain ⟨_,funded,price⟩ := proof
    obtain ⟨_,rev,_,_,_,runAt⟩ :=
      (funded image native hit allow ready (lift rep) price).runs (Nat.le_refl b.frame)
    exact ⟨_,runAt,by cases rev <;> simp⟩)

def append {is js : List Nat} (left : Table c pre (pick ds is)) (right : Table c pre (pick ds js)) :
    Table c pre (pick ds (is ++ js)) := do
  let ⟨ts,first⟩ ← left
  let ⟨us,last⟩ ← right
  return ⟨ts ++ us,by
    rw [show pick ds (is ++ js) = pick ds is ++ pick ds js from List.filterMap_append]
    clear left right
    generalize pick ds is = xs at first ⊢
    induction xs generalizing ts with
    | nil => cases ts with | nil => exact last | cons => contradiction
    | cons _ _ ih =>
      cases ts with
      | nil => contradiction
      | cons => exact ⟨first.1,ih _ first.2⟩⟩

def aligned (ds : List (Endpoint σ)) (gs : List (Coverage.Group σ)) : List Nat → List Budget → Bool
  | [],[] => true
  | i::is,b::bs => (ds[i]?).any (fun d =>
      decide (d.header.canonical = b.signature ∧ (!d.header.view) = b.write ∧
        Coverage.eligible gs i false = true ∧ Coverage.eligible gs i true = d.header.view)) &&
    aligned ds gs is bs
  | _,_ => false

/-- Exact local coverage, in any table order. Duplicating or omitting an
    index fails even if every remaining estimate matches a header. -/
def valid (ds : List (Endpoint σ)) (gs : List (Coverage.Group σ)) (ids : List Nat)
    (bs : List Budget) :=
  (ids.mergeSort == (List.range ds.length).filter fun i => Coverage.eligible gs i false) &&
    aligned ds gs ids bs

end Hence.IR.Auto.Batch.Timed.Calls.Local

namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution FrameProof Timed.Calls ServiceReplay ProjectReplay
attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 1000000

variable {σ : Type} {pre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}
    {ds : List (DSL.Fixed.Endpoint σ)} {rt : Bytes} {router : Bucket.Plan} {owner : Address}
    {k : State} {s : σ} {groups : List (Coverage.Group σ)} {events : List DSL.Fixed.Event}

/-- Exact journal receipt and settlement for every input budget, with no
    success premise. The cap also bounds the rejection of dirty ABI words.
    Charge also covers every gas setting on the same credited world. -/
def NextLocal (owner : Address) (k : State) (s : σ)
    (d : DSL.Fixed.Endpoint σ) (b : Local.Budget) :=
  ∀ (i : Request), Coverage.Direct owner i.frame → i.opening.isSome = true → i.payable k →
    ((!d.header.view) = true → i.frame.readOnly = false) →
    Coverage.Hit i.frame d → Coverage.Allows i.frame d →
    ∃ t e cost need, Coverage.Charge (i.credit k) i.frame t e cost need ∧
      Local.Matches (i.credit k) t (Remote.program d s (i.credit k) i.frame) e ∧
      need ≤ b.frame ∧
      let o : Outcome := if i.frame.gas < need then ⟨i.credit k,.exception,0,[]⟩
                         else ⟨t,e,i.frame.gas-cost,[]⟩
      driveJournal k [i] = some ([i.record k o],i.settle k o)

/-- Recover the direct success guarantee from the full price schedule. -/
theorem NextLocal.success {d : DSL.Fixed.Endpoint σ} {b : Local.Budget}
    (row : NextLocal owner k s d b) :
    NextDirect owner k d b.frame fun i r => Remote.program d s (i.credit k) i.frame = .done r := by
  intro i r direct opened pay write hit allow enough done
  obtain ⟨t,e,cost,need,_,result,cap,actual⟩ := row i direct opened pay write hit allow
  rw [done] at result
  change e = .returned (FrameProof.payload r.values) at result
  subst e
  dsimp only at actual
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans cap enough))] at actual
  exact ⟨_,actual,rfl,rfl⟩

theorem nextLocalRows {ids : List Nat} {bs : List Local.Budget}
    (complete : Coverage.Complete rt router encode events ds groups)
    (supplied : Coverage.Supplied pre encode groups) (closed : Coverage.Closed pre encode ds)
    (gated : Gate.Screened rt) (native : World.Calls.precompile owner = false)
    (image : k.ledger.code owner = rt) (state : pre s (project k owner))
    (layout : Local.aligned ds groups ids bs = true)
    (safe : obligations (Local.Bounded rt pre) (pick ds ids) bs) :
    obligations (NextLocal owner k s) (pick ds ids) bs := by
  induction ids generalizing bs with
  | nil => cases bs <;> exact safe
  | cons idx ids ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases row : ds[idx]? with
      | none => simp [Local.aligned,row] at layout
      | some d =>
        simp only [Local.aligned,row,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at layout
        obtain ⟨⟨_,writes,mutable,readonly⟩,tail⟩ := layout
        rw [show pick ds (idx::ids) = d::pick ds ids by simp [pick,row]] at safe ⊢
        refine ⟨?_,ih tail safe.2⟩
        intro i direct opened pay write hit allow
        obtain ⟨code,normal,ready,rep,_⟩ := directEntry closed gated native image state direct opened write
        have policy : Coverage.eligible groups idx i.frame.readOnly = true := by
          cases static : i.frame.readOnly with
          | false => exact mutable
          | true =>
            rw [readonly]
            cases mode : d.header.view with
            | true => rfl
            | false =>
              have := ready.writable (by simp [mode])
              simp [static] at this
        obtain ⟨g,group,member,checked⟩ := complete.checked supplied code normal
          (direct.1.trans direct.2.symm) rep (not_not_intro ready.free) (List.mem_of_getElem? row) hit allow
        obtain ⟨internal,access⟩ := complete.eligibleGroup row policy group member
        obtain ⟨t,e,cost,need,bill,result⟩ := Local.quoteAll (checked.metered internal) access
        have cap := safe.1 code normal hit allow (by rw [← writes]; exact ready) rep
        refine ⟨t,e,cost,need,bill,result,Local.threshold bill cap,?_⟩
        have ran := bill.2 i.frame.gas
        rw [show {i.frame with gas := i.frame.gas} = i.frame from rfl] at ran
        simp [driveJournal,pay,ran]

/-- The reported prices cover exactly the local methods of this dispatch
    partition. Each prefix yields one pool state for all these methods. -/
def LocalAfter (init rt : Bytes) (ds : List (DSL.Fixed.Endpoint σ))
    (gs : List (Coverage.Group σ)) (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (requests : List Request)
    (ids : List Nat) (bs : List Local.Budget) : Prop :=
  Local.valid ds gs ids bs = true ∧
    PrefixResult init rt encode pre peers txs roots token books requests fun _ _ owner k s =>
      obligations (NextLocal owner k s) (pick ds ids) bs

end Hence.IR.Auto.Batch.JournalReplay.Participants
