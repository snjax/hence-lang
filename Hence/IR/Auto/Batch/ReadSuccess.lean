import Hence.IR.Auto.Batch.ReadTotal
import Hence.IR.Auto.Batch.ReadQuote

/-!
A reader which handles every allowed request can still miss a fixed gas
schedule. A successful DSL path must consume every header, in order.
Calculate the schedule from the DSL independently of bytecode, then compare
it with the entire price table, including signatures and repeated calls.
-/
namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open DSL.Fixed FrameProof JournalReplay.Participants
variable {α β σ : Type} {P : Request → Prop} {Q : Path σ}

/-- Every word response consumes the header at the head of the schedule.
Success leaves exactly the given suffix. Rejection can stop early.
StrictReads separately rules out reasons and recovery after refusal. -/
def Shape (endHs : List Header) : Flow α → List Header → Prop
  | .done _, hs => hs = endHs
  | .fail, _ | .reason _, _ => True
  | .call q k, hs => ∃ rest, hs = q.method :: rest ∧ ∀ n, Shape endHs (k (.returned [n])) rest

theorem predict_total {reader : Reader Q} {prog : Flow (Result σ)} {hs : List Header}
    (safe : prog.StrictReads P) (supports : reader.Supports P)
    (shape : Shape [] prog hs) : ∃ t, predict reader hs prog = some t := by
  induction prog generalizing hs with
  | done _ =>
    change hs = [] at shape
    subst hs
    exact ⟨_,rfl⟩
  | fail => rw [predict]; exact ⟨_,rfl⟩
  | reason => exact False.elim safe
  | call q resume ih =>
    obtain ⟨allowed,viewing,valid,_,next⟩ := safe
    obtain ⟨rest,rfl,tail⟩ := shape
    obtain ⟨ans,read⟩ := supports q allowed valid viewing
    rw [predict]
    simp only [valid,guard,viewing,↓reduceDIte,↓reduceIte,
      Option.pure_def,Option.bind_eq_bind,Option.bind_some,read]
    cases ans with
    | refused => exact ⟨_,rfl⟩
    | word n _ =>
      obtain ⟨p,run⟩ := ih _ (next n) (tail n)
      simp only [run,Option.bind_some]
      exact ⟨_,rfl⟩

variable {start mid stop : List Header}

theorem Shape.bind {m : Flow α} {k : α → Flow β} (first : Shape mid m start)
    (next : ∀ x, Shape stop (k x) mid) : Shape stop (m >>= k) start := by
  induction m generalizing start with
  | done x => change start = mid at first; exact first.symm ▸ next x
  | call q resume ih =>
    obtain ⟨rest,rfl,safe⟩ := first
    exact ⟨rest,rfl,fun n => ih _ (safe n)⟩
  | fail | reason => trivial

theorem Shape.ret {x : α} : Shape stop (pure x) stop := rfl
theorem Shape.done {x : α} : Shape stop (.done x) stop := rfl
theorem Shape.fail : Shape stop (.fail : Flow α) start := trivial
theorem Shape.call {q : Request} {k : Reply → Flow α}
    (next : ∀ n, Shape stop (k (.returned [n])) start) :
    Shape stop (.call q k) (q.method :: start) := ⟨_,rfl,next⟩
theorem Shape.optional {v : Option α} : Shape stop (liftM v : Flow α) stop := by
  cases v <;> first | rfl | trivial
theorem Shape.required {p : Prop} [Decidable p] : Shape stop (require p) stop := by
  unfold require; split <;> first | rfl | trivial
theorem Shape.branch {b : Prop} [Decidable b] {x y : Flow α}
    (yes : b → Shape stop x start) (no : ¬b → Shape stop y start) :
    Shape stop (if b then x else y) start := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Shape.header {target : Nat} {h : Header} {args : List Nat} {k : Reply → Flow α}
    (next : ∀ n, Shape stop (k (.returned [n])) start) :
    Shape stop (.call ⟨target,h,args⟩ k) (h :: start) := ⟨_,rfl,next⟩

macro "check_read_shape" : tactic =>
  `(tactic| (repeat' first
      | (with_reducible apply Shape.bind)
      | (with_reducible apply Shape.header)
      | (with_reducible apply Shape.call)
      | (with_reducible apply Shape.ret)
      | (with_reducible apply Shape.done)
      | (with_reducible apply Shape.fail)
      | (with_reducible apply Shape.required)
      | (with_reducible apply Shape.optional)
      | (with_reducible apply Shape.branch)
      | (intro _)
      | dsimp only))

variable {name : String} {ts : List Field} {hs : List Header}

def Row (d : Endpoint σ) (hs : List Header) :=
  ∀ s c xs, Shape [] (d.admit s c xs) hs

theorem Row.query {out : Atom} {f : σ → Context → Args ts (Flow Nat)}
    (shape : ∀ s c, Inputs (fun m => Shape [] m hs) ts (f s c)) :
    Row (query name ts out f) hs := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Shape.bind ((shape s c).applied valid)
    intro value
    exact Shape.bind Shape.required (fun _ => Shape.ret)
  · trivial

theorem Row.action {f : σ → Context → Args ts (Flow (Result σ))}
    (shape : ∀ s c, Inputs (fun m => Shape [] m hs) ts (f s c)) :
    Row (action name ts f) hs := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (shape s c).applied valid
  · trivial

theorem Row.ackAction {f : σ → Context → Args ts (Flow (Result σ))}
    (shape : ∀ s c, Inputs (fun m => Shape [] m hs) ts (f s c)) :
    Row (ackAction name ts f) hs := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Shape.bind ((shape s c).applied valid)
    exact fun _ => Shape.ret
  · trivial

macro "infer_reads_using " "[" defs:ident,* "]" : tactic =>
  `(tactic| (
    first
      | (apply Row.query <;> intro s c)
      | (apply Row.action <;> intro s c)
      | (apply Row.ackAction <;> intro s c)
    simp only [Inputs, $[$defs:ident],*]
    intros
    check_read_shape))

def SourcePlan (ds : List (Endpoint σ)) := { xss : List (List Header) // obligations Row ds xss }

def SourcePlan.nil : SourcePlan (σ:=σ) [] := ⟨[],True.intro⟩

def SourcePlan.cons {d : Endpoint σ} {ds : List (Endpoint σ)}
    (row : Row d hs) (tail : SourcePlan ds) : SourcePlan (d::ds) :=
  ⟨hs::tail.val,row,tail.property⟩

/-- Infer headers by unifying the suffixes on both sides of every bind.
Unfold request helpers supplied by the caller, leaving arithmetic opaque. -/
macro "infer_read_plan " "[" defs:ident,* "]" : tactic =>
  `(tactic| (repeat' first
    | exact SourcePlan.nil
    | apply SourcePlan.cons
    | infer_reads_using [$[$defs:ident],*]))

variable {bs : List ReadEstimate} {ds : List (Endpoint σ)} {ids : List Nat}
  {owner : World.Address} {k : World.Execution.State} {s : σ}
  {paths : ServiceReplay.Request → Path σ}
  {encode : σ → List Nat} {events : List Event} {rt : EVM.Bytes}
  {router : Bucket.Plan} {groups : List (Coverage.Group σ)}

def SourcePlan.aligned (src : SourcePlan ds) (table : Option (List ReadEstimate)) :=
  table.any fun bs => decide (bs.map ReadEstimate.methods = src.val ∧
    bs.map ReadEstimate.signature = ds.map (·.header.canonical))

theorem SourcePlan.atIndex {src : SourcePlan ds} {idx : Nat} {d : Endpoint σ}
    (aligned : src.aligned (some bs) = true) (atRow : ds[idx]? = some d) :
    ∃ b, bs[idx]? = some b ∧ b.signature = d.header.canonical ∧ Row d b.methods := by
  obtain ⟨hs,sigs⟩ := of_decide_eq_true (show decide (_ ∧ _) = true from aligned)
  have hit := congrArg (fun xs => xs[idx]?) sigs
  simp only [List.getElem?_map,atRow,Option.map_some] at hit
  obtain ⟨b,row,sig⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨b,row,sig,src.property.get idx atRow ?_⟩
  rw [← hs,List.getElem?_map,row]
  rfl

/-- The input determines a priced row and a source disposition at any gas
budget. Sufficient gas fixes the journal outcome as well. Only denials pay
the extra five gas. Neither a prediction nor a receipt is assumed. -/
def FundedRows (encode : σ → List Nat) (owner : World.Address) (k : World.Execution.State)
    (s : σ) (ds : List (Endpoint σ)) (bs : List ReadEstimate) (reader : ∀ i, Reader (paths i)) :=
  ∀ d ∈ ds, ∃ b ∈ bs, b.signature = d.header.canonical ∧
    ∀ i, NextResolved.envelope owner k d i 0 →
      ∃ r, request (reader i) k s d b i = some r ∧
        (b.frame + r.padding ≤ i.frame.gas →
          estimate reader owner k s ds bs i = some r ∧
          ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
            o.exit.success = r.success ∧ PredictedExit encode i.frame.owner (i.credit k) r o)

theorem fundedRows {policy : σ → Context → Request → Prop}
    (reader : ∀ i, Reader (paths i)) (src : SourcePlan (pick ds ids))
    (complete : Coverage.Complete rt router encode events ds groups)
    (aligned : src.aligned (some bs) = true)
    (safe : ∀ d ∈ pick ds ids, Endpoint.StrictReads policy d)
    (rows : obligations (fun d b => NextFrame encode owner k d b fun j out =>
      paths j out (Remote.program d s (j.credit k) j.frame) b.methods) (pick ds ids) bs)
    (supports : ∀ i : ServiceReplay.Request, Coverage.Direct owner i.frame →
      (reader i).Supports (policy s (Surface.message (i.credit k) i.frame))) :
    FundedRows encode owner k s (pick ds ids) bs reader := by
  intro d mem
  obtain ⟨idx,found,atRow⟩ := selected complete mem rfl
  obtain ⟨b,price,sig,shape⟩ := SourcePlan.atIndex aligned atRow
  refine ⟨b,List.mem_of_getElem? price,sig,?_⟩
  intro i admitted
  obtain ⟨p,run⟩ := predict_total
    (safe d mem s (Surface.message (i.credit k) i.frame) i.frame.sender.isLt i.frame.owner.isLt _)
    (supports i admitted.1) (shape _ _ (Surface.params d.header (World.Pure.input i.frame)))
  have predicted : request (reader i) k s d b i = some p.out :=
    Option.map_eq_some_iff.mpr ⟨p,run,rfl⟩
  refine ⟨p.out,predicted,?_⟩
  intro paid
  have byPrice : estimate reader owner k s (pick ds ids) bs i = some p.out := by
    obtain ⟨direct,fresh,pay,write,hit,allow,_⟩ := admitted
    unfold estimate
    exact Option.bind_eq_some_iff.mpr ⟨idx,by rw [hit]; exact found,
      Option.bind_eq_some_iff.mpr ⟨d,atRow,Option.bind_eq_some_iff.mpr ⟨b,price,
        Option.filter_eq_some_iff.mpr ⟨predicted,
          decide_eq_true ⟨direct,fresh,pay,write,hit,allow,paid⟩⟩⟩⟩⟩
  exact ⟨byPrice,estimated reader rows byPrice⟩

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
