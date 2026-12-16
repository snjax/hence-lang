import FormalEVM.IR.Auto.Batch.PairSupply
import FormalEVM.IR.Auto.Batch.PairScopedProvider
import FormalEVM.DSL.Conservation

/-! A balance equal to the entire issue rules out a second holder.
Check this on the two actual opening replies of a client invocation. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

set_option maxHeartbeats 1000000

theorem exclusive {b : Nat → Nat} {total owner k : Nat}
    (issued : sumsTo b total) (all : b owner = total) (ne : k ≠ owner) : b k = 0 := by
  let wiped : DSL.State := fun | .field _ i => if i = owner then 0 else b i | _ => 0
  obtain ⟨n,h,eq⟩ := DSL.FieldTotal.update (owner := owner) (b := wiped) issued.1
    (by intro i hi; simp [wiped,hi.symm])
  have le := h.bound k
  simp [wiped,ne,all] at eq le
  omega

def Counted (token : World.Address) (owner n : Nat) (tail : Transcript) : Transcript :=
  (⟨token.val,TokenPeer.interface .balanceOf,[owner]⟩,.returned [n]) ::
    (⟨token.val,TokenPeer.interface .totalSupply,[]⟩,.returned [n]) :: tail

def SoleHolder (base : Nat) (opening : State) (token : World.Address) (owner n : Nat) :=
  sumsTo (stored base (project opening token)) n ∧ value base opening token owner = n ∧
    ∀ who : World.Address, who.val ≠ owner → value base opening token who.val = 0

variable {guarded : Bool} {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw} {book : σ → Nat → Nat}
  {caller token : World.Address} {images : Remote.Images} {j final : State} {o : Outcome}
  {vs : List Calls.Visit} {obs : List Observation} {calls : List Invocation}
  {receipts : List Outcome} {chunks : List (List Calls.Visit)} {base : Nat}
  {peers : Peers} {scope : World.Address → LP.Scope}
  {before after : World.Address → σ}

private theorem childReceipt {req : Request} {f : World.Frame} {e : State}
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (child : Remote.Child images caller req e f) (ran : World.Execution.run e f = some o)
    (kind : P caller req e f o)
    (change : ChangeAt guarded code slots pairs p events ds gs r w ⟨req,e,f,o⟩ before after)
    (image : images token = code) (target : req.target = token.val) :
    (∃ d ∈ ds, d.header = req.method ∧ Hit f d ∧
      Surface.params d.header (World.Pure.input f) = req.args) ∧
    Transition events slots pairs ds e (before token) f o (after token) := by
  have own : f.owner = token := Fin.ext (by rw [← child.direct,← child.target,target])
  have ok : e.ledger.code f.codeAt = code := by rw [child.imagesEq,child.direct,own,image]
  refine ⟨((acts _ _ _ _ _ kind ran).2 ok).2.2.1,?_⟩
  simp only [ChangeAt,ok,ite_true,own] at change
  obtain ⟨b,h,rfl⟩ := change
  simpa only [ite_true] using h.transition

private theorem decodeRead {n : Nat} {req : Request} {f : World.Frame}
    (queryOnly : req.method.view = true) (eq : (Calls.Visit.entryValue ⟨req,j,f,o⟩).2 = .returned [n]) :
    Remote.decode o.exit = .returned [n] ∧ o.exit.success = true := by
  simp only [Calls.Visit.entryValue,queryOnly,ite_true] at eq
  refine ⟨eq,?_⟩
  cases h : o.exit.success <;> simp [Remote.decode,h] at eq ⊢

private theorem countedAt
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (settles : Settles book ds slots pairs events)
    (total : SupplyReceipt book safe ds slots pairs events)
    (scan : Scan P images caller o j obs vs)
    (replay : ReplayBy (AtEntry guarded code slots pairs safe caller images peers scope)
       (ChangeAt guarded code slots pairs p events ds gs r w) vs before after)
    (seen : peers token) (image : images token = code)
    {owner n : Nat} {tail : Transcript}
    (h : vs.map Calls.Visit.entryValue = Counted token owner n tail) :
    sumsTo (book (before token)) n ∧ book (before token) owner = n := by
  cases scan with
  | done => contradiction
  | @step _ _ req e f out _ _ child _ ran kind rest =>
    obtain ⟨first,more⟩ := List.cons.inj h
    obtain ⟨a,b⟩ := Prod.mk.inj first
    obtain ⟨target,method,args⟩ := Request.mk.inj (show
      (⟨req.target,req.method,req.args⟩ : Request) = _ from a)
    have flag : req.method.view = true := by rw [method]; rfl
    have decoded := decodeRead (j := e) (f := f) (o := out) flag b
    cases replay with
    | @step _ _ _ next _ _ change _ later =>
      obtain ⟨⟨d,mem,abi,hit,params⟩,receipt⟩ := childReceipt acts child ran kind change image target
      obtain ⟨eq,stable,bound⟩ := (settles e f out _ _ d mem hit receipt decoded.2).1 owner
        (abi.trans method) (params.trans args)
      have small : book (before token) owner < 256^32 := bound
      have val := decoded.1
      simp [eq,Remote.decode,payload,World.Exit.success,World.Calls.data,write_length,read_write,
        Nat.mod_eq_of_lt small] at val
      refine ⟨?_,val⟩
      generalize obs ++ Remote.segment req f out = earlier at rest
      cases rest with
      | done => contradiction
      | @step _ _ req2 e2 f2 out2 _ _ child2 _ ran2 kind2 _ =>
        obtain ⟨a2,b2⟩ := Prod.mk.inj (List.cons.inj more).1
        obtain ⟨target2,method2,_⟩ := Request.mk.inj (show
          (⟨req2.target,req2.method,req2.args⟩ : Request) = _ from a2)
        have flag2 : req2.method.view = true := by rw [method2]; rfl
        have decoded2 := decodeRead (j := e2) (f := f2) (o := out2) flag2 b2
        cases later with
        | step ready change2 _ _ =>
          obtain ⟨⟨_,_,abi2,hit2,_⟩,receipt2⟩ := childReceipt acts child2 ran2 kind2 change2 image target2
          rw [Hit,abi2,method2] at hit2
          obtain ⟨_,_,reply,_,sum,_⟩ := total e2 f2 out2 _ _
            (ready token seen image).2.2.2.2.1 hit2 receipt2 decoded2.2
          rw [decoded2.1] at reply
          simp only [Reply.returned.injEq,List.cons.injEq,and_true] at reply
          rwa [← stable,reply]

/-- Any client whose first two reads establish ownership of the entire
issue. No restriction on the number or ordering of subsequent transfers. -/
inductive Stock (images : Remote.Images) (code : Bytes) (base : Nat) :
    State → List Outcome → List (List Calls.Visit) → Prop
  | nil {j : State} : Stock images code base j [] []
  | cons {j : State} {o : Outcome} {vs : List Calls.Visit} {receipts : List Outcome} {chunks : List (List Calls.Visit)}
      (opening : ∀ token : World.Address, images token = code →
        ∀ (holder : World.Address) n tail,
        vs.map Calls.Visit.entryValue = Counted token holder.val n tail →
        SoleHolder base j token holder.val n)
      (later : Stock images code base o.pending receipts chunks) :
      Stock images code base j (o :: receipts) (vs :: chunks)

/-- A standalone token call has no child dialogue. Keep the receipt index
and carry the next opening, without asking for any token query replies. -/
theorem Stock.skip (later : Stock images code base o.pending receipts chunks) :
    Stock images code base j (o :: receipts) ([] :: chunks) :=
  .cons (by simp [Counted]) later

theorem inventoryAt
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (settles : Settles book ds slots pairs events)
    (total : SupplyReceipt book safe ds slots pairs events)
    (layout : Physical book slots base)
    (path : Timeline P caller calls j receipts final chunks)
    (record : StatementsBy (AtEntry guarded code slots pairs safe caller images peers scope)
      (ChangeAt guarded code slots pairs p events ds gs r w) receipts chunks before after)
    (start : AtEntry guarded code slots pairs safe caller images peers scope j before)
    (installed : j.ledger.code = images) (cover : ∀ x, reached chunks x → peers x) :
    Stock images code base j receipts chunks := by
  induction path generalizing before with
  | nil => exact .nil
  | @cons i rest j o rs endState vs tail direct ran scan rollback _ ih =>
    cases record with
    | cons within post more =>
      have entry : (i.enter j).ledger.code = images := by
        unfold Invocation.enter
        split <;> exact installed
      have stable := (watchRun (protect := Executed) (fun _ h => h) entry ran).2.2
      refine .cons ?_ (ih more post stable ?_)
      · intro x image holder n tail shape
        rw [entry] at scan
        have seen : peers x := by
          apply cover
          refine ⟨vs,List.mem_cons_self,?_⟩
          generalize (i.enter j) = anchor at scan
          have visits : ∀ {anchor obs}, Scan P images caller o anchor obs vs → ∃ v ∈ vs, v.frame.owner = x := by
            intro anchor obs steps
            cases steps with
            | done => contradiction
            | step _ child _ _ _ _ =>
              have target := congrArg (fun p : Request × Reply => p.1.target) (List.cons.inj shape).1
              exact ⟨_,List.mem_cons_self,Fin.ext (by rw [← child.direct,← child.target]; exact target)⟩
          exact visits scan
        obtain ⟨sum,held⟩ := countedAt acts settles total scan within seen image shape
        have fit := (start x seen image).2.2.1.1
        have law := layout _ _ fit
        refine ⟨by rwa [stored_eq layout fit sum],(law _ holder.isLt).trans held,?_⟩
        intro who ne
        exact (law _ who.isLt).trans (exclusive sum held ne)
      · rintro x ⟨ws,member,found⟩
        exact cover x ⟨ws,List.mem_cons_of_mem _ member,found⟩

def CheckedStock (src : Source) (P : Remote.EffectLaw) :=
  ∀ ⦃caller calls receipts final chunks⦄ (runtime : Bytes) (s : Storage.State)
      (peers : World.Calls.Ledger Accounts) (op : Opening),
    let j := Creation.activate caller runtime s peers op
    Timeline P caller calls j receipts final chunks → src.setup caller j chunks →
      Stock j.ledger.code src.code src.base j receipts chunks

def supplier (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat) (base : Nat)
    (requests : Option (List PairScope.Request)) :=
  match requests with
  | none => provider boot code ds r w base
  | some inputs => scopedProvider boot code ds r w base inputs

theorem checkStock (requests : Option (List PairScope.Request))
    (layout : Physical book slots base)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (settles : Settles book ds slots pairs events)
    (total : SupplyReceipt book safe ds slots pairs events)
    (history : if guarded then FromHistory boot code plan ctor slots pairs safe p events ds gs r w P
        else FromActivation boot code plan ctor slots pairs safe p events ds gs r w P)
    (checked : match requests with | none => True | some qs => PairScope.VisitScope ds r w qs) :
    CheckedStock (supplier boot code ds r w base requests) P := by
  intro caller calls receipts final chunks runtime s peers op j path setup
  have data : AccountsFor guarded boot code plan ctor slots pairs safe p events ds gs r w
      caller j receipts final chunks := by
    cases guarded
    · exact history runtime s peers op path
    · exact history path
  let extra := fun (_ : World.Address) => PairScope.collect ds r w
    ((requests.getD []).map PairScope.probe)
  have origin : ProvenanceWith extra boot code ds r w caller j chunks := by
    cases requests with
    | none => exact setup
    | some qs => exact scopedOrigin (base := base) checked setup
  obtain ⟨_,_,start,_,steps,_⟩ := data extra origin.1 origin.2
  have ledger := inventoryAt acts settles total layout path steps start rfl (fun _ h => h)
  cases requests <;> exact ledger

end FormalEVM.IR.Auto.Batch.Asset
