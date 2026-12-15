import FormalEVM.IR.Checked.Update.ABI
import FormalEVM.IR.FixedEntry
import FormalEVM.IR.Checked.Update.FilterPath

/-! One source method can be linked into a shared image. The generic proof
    starts at PC 0 and includes the transient guard, bucket dispatch, ABI
    decoding, arithmetic, storage and return. Other method bodies remain
    unconstrained by this certificate. -/
namespace FormalEVM.IR.Checked.Update.Gated
open World World.Execution
open DSL.Checked (Update)
set_option maxHeartbeats 1200000

variable {c : EVM.Bytes} {n pc ret : Nat} {i : EVM.Input}

def offset (n : Nat) := 4+32*n

def endLoads : Nat → Nat → Nat
  | pc, 0 => pc
  | pc, n+1 => endLoads (pc+2+size (offset n)) n

def loads (c : EVM.Bytes) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 =>
    Region.sees c pc [.lit (size (offset n)) (offset n), .op 0x35] &&
    loads c (pc+2+size (offset n)) n

theorem readArgs {xs : List Nat} (ok : loads c pc n = true) (room : xs.length+n ≤ 1024) :
    EVM.Path c i ⟨pc,xs,[]⟩ (6*n) ⟨endLoads pc n,Entry.args n i++xs,[]⟩ := by
  induction n generalizing pc xs with
  | zero => simp [Entry.args,endLoads]; exact .refl _
  | succ n ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at one
    obtain ⟨⟨a,b⟩,d,_⟩ := one
    have first : EVM.Path c i ⟨pc,xs,[]⟩ 6
        ⟨pc+2+size (offset n),EVM.read 32 (i.data.drop (offset n))::xs,[]⟩ := by
      have step := push (xs:=xs) (m:=[]) (i:=i) a b
      rw [show pushFee (offset n) = 3 by simp [pushFee,offset]] at step
      refine EVM.Path.first step (by simp;omega) ?_
      refine EVM.Path.first (g:=3) ?_ (by simp;omega) (.refl _)
      rw [show pc+2+size (offset n) = pc+1+size (offset n)+1 by omega]
      simp only [EVM.step,d]
    have q := first.trans (ih rest (by simp;omega))
    simp only [Entry.args,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,endLoads]
    rw [show 6*(n+1) = 6+6*n by omega]
    exact q

def enterPC (d : Update) (m : Bucket.Method) (ret : Nat) :=
  endLoads (Bucket.body m.pc d.signature.size+1+size ret) d.names.length

def check (c : EVM.Bytes) (d : Update) (p : Plan) (r : Bucket.Plan) (m : Bucket.Method)
    (ret : Nat) :=
  let pc := Bucket.body m.pc d.signature.size
  Bucket.gate c m.pc d.signature.size (GatedBucket.rejectPC r) &&
  Region.sees c pc [.lit (size ret) ret] &&
  loads c (pc+1+size ret) d.names.length &&
  Filter.checks c (GatedBucket.rejectPC r) d.names.length (enterPC d m ret) (Filter.active d) &&
  checkedMethod c d p (Filter.stop (GatedBucket.rejectPC r) (enterPC d m ret) (Filter.active d))
    (GatedBucket.rejectPC r) ret

def paid (d : Update) (r : Bucket.Plan) (ret : Nat) (i : EVM.Input) :=
  GatedBucket.cost r i + Bucket.gateCost d.signature.size + (pushFee ret + 6*d.names.length)

def filtered (d : Update) (p : Plan) (j : State) (f : World.Frame)
    (pc reject paid : Nat) (args : List Nat) :=
  let gs := Filter.active d
  let fee := paid + Filter.cost args reject gs
  if gs.all (Filter.Guard.accepts args) then
    checkedReceipt d p j f (Filter.stop reject pc gs) reject fee args
  else observe j f.owner (denied (project j f.owner) fee f.gas)

def bill (d : Update) (p : Plan) (r : Bucket.Plan) (m : Bucket.Method)
    (ret : Nat) (j : State) (f : World.Frame) : Option Outcome :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if Region.allowed d.signature.size (Pure.input f) then
      if f.gas < 115 then some ⟨j,.exception,0,[]⟩ else
        filtered d p j { f with gas := f.gas-115 } (enterPC d m ret) (GatedBucket.rejectPC r)
          (paid d r ret (Pure.input f)) (Entry.args d.names.length (Pure.input f))
    else if f.gas < FixedEntry.fee r f d.signature + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-(FixedEntry.fee r f d.signature + 5),[]⟩
  else some (Gate.refusal j f.gas)

variable {p : Plan} {d : Update} {j : State} {f : World.Frame}
  {hs : List DSL.Fixed.Header} {rows : List FixedEntry.Row} {r : Bucket.Plan} {m : Bucket.Method}

theorem filteredCut {pc reject paid : Nat} {args : List Nat} {origin : EVM.Frame}
    (img : j.ledger.code f.codeAt = c)
    (pre : Filter.checks c reject d.names.length pc (Filter.active d) = true)
    (body : checkedMethod c d p (Filter.stop reject pc (Filter.active d)) reject ret = true)
    (slots : Words (p.keys.map (project j f.owner).current))
    (count : args.length = d.names.length) (inputs : Words args)
    (before : ReadPath c (snapshot (entry j f origin)) origin paid ⟨pc,args++[ret],[]⟩) :
    eval j (entry j f origin) = filtered d p j f pc reject paid args := by
  have limit := body
  simp only [checkedMethod,method,block,Bool.and_eq_true,decide_eq_true_eq,valid] at limit
  have room := limit.2.2.1.1.1.1.1.2.2.2.2.2
  unfold width at room
  have arm := limit.2.2.2
  have label := arm
  simp only [Region.reject,Bool.and_eq_true,decide_eq_true_eq] at label
  have path := before.trans (ReadPath.pure (Filter.branch pre label.2 count (by omega)))
  unfold filtered
  dsimp only
  split
  next yes =>
    rw [ite_eq_left yes] at path
    exact checkedCut img body slots count inputs path
  next no =>
    rw [ite_eq_right no] at path
    exact refusedRead img arm (by simp;omega) path

theorem runtime (table : FixedEntry.Checked c r hs rows) (hdr : d.signature ∈ hs)
    (mem : m ∈ r.methods) (tag : d.selector = m.tag) (ok : check c d p r m ret = true)
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (slots : Words (p.keys.map (project j f.owner).current))
    (hit : Region.sig (Pure.input f) = d.selector) :
    run j f = bill d p r m ret j f := by
  have installed := GatedBucket.installed table.router
  rw [← img] at installed
  unfold bill
  split
  case isFalse busy => exact installed.run_locked native busy
  next free =>
    split
    case isFalse bad => exact table.malformed img native free hdr hit bad
    next allowed =>
      rw [installed.run_open native free]
      split
      · rfl
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨guard,⟨a,b⟩,_⟩,load⟩,filters⟩,body⟩ := ok
      have limit := body
      simp only [checkedMethod,method,block,Bool.and_eq_true,decide_eq_true_eq,valid] at limit
      have widthOK := limit.2.2.1.1.1.1.1.2.2.2.2.2
      unfold width at widthOK
      have eq := hit.trans tag
      have chosen := (GatedBucket.selected table.router).mpr ⟨mem,eq⟩
      have path := (GatedBucket.enter table.router mem eq).trans
        (Bucket.guarded (tag:=m.tag) guard (GatedBucket.deny table.router)
          (GatedBucket.longEnough table.router chosen))
      simp only [allowed,↓reduceIte] at path
      have prep := EVM.Path.cons (push (i:=Pure.input f) (xs:=[]) (m:=[]) a b)
        (by unfold pushFee;split <;> simp) (readArgs load (by simp;omega))
      exact filteredCut (f:={f with gas:=f.gas-115}) (origin:=⟨5,[],[]⟩)
        img filters body slots (by simp [Entry.args]) (Entry.words _ _) (ReadPath.pure (path.trans prep))

private theorem gas {a : Option Outcome} {fuel : Nat}
    (h : Refines p d j {f with gas := fuel} a) : Refines p d j f a := by
  obtain ⟨out,eq,seen,h⟩ := h
  refine ⟨out,eq,seen,?_⟩
  rcases h with bad|⟨ok,vs,v,done⟩
  · exact .inl bad
  exact .inr ⟨ok,vs,v,done.arguments,done.returned,done.values,done.size,done.static,
    done.slots,done.others,done.logs,done.transient,done.balances,done.code,done.nonce⟩

theorem refines (p : Plan) (r : Bucket.Plan) (m : Bucket.Method) (ret : Nat)
    (hit : Region.sig (Pure.input f) = d.selector) :
    Refines p d j f (bill d p r m ret j f) := by
  unfold bill
  split
  case isFalse =>
    unfold Gate.refusal
    split
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inr rfl⟩⟩
  split
  case isFalse =>
    split
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inr rfl⟩⟩
  next allowed =>
    split
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
    unfold filtered
    dsimp only
    split
    case isFalse =>
      unfold denied
      split <;> simp only [observe,patch_project,Pure.observed,↓reduceIte]
      · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
      · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inr rfl⟩⟩
    unfold checkedReceipt
    dsimp only
    split
    · rw [headerSize] at allowed
      apply gas (fuel:=f.gas-115)
      exact receipt_refines (j:=j) (f:={f with gas:=f.gas-115}) _ _ _
        (by assumption) ⟨hit,allowed⟩
    unfold denied
    split <;> simp only [observe,patch_project,Pure.observed,↓reduceIte]
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inr rfl⟩⟩

def validates (raw : List Nat) (c : EVM.Bytes) (hs : List DSL.Fixed.Header)
    (p : Plan) (r : Bucket.Plan) (m : Bucket.Method) (ret : Nat) :=
  match DSL.Source.CheckedUpdate.parse raw with
  | .error _ => false
  | .ok d => decide (d.signature ∈ hs ∧ m ∈ r.methods ∧ d.selector = m.tag) &&
    check c d p r m ret

structure Certified (raw : List Nat) (c : EVM.Bytes) (hs : List DSL.Fixed.Header)
    (p : Plan) (r : Bucket.Plan) (m : Bucket.Method) (ret : Nat) : Prop where
  table : ∃ rows, FixedEntry.Checked c r hs rows
  early : ∀ d, (DSL.Source.CheckedUpdate.parse raw).toOption = some d →
    ∀ (fields : List Nat) (time : Nat) (args : List Nat), fields.length = d.fields.length → args.length = d.names.length →
      (Filter.active d).all (Filter.Guard.accepts args) ≠ true → d.eval fields time args = none
  source : ∃ d, (DSL.Source.CheckedUpdate.parse raw).toOption = some d ∧
    d.signature ∈ hs ∧ m ∈ r.methods ∧ d.selector = m.tag ∧ valid d p ∧
    ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = c →
      World.Calls.precompile f.codeAt = false →
      Words (p.keys.map (project j f.owner).current) →
      Region.sig (Pure.input f) = d.selector →
      run j f = bill d p r m ret j f ∧ Refines p d j f (run j f)

theorem certify {raw : List Nat} (table : FixedEntry.Checked c r hs rows)
    (ok : validates raw c hs p r m ret = true) : Certified raw c hs p r m ret := by
  refine ⟨⟨rows,table⟩,fun _ _ _ time _ => Filter.refused time,?_⟩
  unfold validates at ok
  cases parsed : DSL.Source.CheckedUpdate.parse raw with
  | error _ => simp [parsed] at ok
  | ok d =>
    simp only [parsed,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hdr,mem,tag⟩,ok⟩ := ok
    have valid := ok
    simp only [check,checkedMethod,method,block,Bool.and_eq_true,decide_eq_true_eq] at valid
    refine ⟨d,rfl,hdr,mem,tag,valid.2.2.2.1.1.1.1.1,?_⟩
    intro j f img native slots hit
    have exactRun := runtime table hdr mem tag ok img native slots hit
    exact ⟨exactRun,exactRun.symm ▸ refines p r m ret hit⟩

end FormalEVM.IR.Checked.Update.Gated
