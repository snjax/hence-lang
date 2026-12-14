import FormalEVM.IR.Checked.Update.Index
import FormalEVM.World.ExecutionStorage
import FormalEVM.World.ReadPath

/-! The time source and the slot owner are the actual block and frame.
    A caller may supply a read-only prefix at any PC (including a router
    after a transient lock check) or use the single-method ABI entry. -/
namespace FormalEVM.IR.Checked.Update
open World World.Execution World.Calls
open DSL.Checked (Update)
set_option maxHeartbeats 800000

def stamp (c : EVM.Bytes) (d : Update) (pc : Nat) :=
  if d.timed then Region.sees c pc [.op 0x42] else true

def afterStamp (d : Update) (pc : Nat) := pc + if d.timed then 1 else 0

def stampFee (d : Update) : Nat := if d.timed then 2 else 0

def method (c : EVM.Bytes) (d : Update) (p : Plan) (pc reject ret : Nat) :=
  stamp c d pc && block c d p (afterStamp d pc) reject ret

variable {c : EVM.Bytes} {d : Update} {p : Plan} {j : State} {f : World.Frame}
  {pc ret reject paid : Nat} {args : List Nat} {origin : EVM.Frame}

theorem stamped {snap : Snapshot} (ok : stamp c d pc = true) (size : args.length ≤ 16) :
    ReadPath c snap ⟨pc,args++[ret],[]⟩ (stampFee d)
      (frame d snap.time args (afterStamp d pc) ret) := by
  cases t : d.timed with
  | false =>
    simp only [frame,env,afterStamp,stampFee,t,Bool.false_eq_true,↓reduceIte,
      List.nil_append,Nat.add_zero]
    exact ReadPath.refl _
  | true =>
    simp only [stamp,t,↓reduceIte,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [frame,env,afterStamp,stampFee,t,↓reduceIte,List.cons_append,List.nil_append]
    exact ReadPath.timestamp ok.1 (by simp;omega)

def entry (j : State) (f : World.Frame) (cpu : EVM.Frame) : Process :=
  {env := f,cpu,journal := j}

def receipt (d : Update) (p : Plan) (j : State) (f : World.Frame)
    (pc reject paid : Nat) (args : List Nat) : Option Outcome :=
  let before := paid + stampFee d
  if f.gas < before then some ⟨j,.exception,0,[]⟩ else
    observe j f.owner (result d p (afterStamp d pc) reject (project j f.owner)
      (context j f) j.ledger.state.timestamp.val args (f.gas-before))

/-- The prefix may enter at any origin, with an arbitrary initial stack
    and memory provided it establishes the method's input convention. -/
theorem cut (img : j.ledger.code f.codeAt = c)
    (ok : method c d p pc reject ret = true)
    (slots : Words (p.keys.map (project j f.owner).current))
    (count : args.length = d.names.length) (inputs : Words args)
    (before : ReadPath c (snapshot (entry j f origin)) origin paid ⟨pc,args++[ret],[]⟩) :
    eval j (entry j f origin) = receipt d p j f pc reject paid args := by
  obtain ⟨ts,checked⟩ := Bool.and_eq_true_iff.mp ok
  have limit := checked
  simp only [block,Bool.and_eq_true,decide_eq_true_eq,valid] at limit
  have bound := limit.1.1.1.1.1.2.2.2.2.2
  unfold width at bound
  have all := (before.trans (stamped ts (by omega))) (entry j f origin) img rfl rfl
  unfold receipt
  dsimp only
  split
  next h => exact all.low h j
  next h =>
    rw [all.paid (Nat.le_of_not_gt h) j]
    have path := sound (e:=context j f) (i:=Pure.input f) checked count inputs
      j.ledger.state.timestamp.isLt slots (f.gas - (paid + stampFee d))
    rw [← img] at path
    exact eval_storage_at (f:=f) path supported

def checkedMethod (c : EVM.Bytes) (d : Update) (p : Plan) (pc reject ret : Nat) :=
  Index.checks c reject d.names.length pc d.signed &&
    method c d p (Index.stop reject pc d.signed) reject ret

def checkedReceipt (d : Update) (p : Plan) (j : State) (f : World.Frame)
    (pc reject paid : Nat) (args : List Nat) : Option Outcome :=
  let g := paid + Index.cost args reject d.signed
  if d.accepts args then receipt d p j f (Index.stop reject pc d.signed) reject g args
  else observe j f.owner (denied (project j f.owner) g f.gas)

theorem refusedRead {xs : List Nat} (img : j.ledger.code f.codeAt = c)
    (ok : Region.reject c reject = true) (room : xs.length ≤ 1022)
    (path : ReadPath c (snapshot (entry j f origin)) origin paid ⟨reject,xs,[]⟩) :
    eval j (entry j f origin) =
      observe j f.owner (denied (project j f.owner) paid f.gas) := by
  have bound := path (entry j f origin) img rfl rfl
  by_cases h : f.gas < paid
  · rw [bound.low h j]
    simp only [denied,ite_eq_left (show f.gas < paid+5 by omega),observe,
      patch_project,Pure.observed,entry]
  rw [bound.paid (Nat.le_of_not_gt h) j]
  have failed := refusal (xs:=xs) (s:=project j f.owner) (i:=Pure.input f)
    (e:=context j f) ok (.refl _ _) room (f.gas-paid)
  rw [← img] at failed
  refine (eval_storage_at (f:=f) failed (by unfold denied;split <;> simp)).trans ?_
  simp only [denied,Nat.zero_add,Nat.sub_sub,show f.gas-paid < 5 ↔ f.gas < paid+5 by omega]

/-- ABI-aware entry. A caller may route to this method at any PC with
    preloaded raw argument words and an arbitrary validated prefix. -/
theorem checkedCut (img : j.ledger.code f.codeAt = c)
    (ok : checkedMethod c d p pc reject ret = true)
    (slots : Words (p.keys.map (project j f.owner).current))
    (count : args.length = d.names.length) (inputs : Words args)
    (before : ReadPath c (snapshot (entry j f origin)) origin paid ⟨pc,args++[ret],[]⟩) :
    eval j (entry j f origin) = checkedReceipt d p j f pc reject paid args := by
  obtain ⟨indices,body⟩ := Bool.and_eq_true_iff.mp ok
  have limit := body
  simp only [method,block,Bool.and_eq_true,decide_eq_true_eq,valid] at limit
  have room := limit.2.1.1.1.1.1.2.2.2.2.2
  unfold width at room
  have arm := limit.2.2
  have label := arm
  simp only [Region.reject,Bool.and_eq_true,decide_eq_true_eq] at label
  have path := before.trans (ReadPath.pure
    (Index.branch indices label.2 count (by omega)))
  unfold checkedReceipt
  dsimp only
  split
  next yes =>
    unfold DSL.Checked.Update.accepts at yes
    rw [ite_eq_left yes] at path
    exact cut img body slots count inputs path
  next no =>
    unfold DSL.Checked.Update.accepts at no
    rw [ite_eq_right no] at path
    exact refusedRead img arm (by simp;omega) path

def routed (c : EVM.Bytes) (d : Update) (p : Plan) :=
  let n := d.names.length
  Entry.gate c d.selector n && Entry.prologue c n &&
  checkedMethod c d p (37+4*n) 23 27

def bill (d : Update) (p : Plan) (j : State) (f : World.Frame) :=
  let n := d.names.length
  if Entry.valid d.selector n (Pure.input f) then
    checkedReceipt d p j f (37+4*n) 23 (49+(4+6*n)) (Entry.args n (Pure.input f))
  else observe j f.owner (denied (project j f.owner) 49 f.gas)

theorem runtime (ok : routed c d p = true)
    (img : j.ledger.code f.codeAt = c) (native : precompile f.codeAt = false)
    (slots : Words (p.keys.map (project j f.owner).current)) :
    run j f = bill d p j f := by
  simp only [routed,Bool.and_eq_true] at ok
  obtain ⟨⟨gate,pro⟩,body⟩ := ok
  have checked := (Bool.and_eq_true_iff.mp body).2
  simp only [method,block,Bool.and_eq_true,decide_eq_true_eq,valid] at checked
  have path := Entry.branch (i:=Pure.input f) gate
  unfold bill
  dsimp only
  split
  next yes =>
    rw [ite_eq_left yes] at path
    have widthOK := checked.2.1.1.1.1.1.2.2.2.2.2
    unfold width at widthOK
    rw [run,native,ite_eq_right (by decide : ¬ false = true)]
    exact checkedCut (origin:={}) img body slots (by simp [Entry.args]) (Entry.words _ _)
      (ReadPath.pure (path.trans (Entry.enter pro (by omega))))
  next no =>
    rw [ite_eq_right no] at path
    have failed := refusal (s:=project j f.owner) (e:=context j f)
      checked.2.2 (EVM.Storage.Path.ofPure path) (by simp) f.gas
    rw [← img] at failed
    change localRun j f = _ at failed
    rw [run_storage native,failed]
    rw [failed]
    unfold denied
    split <;> simp

end FormalEVM.IR.Checked.Update
