import FormalEVM.Proof.Account.Proxy.Activate

namespace FormalEVM.Proof.Account.Proxy
open World World.Execution
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def finalReceipt (d : Config) (rt rt' : Bytes) (j : State) (z : Snapshot) (f : Frame) :=
  if EVM.read 4 f.data = selector then adminReceipt d j f
  else expectedCode d j f (if z.active then rt' else rt)

/-- The model of the selected code also covers inputs on which no delegate
    is entered. Only finalReceipt determines whether an invocation occurs. -/
structure Receipt (d : Config) (rt rt' : Bytes) (slot : String) (c c' : DSL.Contract)
    (j : State) (z : Snapshot) (f : Frame) (a : Outcome) (t : Snapshot) : Prop where
  exactRun : a = finalReceipt d rt rt' j z f
  selected : (message d j f).target = if z.active then d.second else d.first
  model : ∃ bound, Response (if z.active then c' else c) slot bound (localState j f) z.book f
    (grant d j f) (executeCode d j f (if z.active then rt' else rt))
  effect : Effect d c c' j z f a t

variable {d : Config} {c c' : DSL.Contract} {init init' rt rt' : Bytes} {prices prices' : Prices}
    {intrinsic paid cost intrinsic' paid' cost' : Nat} {slot v u : String}
    {e : DSL.Expr} {g h : Bool} {target : Address} {j final : State} {z t last : Snapshot}
    {f : Frame} {a : Outcome} {calls : List Invocation} {receipts : List Outcome}

theorem Ready.step (r : Ready d target rt rt' slot j z) (loc : Direct target f)
    (old : Package prices c init rt intrinsic paid cost)
    (fresh : Package prices' c' init' rt' intrinsic' paid' cost')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape c' slot v u e h) :
    ∃ a t, Execution.run j f = some a ∧ Receipt d rt rt' slot c c' j z f a t ∧
      Ready d target rt rt' slot a.pending t := by
  obtain ⟨rfl,atCode⟩ := loc
  have model : ∃ bound, Response (if z.active then c' else c) slot bound (localState j f) z.book f
      (grant d j f) (executeCode d j f (if z.active then rt' else rt)) := by
    cases z.active
    · exact ⟨_,response old source j f (s := localState j f) r.rep _⟩
    · exact ⟨_,response fresh dest j f (s := localState j f) r.rep _⟩
  obtain ⟨bound,law⟩ := model
  by_cases hit : EVM.read 4 f.data = selector
  · obtain ⟨t,effect,post⟩ := r.activate (c := c) (c' := c') hit
    have actual := adminRun (f := f) (d := d) (j := j) (by rw [atCode,r.native])
      (by rw [atCode,r.proxy]) hit
    exact ⟨_,t,actual,⟨by rw [finalReceipt,ite_eq_left hit],r.selected,⟨_,law⟩,effect⟩,post⟩
  · obtain ⟨t,effect,post⟩ := r.forwarded hit law
    exact ⟨_,t,r.forward atCode hit law.bounded,
      ⟨by rw [finalReceipt,ite_eq_right hit],r.selected,⟨_,law⟩,effect⟩,post⟩

theorem Receipt.activation (r : Receipt d rt rt' slot c c' j z f a t)
    (hit : EVM.read 4 f.data = selector) :
    a.exit.success = true ↔ MayUpgrade d f ∧ adminNeed j f ≤ f.gas := by
  rw [r.exactRun,finalReceipt,ite_eq_left hit]
  exact activate_iff d j f hit

/-- Reconstruct the version bit entirely from the caller, calldata,
    value, mode and observed success of the proxy. -/
def switched (d : Config) (f : Frame) (a : Outcome) : Bool :=
  decide (EVM.read 4 f.data = selector ∧ 4 ≤ f.data.length ∧
    f.sender = d.admin ∧ f.value = 0 ∧ f.readOnly = false ∧ a.exit.success = true)

theorem Effect.next (effect : Effect d c c' j z f a t) :
    t.active = (z.active || switched d f a) := by
  cases effect with
  | failure kind _ same =>
    have bad : a.exit.success = false := by rcases kind with x|x <;> rw [x] <;> rfl
    simp [switched,bad,same]
  | upgrade ok done _ next =>
    obtain ⟨hit,len,sender,value,ro⟩ := ok
    simp [next,switched,hit,len,sender,value,ro,done,Exit.success]
  | method ordinary _ _ same _ => simp [switched,ordinary,same]

def switches (d : Config) : List Invocation → List Outcome → Bool
  | i :: is, a :: rs => switched d i.frame a || switches d is rs
  | _, _ => false

abbrev Timeline (d : Config) (target : Address) (rt rt' : Bytes) (slot : String)
    (c c' : DSL.Contract) :=
  Explains (Ready d target rt rt' slot) (Receipt d rt rt' slot c c')

theorem Timeline.active (history : Timeline d target rt rt' slot c c' calls j z receipts final last) :
    last.active = (z.active || switches d calls receipts) := by
  induction history with
  | nil => simp [switches]
  | cons _ _ _ step _ ih => rw [ih,step.effect.next,switches,Bool.or_assoc]

theorem Timeline.committed (history : Timeline d target rt rt' slot c c' calls j z receipts final last)
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape c' slot v u e h)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (clean : EVM.methodID (u ++ "(uint256)") ≠ selector) :
    DSL.Account.Committed c u z.book (updates u calls receipts) last.book := by
  induction history with
  | nil => exact .nil
  | cons _ _ _ step _ ih => exact (step.effect.committed source dest diff clean).append ih

theorem Timeline.outside (history : Timeline d target rt rt' slot c c' calls j z receipts final last)
    (ok : ∀ i ∈ calls, Direct target i.frame) :
    Outside target j final := by
  intro addr k away
  induction history with
  | nil => rfl
  | @cons i is j z a t receipts final last _ _ _ step _ ih =>
    have loc := (ok i (by simp)).1
    have other := step.effect.outside
    rw [loc] at other
    have enter : (i.enter j).ledger.state.current = j.ledger.state.current := by
      unfold Invocation.enter
      split <;> rfl
    rw [ih (fun b hb => ok b (List.mem_cons_of_mem i hb)),other _ _ away,enter]

structure Audit (d : Config) (target : Address) (rt rt' : Bytes) (slot u : String)
    (e : DSL.Expr) (c c' : DSL.Contract) (calls : List Invocation) (j : State) (z : Snapshot)
    (receipts : List Outcome) (final : State) (last : Snapshot) : Prop where
  ran : series calls j = some (receipts,final)
  history : Timeline d target rt rt' slot c c' calls j z receipts final last
  linked : Ready d target rt rt' slot final last
  version : last.active = (z.active || switches d calls receipts)
  old : DSL.Account.Committed c u z.book (updates u calls receipts) last.book
  fresh : DSL.Account.Committed c' u z.book (updates u calls receipts) last.book
  words : ∀ who : Address,
    (DSL.Account.stream who.val (updates u calls receipts)).foldl (DSL.Cell.accumulate e)
      (some (j.ledger.state.current target who.val)) = some (final.ledger.state.current target who.val)
  outside : Outside target j final

theorem Ready.audit (r : Ready d target rt rt' slot j z)
    (old : Package prices c init rt intrinsic paid cost)
    (fresh : Package prices' c' init' rt' intrinsic' paid' cost')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape c' slot v u e h)
    (clean : EVM.methodID (u ++ "(uint256)") ≠ selector)
    (ok : ∀ i ∈ calls, Direct target i.frame) :
    ∃ receipts final last, Audit d target rt rt' slot u e c c' calls j z receipts final last := by
  obtain ⟨receipts,final,last,ran,history,post⟩ :=
    explainSeries Ready.enter (fun link loc => link.step loc old fresh source dest) r ok
  have done := Timeline.committed history source dest (old.proofs source).1 clean
  refine ⟨_,_,_,ran,history,post,Timeline.active history,done,done.transport source dest,
    ?_,Timeline.outside history ok⟩
  intro who
  change (DSL.Account.stream who.val (updates u calls receipts)).foldl (DSL.Cell.accumulate e)
    (some ((project j target).current who.val)) = some ((project final target).current who.val)
  rw [(r.rep _ who.isLt).1,(post.rep _ who.isLt).1]
  exact done.fold source who.val

end FormalEVM.Proof.Account.Proxy
