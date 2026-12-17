import FormalEVM.IR.Auto.Batch.SlotShield
import FormalEVM.IR.Auto.Batch.ProfileHistory

namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution
namespace Shield

def request (t : Transaction) : Creation.Request := ⟨t.now,t.sender,t.target,0,t.limit,[]⟩

variable {images : Images} {j next : State} {t : Transaction} {index : Nat}

theorem createEffect (kind : t.deploy = some index)
    (ok : checkTx images j t = .ok next) :
    ∃ boot code post gas, images[index]? = some (boot,code) ∧
      Creation.run (boot ++ t.input) (request t) = .created code post gas ∧
      next = Creation.activate t.target code post j.ledger {} := by
  unfold checkTx checkUsing at ok
  simp only [kind,Except.bind,bind,Except.map,pure,throw,throwThe,MonadExceptOf.throw,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i result v path
  repeat' (split at path <;> try contradiction)
  cases path; cases ok
  rename_i found _ _ code post gas ran matched _ _
  simp at matched
  rw [← matched.1] at found
  exact ⟨_,_,_,_,found,ran,rfl⟩

def cleanStart (locked : Domain) (token : Address) (images : Images) :
    List Transaction → Bool
  | [] => false
  | t :: ts =>
    match t.deploy with
    | none => false
    | some 0 => true
    | some i =>
      (t.target != token || images[i]?.any fun pair =>
        checkCreate locked (pair.1 ++ t.input) (request t)) && cleanStart locked token images ts

variable {token : Address} {locked : Domain} {txs : List Transaction} {d : Start}

theorem clearStart (ok : cleanStart locked token images txs = true)
    (found : locateFrom images j txs = some d)
    (prior : Clear locked (j.ledger.state.current token)) :
    Clear locked (d.peers.state.current token) := by
  induction txs generalizing j with
  | nil => contradiction
  | cons t ts ih =>
    rw [locateFrom] at found
    cases h : checkTx images j t <;> rw [h] at found <;> try contradiction
    rw [cleanStart] at ok
    cases kind : t.deploy with
    | none => rw [kind] at ok; contradiction
    | some i =>
      cases i with
      | zero =>
        simp only [kind,beq_self_eq_true,↓reduceIte,Option.some.injEq] at found
        subst d; exact prior
      | succ i =>
        simp only [kind,Bool.and_eq_true] at ok
        simp [kind] at found
        apply ih ok.2 found
        obtain ⟨boot,code,post,gas,slot,ran,rfl⟩ := createEffect kind h
        by_cases own : token = t.target
        · subst token
          have passed := ok.1
          simp [slot] at passed
          simpa only [Creation.activate,Opening.enter,↓reduceIte] using created passed ran
        simp only [Creation.activate,Opening.enter,ite_eq_right own]; exact prior

abbrev ScalarTest := EVM.Storage.State → Bool

/-- Only local setup calls at this role, and all of them must succeed. -/
def prepared (locked : Domain) (token : Address) (test : ScalarTest) :
    State → List Invocation → Bool
  | j, [] => test (project j token)
  | j, i :: more =>
    let k := i.enter j
    decide (i.frame.owner = token ∧ Calls.precompile i.frame.codeAt = false) &&
      checkFrame locked k i.frame &&
      (World.Execution.run k i.frame).any (fun o => prepared locked token test o.pending more)

theorem prepared_ok {test : ScalarTest} {before : List Invocation} {mid : State} {rs : List Outcome}
    (ok : prepared locked token test j before = true)
    (ran : series before j = some (rs,mid)) (pre : Clear locked (project j token).current) :
    test (project mid token) = true ∧ Clear locked (project mid token).current := by
  induction before generalizing j rs with
  | nil =>
    cases Option.some.inj ran
    exact ⟨ok,pre⟩
  | cons i rest ih =>
    simp only [prepared,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨own,native⟩,safe⟩,tail⟩ := ok
    have prior : Clear locked (project (i.enter j) i.frame.owner).current := by
      rw [own,Invocation.enter]
      split <;> exact pre
    obtain ⟨data,left,post,path,kept⟩ := checked safe prior
    have actual : World.Execution.run (i.enter j) i.frame =
        some ⟨patch (i.enter j) i.frame.owner post,.returned data,left,[]⟩ := by
      simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]; exact path
    simp only [actual,Option.any] at tail
    simp only [series,actual,Option.bind_eq_bind,Option.bind] at ran
    split at ran <;> try contradiction
    rename_i pair h
    cases ran
    exact ih tail h (by rw [← own,project_patch]; exact kept)

def check (locked : Domain) (token : Address) (test : ScalarTest)
    (init rt : Bytes) (peers : Images) (txs : List Transaction) (before : List Invocation) :=
  let images := (init,rt) :: peers
  cleanStart locked token images txs && (locate images txs).any fun d =>
    decide (token ≠ d.request.addr) &&
    match Creation.run (init ++ d.tx.input) d.request with
    | .created _ s _ => prepared locked token test (Creation.activate d.request.addr rt s d.peers {}) before
    | _ => false

end Shield

def setup (t : Transaction) : Invocation :=
  let intrinsic := t.input.foldl (fun n b => n + if b == 0 then 4 else 16) 21000
  ⟨⟨t.target,t.target,t.sender,0,t.input,t.limit-intrinsic,false⟩,
   some {timestamp := t.now, warm := fun a => a == t.sender || a == t.target || Calls.precompile a}⟩

def permitted (roots : List Root) (before : List Invocation) :=
  before.all fun i =>
    i.frame.codeAt == i.frame.owner && roots.any fun r =>
      i.frame.codeAt == r.addr && match r.tags with
        | none => true
        | some tags => tags.contains (Region.sig (Pure.input i.frame))

private theorem admitted {roots : List Root} {before : List Invocation}
    (ok : permitted roots before = true) (client : Address) :
    ∀ i ∈ before, Allowed roots client i.frame := by
  intro i mem
  obtain ⟨same,hit⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok i mem)
  obtain ⟨r,m,h⟩ := List.any_eq_true.mp hit
  obtain ⟨own,tag⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨eq_of_beq same,Or.inr ⟨r,m,eq_of_beq own,.inl ⟨eq_of_beq own,?_⟩⟩⟩
  cases eq : r.tags <;> simp_all only [List.contains_iff_mem]

variable {Scope : Type}

/-- The supplied setup has no remaining precondition. The subsequent mixed
    history is arbitrary subject only to root access and profile coverage. -/
def Initialized (init rt : Bytes) (peers : Images) (txs : List Transaction)
    (roots : List Root) (token : Address) (c : Leaf.Catalog Scope)
    (before : List Invocation) (live : Scope) (initial : DSL.State) :=
  ∃ d s fee head mid, locate ((init,rt) :: peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    let entry := Creation.activate d.request.addr rt s d.peers {}
    series before entry = some (head,mid) ∧
    c.profile.repr live initial (project mid token) ∧
    ∀ after : List Invocation, (∀ i ∈ after, Allowed roots d.request.addr i.frame) →
      ∃ tail final, series (before ++ after) entry = some (head ++ tail,final) ∧
        series after mid = some (tail,final) ∧
        (c.covers token (frames after tail) = true →
          let l := c.peer token live
          ∃ t, Explains l.ready (RootEffect l) after mid initial tail final t ∧ l.ready final t)

theorem initialized {init rt : Bytes} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {c : Leaf.Catalog Scope}
    {before : List Invocation} {live : Scope} {initial : DSL.State}
    {locked : Shield.Domain} {test : Shield.ScalarTest}
    (base : ProfileAccounting init rt peers txs roots token c)
    (repr : ∀ st, test st = true → Shield.Clear locked st.current → c.profile.repr live initial st)
    (checked : permitted roots before && Shield.check locked token test init rt peers txs before) :
    Initialized init rt peers txs roots token c before live initial := by
  obtain ⟨d,s,fee,found,created,whole⟩ := base
  simp only [Shield.check,found,Option.any,created,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨access,clean,ne,ok⟩ := checked
  have prior := Shield.clearStart clean found (by intro _ _; rfl)
  have adm := admitted access d.request.addr
  obtain ⟨head,mid,_,_,_,ran,_⟩ := whole {} before [] (by simpa)
  have start := Shield.prepared_ok ok ran (by rw [(Creation.others ne).2.1]; exact prior)
  have exactState := repr _ start.1 start.2
  refine ⟨d,s,fee,head,mid,found,created,ran,exactState,?_⟩
  intro after allowed
  obtain ⟨a,b,tail,final,both,pre,post,_,law⟩ :=
    whole {} before after (List.forall_mem_append.mpr ⟨adm,allowed⟩)
  rw [ran] at pre
  cases pre
  exact ⟨tail,final,both,post,fun covered => law covered live initial exactState⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay
