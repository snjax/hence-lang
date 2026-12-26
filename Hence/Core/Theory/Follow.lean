import Hence.Core.Sound.History
import Hence.Core.Sound.Lasting
import Hence.Core.Theory.Run
import Hence.Core.Spec.History

/-!
The calls of the deployed contract are the calls of a life.

`Run.lean` says what can happen to a contract by its specification, and `Sound/Lasting.lean` which calls of a
history count. Here both become the same thing: the first counted event of an address is a creation as the
specification describes it, and each later one a call that the specification permits, in the state that the one
before it has left. Caller, ether, block time, arguments, results and the answers of others are those of the
machine.
-/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### What it means that a life tells what has happened -/

/-- The calls to others in the specification are those of the machine, with the same answers. A call that the machine
    refused at once had no effect, and the specification can leave it out. -/
inductive Package.Heard (P : Package) : List Spec.Act → List Talk → Prop
  | nil : Heard P [] []
  | skip {xs : List Spec.Act} {v : Talk} {vs : List Talk} (refused : v.result = .refused) (rest : Heard P xs vs) : Heard P xs (v :: vs)
  | next {x : Spec.Act} {xs : List Spec.Act} {v : Talk} {vs : List Talk} (sends : P.Sends v x.request) (answer : x.reply = v.reply x.request)
      (rest : Heard P xs vs) : Heard P (x :: xs) (v :: vs)

/-- The call of the specification is this visit. -/
structure Package.Records (P : Package) (c : Spec.Call) (v : Open.Visit) : Prop where
  /-- Caller, ether of the call and of the contract, and block time. -/
  ctx : c.ctx = ctx v.world v.frame
  input : c.input = Abi.input P.spec v.frame.data
  acts : P.Heard c.acts (P.foreign v.talks)
  values : v.result.exit = .returned (Abi.encode (Abi.outputs P.spec c.input) c.result.values)
  /-- The events, between those of the called contracts. -/
  logs : Threads v.frame.owner v.world (P.foreign v.talks) (c.result.logs.map (Abi.log P.spec v.frame.owner.val)) v.result.pending

/-- The same for a list of calls. -/
inductive Package.Counts (P : Package) : List Spec.Call → List Open.Deed → Prop
  | nil : Counts P [] []
  | cons {c : Spec.Call} {v : Open.Visit} {cs : List Spec.Call} {g : List Open.Deed} (one : P.Records c v) (rest : Counts P cs g) :
      Counts P (c :: cs) (.visit v :: g)

/-- The constructor got these arguments from this creator. -/
inductive Package.Created (P : Package) (c : Spec.Ctx) (args : List Nat) : Open.Deed → Prop
  | birth {C : Child} {o : Order} {b : Option Birth}
      (seen : c = ctx (o.entry (C.package.initcode C.init o)) (o.frame (C.package.initcode C.init o)))
      (sent : Abi.Decodes P.spec o.data args) : Created P c args (.birth C o b)
  | child {C : Child} {data : Bytes} {value : Nat} {v : Talk} (seen : c = v.birth value) (sent : Abi.Decodes P.spec data args) :
      Created P c args (.child C data value v)

/-- The life begins with the first of these deeds, and its calls are the others. -/
def Package.Tells (P : Package) (h : Spec.Life P.spec) (kept : List Open.Deed) : Prop :=
  ∃ d g, kept = d :: g ∧ P.Created h.creator h.args d ∧ P.Counts h.calls g

/-! ### One call -/

section
variable {P : Package} {me : Address} {now : Nat}

/-- What happens during a call, without the machine. -/
theorem Package.Moves.meanwhile {d : Doors} {s t : Spec.State} (h : P.Moves me now d s t) :
    ∃ xs, Spec.Meanwhile P.spec me.val now d s xs t := by
  induction h using Package.Moves.rec (motive_2 := fun f r _ => ∃ acts xs, Spec.Succeeds P.spec me.val now f acts xs r) with
  | refl d s => exact ⟨_,.none d s⟩
  | @step d s t r c i real flow rest ihf ihr =>
    obtain ⟨acts,_,goes⟩ := ihf
    obtain ⟨_,more⟩ := ihr
    exact ⟨_,.call c i real.real real.self real.time (by cases d <;> exact goes) more⟩
  | done r => exact ⟨[],[],.done r⟩
  | shut s a _ ih => obtain ⟨_,_,goes⟩ := ih; exact ⟨_,_,.shut s a goes⟩
  | window _ a _ ihm ihr => obtain ⟨_,during⟩ := ihm; obtain ⟨_,_,goes⟩ := ihr; exact ⟨_,_,.window a during goes⟩

variable [H : Hash] {asked : List Bytes}

theorem Package.Walk.succeeds {φ : Phase} {f g : Spec.Flow} {vs : List Talk} {r : Spec.Outcome} (walk : P.Walk asked me now φ f vs g)
    (ends : g = .done r) : ∃ acts xs, Spec.Succeeds P.spec me.val now f acts xs r ∧ P.Heard acts vs := by
  induction walk with
  | nil g => subst ends; exact ⟨[],[],.done r,.nil⟩
  | skip refused _ ih => obtain ⟨acts,_,goes,heard⟩ := ih ends; exact ⟨acts,_,goes,.skip refused heard⟩
  | shut s sends _ _ ih => obtain ⟨acts,_,goes,heard⟩ := ih ends; exact ⟨_,_,.shut s _ goes,.next sends rfl heard⟩
  | window sends _ moves _ _ ih =>
    obtain ⟨_,during⟩ := moves.meanwhile
    obtain ⟨acts,_,goes,heard⟩ := ih ends
    exact ⟨_,_,.window _ during goes,.next sends rfl heard⟩

omit H in
theorem Spec.Born.of {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome} (real : Genuine me now c)
    (typed : Spec.accepts P.spec.creation.inputs args = true) (flow : (P.spec.create c args).Permits [] (.success r)) :
    Spec.Born P.spec me.val c args r := by
  refine ⟨real.real,real.self,typed,?_⟩
  obtain ⟨g,e,done⟩ := flow
  have nothing : ∀ f : Spec.Flow, f.after [] = some f := fun f => by cases f <;> rfl
  rw [nothing] at e
  rw [Option.some.inj e,done]
  exact rfl

end

namespace Open

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

section
variable [H : Hash] {cs : List Child} {asked : List Bytes} {a : Address} {C : Child}

/-- How a contract gets from one state to another by the deeds that count. Before its creation there is no state. -/
inductive Leads (P : Package) (me : Nat) : Option Spec.State → List Deed → Option Spec.State → Prop
  | nil (m : Option Spec.State) : Leads P me m [] m
  | born {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome} {d : Deed} {g : List Deed} {m : Option Spec.State}
      (real : Spec.Born P.spec me c args r) (founds : P.Created c args d) (rest : Leads P me (some r.state) g m) : Leads P me none (d :: g) m
  | call {s : Spec.State} {c : Spec.Call} {v : Visit} {g : List Deed} {m : Option Spec.State} (fits : c.Fits P.spec me s)
      (records : P.Records c v) (rest : Leads P me (some c.result.state) g m) : Leads P me (some s) (.visit v :: g) m

omit H in
theorem Leads.trans {P : Package} {me : Nat} {m n o : Option Spec.State} {g g' : List Deed} (x : Leads P me m g n) (y : Leads P me n g' o) :
    Leads P me m (g ++ g') o := by
  induction x with
  | nil => exact y
  | born real founds _ ih => exact .born real founds (ih y)
  | call fits records _ ih => exact .call fits records (ih y)

omit H in
theorem Leads.run {P : Package} {me : Nat} {m n : Option Spec.State} {g : List Deed} (x : Leads P me m g n) :
    ∀ s, m = some s → ∀ t, n = some t → ∃ cs, Spec.Run P.spec me s cs t ∧ P.Counts cs g := by
  induction x with
  | nil m => intro s e t e'; cases e.symm.trans e'; exact ⟨[],.nil s,.nil⟩
  | born => intro s e; cases e
  | call fits records _ ih =>
    intro s e t e'
    cases e
    obtain ⟨cs,run,counts⟩ := ih _ rfl t e'
    exact ⟨_,.cons fits run,.cons records counts⟩

omit H in
theorem Leads.life {P : Package} {me : Nat} {g : List Deed} {s : Spec.State} (x : Leads P me none g (some s)) :
    ∃ l : Spec.Life P.spec, l.me = me ∧ l.state = s ∧ P.Tells l g := by
  cases x with
  | born real founds rest =>
    obtain ⟨cs,run,counts⟩ := rest.run _ rfl _ rfl
    exact ⟨⟨me,_,_,_,real,cs,s,run⟩,rfl,rfl,_,_,rfl,founds,counts⟩

variable (asked a C) in
/-- The contract `C` stands at the address `a` in this state, or nobody of ours does. -/
def Here (r : Ours) (j : State) : Option Spec.State → Prop
  | none => ∀ D, (a,D) ∉ r
  | some s => (a,C) ∈ r ∧ C.package.At asked (account a j) (.idle s)

variable (asked a C) in
/-- The deeds `g` lead the contract from one world to the other. Only a history in which nobody else gets the address is of interest. -/
def Goes (r : Ours) (j : State) (g : List Deed) (s : Ours) (k : State) : Prop :=
  (∀ D, (a,D) ∈ s → D = C) → ∀ m, Here asked a C r j m → ∃ n, Leads C.package a.val m g n ∧ Here asked a C s k n

variable (asked a C) in
/-- What is already known about the deeds of a history. -/
structure Clear (l : List Deed) : Prop where
  exact : ∀ v, .visit v ∈ l → v.exact = true
  meets : ∀ d ∈ l, (∀ v, d = .visit v → v.frame.owner = a ∧ v.contract = C) → d.Meets asked ∧ d.Real

theorem Clear.left {l l' : List Deed} (h : Clear asked a C (l ++ l')) : Clear asked a C l :=
  ⟨fun v m => h.exact v (List.mem_append_left _ m),fun d m => h.meets d (List.mem_append_left _ m)⟩

theorem Clear.right {l l' : List Deed} (h : Clear asked a C (l ++ l')) : Clear asked a C l' :=
  ⟨fun v m => h.exact v (List.mem_append_right _ m),fun d m => h.meets d (List.mem_append_right _ m)⟩

variable {r s : Ours} {j k : State} {m : Option Spec.State}

theorem Here.like (h : Here asked a C r j m) (same : (a,C) ∈ r → j.ledger.code a = C.package.runtime → k.ledger.code a = j.ledger.code a ∧
    k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a) : Here asked a C r k m := by
  cases m with
  | none => exact h
  | some s =>
    have ⟨x,y,z⟩ := same h.1 h.2.code
    exact ⟨h.1,h.2.like x y z⟩

theorem Goes.refl (alike : ∀ m, Here asked a C r j m → Here asked a C r k m) : Goes asked a C r j [] r k :=
  fun _ m h => ⟨m,.nil m,alike m h⟩

theorem Goes.back {g : List Deed} {i : State} (alike : ∀ m, Here asked a C r j m → Here asked a C r k m) (h : Goes asked a C r k g s i) :
    Goes asked a C r j g s i := fun one m here => h one m (alike m here)

theorem Goes.on {g : List Deed} {i : State} (h : Goes asked a C r j g s i) (alike : ∀ m, Here asked a C s i m → Here asked a C s k m) :
    Goes asked a C r j g s k := fun one m here => have ⟨n,lead,there⟩ := h one m here; ⟨n,lead,alike n there⟩

theorem Goes.trans {u : Ours} {i : State} {g g' : List Deed} (x : Goes asked a C r j g s k) (kept : ∀ x ∈ s, x ∈ u) (y : Goes asked a C s k g' u i) :
    Goes asked a C r j (g ++ g') u i := fun one m h =>
  have ⟨_,lead,there⟩ := x (fun D h => one D (kept _ h)) m h
  have ⟨_,lead',there'⟩ := y one _ there
  ⟨_,lead.trans lead',there'⟩

/-- A new contract appears at the address `n`. -/
theorem Goes.add {n : Address} {D : Child} {d : Deed} (alike : ∀ m, Here asked a C r j m → Here asked a C r k m)
    (free : ∀ m, n = a → Here asked a C r j m → m = none)
    (makes : d.Creates a ↔ n = a)
    (born : n = a → D = C → ∃ c args o, Spec.Born C.package.spec a.val c args o ∧ C.package.Created c args d ∧ C.package.At asked (account a k) (.idle o.state)) :
    Goes asked a C r j (d.created a) ((n,D) :: r) k := by
  intro one m h
  by_cases here : n = a
  · have same : D = C := one D (here ▸ List.mem_cons_self)
    cases free m here h
    obtain ⟨c,args,o,real,founds,at_⟩ := born here same
    rw [show d.created a = [d] from ite_eq_left (makes.mpr here)]
    exact ⟨some o.state,.born real founds (.nil _),by rw [← here,← same]; exact List.mem_cons_self,at_⟩
  · rw [show d.created a = [] from ite_eq_right fun x => here (makes.mp x)]
    refine ⟨m,.nil m,?_⟩
    have there := alike m h
    cases m with
    | none =>
      intro E mem
      rcases List.mem_cons.mp mem with e | mem
      · cases e; exact here rfl
      · exact there E mem
    | some s => exact ⟨List.mem_cons_of_mem _ there.1,there.2⟩

/-! ### The induction -/

/-- One of our contracts that is not at the address `a`, or that is. -/
private def Owns (asked : List Bytes) (a : Address) (C : Child) (r : Ours) (p : Process) (l : List Deed) (x : Bool) (o : Outcome) (s : Ours)
    (g : List Deed) : Prop :=
  x = true → Clear asked a C l → o.exit.success = true → (∀ x ∈ r, x ∈ s) ∧ (p.env.owner ≠ a → Goes asked a C r p.journal g s o.pending)

private def Calls (asked : List Bytes) (a : Address) (C : Child) (r : Ours) (j : State) (l : List Deed) (o : Outcome) (s : Ours)
    (g : List Deed) : Prop :=
  Clear asked a C l → (o.exit.success = true → (∀ x ∈ r, x ∈ s) ∧ Goes asked a C r j g s o.pending) ∧ (¬ o.exit.success = true → g = [])

private def Others (asked : List Bytes) (a : Address) (C : Child) (w : Chain) (l : List Deed) (v : Chain) (g : List Deed) : Prop :=
  Clear asked a C l → (∀ x ∈ w.ours, x ∈ v.ours) ∧ Goes asked a C w.ours w.state g v.ours v.state

/-- One visit of the contract itself. -/
private theorem visited {f : Frame} {l : List Deed} {vs : List Talk} {o : Outcome} (clear : Clear asked a C l)
    (there : .visit ⟨C,j,r,f,vs,true,o⟩ ∈ l) (owner : f.owner = a) (mem : (f.owner,C) ∈ r) (worked : o.exit.success = true)
    (kept : ∀ x ∈ r, x ∈ s) : Goes asked a C r j [.visit ⟨C,j,r,f,vs,true,o⟩] s o.pending := by
  subst owner
  intro _ m here
  have ⟨⟨_,_,acts,_⟩,real⟩ := clear.meets _ there fun v e => by cases e; exact ⟨rfl,rfl⟩
  cases m with
  | none => exact absurd mem (here C)
  | some t =>
    obtain ⟨ψ,act,after⟩ := acts _ here.2
    cases act with
    | short _ exit | static _ _ exit | unhelped _ _ exit | failed _ _ _ _ _ exit => rw [show o.exit = _ from exit] at worked; cases worked
    | done q walk exit threads =>
      obtain ⟨xs,_,goes,heard⟩ := walk.succeeds rfl
      have real : Genuine f.owner (blockTime j) (ctx j f) := real
      exact ⟨some q.state,.call (c := ⟨⟨ctx j f,Abi.input C.package.spec f.data,xs,q⟩,_⟩) ⟨real.real,real.self,goes⟩ ⟨rfl,rfl,heard,exit,threads⟩ (.nil _),
        kept _ mem,after⟩

private theorem owner_next {p q : Process} (h : LocalCreate.step p = .next q) (ne : p.env.owner ≠ a) : q.env.owner ≠ a := by
  rw [(top_stays h).1]; exact ne

/-- Another frame of ours does one instruction. -/
private theorem here_next (solid : C.package.runtime ≠ []) {p q : Process} (h : LocalCreate.step p = .next q) (ne : p.env.owner ≠ a)
    (m : Option Spec.State) (here : Here asked a C r p.journal m) : Here asked a C r q.journal m :=
  here.like fun _ code => same_alike (top_foreign ne (by rw [code]; exact solid) h).1

theorem Steps.goes (cert : Certificate cs) (known : C ∈ cs) {static : Bool} {l : List Deed} {w v : Chain} {steps : Steps cs asked static w l v}
    {g : List Deed} (h : steps.Keeps a g) (clear : Clear asked a C l) :
    (∀ x ∈ w.ours, x ∈ v.ours) ∧ Goes asked a C w.ours w.state g v.ours v.state := by
  have solid := cert.code C known
  revert clear
  refine Steps.Keeps.rec (cs := cs) (asked := asked) (a := a)
    (motive_1 := fun {_ r p l _ x b s} _ g _ => Owns asked a C r p l x b s g)
    (motive_2 := fun {r j _ l b s} _ g _ => Calls asked a C r j l b s g)
    (motive_3 := fun {_ w l v} _ g _ => Others asked a C w l v g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- our code ends
    intro i r p e left act _ _ ok
    refine ⟨fun _ m => m,fun _ => .refl fun m here => ?_⟩
    rw [show (close i p e left).pending = p.journal from ite_eq_left ok]
    exact here
  · exact fun _ _ no => nomatch no
  · intro i r s p q l vs x b g act asks rest after ih sure clear ok
    obtain ⟨kept,goes⟩ := ih sure clear ok
    exact ⟨kept,fun ne => .back (here_next solid act ne) (goes (owner_next act ne))⟩
  · -- our code creates a contract of the family
    intro i r s p q l vs x b D data value g ours act asks rest after ih sure clear ok
    obtain ⟨kept,goes⟩ := ih sure (Clear.right (l := [_]) clear) ok
    have old : ∀ x ∈ r, x ∈ (if raised p q = .failed then r else ((Talk.mk p (.created q)).fresh,D) :: r) := by
      intro x m
      split
      · exact m
      · exact List.mem_cons_of_mem _ m
    refine ⟨fun x m => kept x (old x m),fun ne => .trans ?_ kept (goes (owner_next act ne))⟩
    by_cases failed : raised p q = .failed
    · rw [ite_eq_left failed]
      have none_ : (Deed.child D data value ⟨p,.created q⟩).created a = [] := ite_eq_right fun x => x.2 failed
      rw [none_]
      exact .refl (here_next solid act ne)
    · rw [ite_eq_right failed]
      refine .add (here_next solid act ne) (fun m same here => ?_) ⟨And.left,fun e => ⟨e,failed⟩⟩ fun same own => ?_
      · subst same
        cases m with
        | none => rfl
        | some t => exact absurd (here.2.code.symm.trans (raised_empty ours.creates act failed)) solid
      · subst own same
        have ⟨⟨raises,_⟩,real⟩ := clear.meets _ List.mem_cons_self fun v e => by cases e
        have real := real failed ne
        have same : (Talk.mk p (.created q)).reply (.create "" [] [] 0) = raised p q := rfl
        rw [same] at raises
        revert raises failed
        generalize raised p q = answer
        intro failed raises
        cases raises with
        | barred | short | failed => exact absurd rfl failed
        | done o flow ready =>
          have ⟨args,decodes,flow⟩ := Abi.create_done flow
          exact ⟨_,args,o,.of real decodes.2.2.2 flow,.child rfl decodes,ready⟩
  · -- our code calls somebody
    intro i r r' s p t b o l l' vs x g g' act child rest during after ihc ihr sure clear ok
    have ⟨good,bad⟩ := ihc clear.left
    obtain ⟨kept,goes⟩ := ihr sure clear.right ok
    have go := top_enter act
    by_cases fine : b.exit.success = true
    · obtain ⟨old,first⟩ := good fine
      have now : (settle ⟨t.entry,r⟩ r' b).ours = r' := by unfold settle; rw [ite_eq_left fine]
      rw [now] at kept goes
      refine ⟨fun x m => kept x (old x m),fun ne => .trans (.on (.back (fun m here => ?_) first) fun m here => ?_) kept
        (goes (by rw [(enter_stays go).1]; exact ne))⟩
      · obtain ⟨_,_,_,_,e⟩ := foreign_enter ne go
        exact here.like fun _ _ => credit_alike e
      · exact here.like fun _ _ => same_alike (account_resume.trans (ite_eq_left fine))
    · have now : (settle ⟨t.entry,r⟩ r' b).ours = r := by unfold settle; rw [ite_eq_right fine]
      rw [now] at kept goes
      rw [bad fine]
      refine ⟨kept,fun ne => .trans (.refl fun m here => ?_) kept (goes (by rw [(enter_stays go).1]; exact ne))⟩
      obtain ⟨_,_,same,_⟩ := foreign_enter ne go
      exact here.like fun _ _ => same_alike ((account_resume.trans (ite_eq_right fine)).trans same)
  · -- one of ours is called
    intro r s j f l vs x b D g mem code run during ih clear
    refine ⟨fun ok => ?_,fun no => ite_eq_right no⟩
    have there : Deed.visit ⟨D,j,r,f,vs,x,b⟩ ∈ l ++ [.visit ⟨D,j,r,f,vs,x,b⟩] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have sure : x = true := clear.exact _ there
    subst sure
    obtain ⟨kept,goes⟩ := ih rfl clear.left ok
    refine ⟨kept,?_⟩
    rw [show lasts b (Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g) = Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g from ite_eq_left ok]
    by_cases own : f.owner = a
    · rw [show Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g = [.visit ⟨D,j,r,f,vs,true,b⟩] from ite_eq_left own]
      intro one
      have same : D = C := one D (own ▸ kept _ mem)
      subst same
      exact visited clear there own mem ok kept one
    · rw [show Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g = g from ite_eq_right own]
      exact goes own
  · -- others are called
    intro r j l w b g f out steps post gas size during ih clear
    refine ⟨fun ok => ?_,fun no => ite_eq_right no⟩
    obtain ⟨kept,goes⟩ := ih clear
    rw [show lasts b g = g from ite_eq_left ok,post,ite_eq_left ok]
    exact ⟨kept,goes⟩
  · exact fun w _ => ⟨fun _ m => m,.refl fun _ here => here⟩
  · intro static l k g w v step rest after ih clear
    obtain ⟨kept,goes⟩ := ih clear
    refine ⟨kept,.back (fun m here => here.like fun mem _ => ?_) goes⟩
    obtain ⟨_,e,_⟩ := step.kept a C mem
    exact credit_alike e
  · -- others call one of ours
    intro static k D f l l' b s g g' w v step call rest during after ihc ihr clear
    have ⟨good,bad⟩ := ihc clear.left
    obtain ⟨kept,goes⟩ := ihr clear.right
    by_cases fine : b.exit.success = true
    · obtain ⟨old,first⟩ := good fine
      have now : settle w s b = ⟨b.pending,s⟩ := ite_eq_left fine
      rw [now] at kept goes
      exact ⟨fun x m => kept x (old x m),.trans (.back (fun m here => here.like fun mem _ => credit_alike (step.paid a C mem)) first) kept goes⟩
    · have now : settle w s b = w := ite_eq_right fine
      rw [now] at kept goes
      rw [bad fine]
      exact ⟨kept,goes⟩
  · -- others create one of ours
    intro static l g w v D o step asks rest after ih clear
    obtain ⟨kept,goes⟩ := ih (Clear.right (l := [_]) clear)
    have ⟨meets,real⟩ := clear.meets _ List.mem_cons_self fun v e => by cases e
    have drift (m) (here : Here asked a C w.ours w.state m) : Here asked a C w.ours o.world m := here.like fun mem _ => by
      obtain ⟨_,e,_⟩ := step.drift.kept a C mem
      exact credit_alike e
    have real : Genuine o.me (blockTime o.world) (ctx (o.entry (D.package.initcode D.init o)) (o.frame (D.package.initcode D.init o))) := real
    revert meets kept goes
    generalize made : birth o (D.package.initcode D.init o) = b
    intro kept goes ⟨b',same,begins,_⟩
    subst same
    cases begins with
    | invalid | long | short | failed =>
      refine ⟨kept,.trans ?_ kept goes⟩
      rw [show Deed.created a (.birth D o _) = [] from ite_eq_right fun ⟨_,_,e⟩ => nomatch e]
      exact .refl drift
    | done k q flow logs ready =>
      have ⟨others,_⟩ := birth_world (cert.alone D step.known) step.lawful made
      refine ⟨fun x m => kept x (List.mem_cons_of_mem _ m),.trans (.add (fun m here => ?_) (fun m same here => ?_) ⟨And.left,fun e => ⟨e,_,rfl⟩⟩
        fun same own => ?_) kept goes⟩
      · by_cases same : a = o.me
        · cases m with
          | none => exact here
          | some t => exact absurd ((drift _ here).2.code.symm.trans (same ▸ step.lawful.code)) solid
        · exact (drift m here).like fun _ _ => others a same
      · subst same
        cases m with
        | none => rfl
        | some t => exact absurd ((drift _ here).2.code.symm.trans step.lawful.code) solid
      · subst own same
        have ⟨args,decodes,flow⟩ := Abi.create_done flow
        exact ⟨_,args,q,.of real decodes.2.2.2 flow,.birth rfl decodes,ready⟩
  · exact fun _ _ _ ih clear => ih clear.right

theorem History.goes (cert : Certificate cs) (known : C ∈ cs) {l : List Deed} {w v : Chain} {past : History cs asked w l v} {g : List Deed}
    (h : past.Keeps a g) (clear : Clear asked a C l) : (∀ x ∈ w.ours, x ∈ v.ours) ∧ Goes asked a C w.ours w.state g v.ours v.state := by
  induction h with
  | done w => exact ⟨fun _ m => m,.refl fun _ here => here⟩
  | next opens steps rest during after ih =>
    obtain ⟨old,first⟩ := steps.goes cert known during clear.left
    obtain ⟨kept,goes⟩ := ih clear.right
    refine ⟨fun x m => kept x (old x m),.trans (.back (fun m here => ?_) first) kept goes⟩
    cases m with
    | none => exact here
    | some s => exact ⟨here.1,here.2.later (opens.code a C here.1) (opens.storage a C here.1) (opens.transient a C here.1)⟩

/-- Every contract of a closed group has a life that tells what has happened to it. -/
theorem Certificate.tells (cert : Certificate cs) {j : State} {l : List Deed} {w : Chain} (past : History cs asked ⟨j,[]⟩ l w)
    (safe : ¬ Collides H (width cs) asked) {G : Group} (closed : Closed asked l G) (mem : (a,C) ∈ w.ours) (inside : G a C)
    {g : List Deed} (kept : past.Keeps a g) :
    ∃ h : Spec.Life C.package.spec, h.me = a.val ∧ C.package.At asked (account a w.state) (.idle h.state) ∧ C.package.Tells h g := by
  have ⟨fits,_,rested,exact_⟩ := (past.plain G.wide).explained (K := .plain cs G.wide) cert (cert.loose rfl rfl) safe (.none j) closed.wide
  have clear : Clear asked a C l := ⟨exact_,fun d m own => by
    have fits := fits d m (by
      cases d with
      | visit v => have ⟨x,y⟩ := own v rfl; exact .inl (by rw [x,y]; exact inside)
      | birth | child => trivial)
    exact ⟨fits.meets,fits.real⟩⟩
  obtain ⟨n,lead,here⟩ := (past.goes cert (rested.solid a C mem).known kept clear).2 (fun D m => rested.one a D C m mem) none (fun _ => List.not_mem_nil)
  cases n with
  | none => exact absurd mem (here C)
  | some s =>
    obtain ⟨h,me,rfl,tells⟩ := lead.life
    exact ⟨h,me,here.2,tells⟩

end
end Open
end Hence.Core
