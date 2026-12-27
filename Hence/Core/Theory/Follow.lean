import Hence.Core.Sound.History
import Hence.Core.Sound.Times
import Hence.Core.Theory.Run
import Hence.Core.Theory.Same
import Hence.Core.Sound.Family

/-!
The calls of the deployed contract are the calls of a life.

`Run.lean` says what can happen to a contract by its specification, and `Sound/Lasting.lean` which calls of a
history count. Here both become the same thing: the first counted event of an address is a creation as the
specification describes it, and each later one a call that the specification permits, in the state that the one
before it has left. Caller, ether, block time, arguments, results and the answers of others are those of the
machine. The same holds for the calls that came in while another one was waiting.
-/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-! ### What it means that a life tells what has happened -/

/-- The calls to others in the specification are those of the machine, with the same answers. A call that the machine
    refused at once had no effect, and one to a contract that the machine itself contains changes nothing and runs no code. The
    specification can leave out both. -/
inductive Package.Heard (P : Package) : List Spec.Act → List Talk → Prop
  | nil : Heard P [] []
  | skip {xs : List Spec.Act} {v : Talk} {vs : List Talk} (idle : v.Idle) (rest : Heard P xs vs) : Heard P xs (v :: vs)
  | next {x : Spec.Act} {xs : List Spec.Act} {v : Talk} {vs : List Talk} (sends : P.Sends v x.request) (answer : x.reply = v.reply x.request)
      (rest : Heard P xs vs) : Heard P (x :: xs) (v :: vs)

/-- The call of the specification is this visit. The state afterwards is said by `Inside` and `Counts`. -/
structure Package.Records (P : Package) (c : Spec.Entered) (v : Open.Visit) : Prop where
  /-- Caller, ether of the call and of the contract, and block time. -/
  ctx : c.ctx = ctx v.world v.frame
  input : c.input = Abi.input P.spec v.frame.data
  acts : P.Heard c.acts (P.foreign v.talks)
  values : v.result.exit = .returned (Abi.encode (Abi.outputs P.spec c.input) c.result.values)
  /-- The events, between those of the called contracts. -/
  logs : Threads v.frame.owner v.world (P.foreign v.talks) (c.result.logs.map (Abi.log P.spec v.frame.owner.val)) v.result.pending

section
variable (P : Package) [Hash] (asked : List Bytes)

/-- The same for the calls that came in while the contract was waiting, in the order in which they ended. After each of them the
    storage has its state, and the contract is still waiting. One without a lock looks then as if it rested, see `Package.waiting`. The specification can leave out a static one, since that has changed
    nothing. -/
inductive Package.Inside : List Spec.Entered → List Open.Visit → Prop
  | nil : Inside [] []
  | view {xs : List Spec.Entered} {v : Open.Visit} {vs : List Open.Visit} (static : v.frame.readOnly = true) (rest : Inside xs vs) :
      Inside xs (v :: vs)
  | cons {x : Spec.Entered} {xs : List Spec.Entered} {v : Open.Visit} {vs : List Open.Visit} {ms : List String} (one : P.Records x v)
      (state : P.At asked (account v.frame.owner v.result.pending) (P.waiting ⟨x.result.state,ms⟩)) (rest : Inside xs vs) :
      Inside (x :: xs) (v :: vs)

/-- The same for a list of calls from outside. After each of them the storage has its state, and the contract waits for nobody. -/
inductive Package.Counts : List Spec.Call → List Open.Lasted → Prop
  | nil : Counts [] []
  | cons {c : Spec.Call} {v : Open.Visit} {vs : List Open.Visit} {cs : List Spec.Call} {g : List Open.Lasted} (one : P.Records c.toEntered v)
      (state : P.At asked (account v.frame.owner v.result.pending) (.idle c.result.state)) (inside : P.Inside asked c.inside vs)
      (rest : Counts cs g) : Counts (c :: cs) (.call v vs :: g)

/-- The constructor got these arguments from this creator and left this state. -/
inductive Package.Created (c : Spec.Ctx) (args : List Nat) (s : Spec.State) : Open.Deed → Prop
  | birth {C : Child} {o : Order} {k : State}
      (seen : c = ctx (o.entry (C.package.initcode C.init o)) (o.frame (C.package.initcode C.init o)))
      (sent : Abi.Decodes P.spec o.data args) (state : P.At asked (account o.me k) (.idle s)) : Created c args s (.birth C o (some (.created k)))
  | child {C : Child} {data : Bytes} {value : Nat} {v : Talk} (seen : c = v.birth value) (sent : Abi.Decodes P.spec data args)
      (state : P.At asked (account v.fresh v.after) (.idle s)) : Created c args s (.child C data value v)

/-- The life begins with the first of these deeds, and its calls are the others. -/
def Package.Tells (h : Spec.Life P.spec) (kept : List Open.Lasted) : Prop :=
  ∃ d g, kept = .made d :: g ∧ P.Created asked h.creator h.args h.first.state d ∧ P.Counts asked h.calls g

end

/-! ### One call -/

section
variable {P : Package} {me : Address} {now : Nat}

section
variable [Hash] {asked : List Bytes}

theorem Package.Inside.append {xs ys : List Spec.Entered} {g g' : List Open.Visit} (a : P.Inside asked xs g) (b : P.Inside asked ys g') :
    P.Inside asked (xs ++ ys) (g ++ g') := by
  induction a with
  | nil => exact b
  | view static _ ih => exact .view static ih
  | cons one state _ ih => exact .cons one state ih

/-- Nothing but static calls. -/
theorem Package.Inside.views : ∀ {g : List Open.Visit}, (∀ v ∈ g, v.frame.readOnly = true) → P.Inside asked [] g
  | [], _ => .nil
  | _ :: _, h => .view (h _ List.mem_cons_self) (views fun v m => h v (List.mem_cons_of_mem _ m))

end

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

/-- How a contract gets from one phase to another by what has lasted, within one block time. Before its creation there is none. -/
inductive Leads (P : Package) (asked : List Bytes) (me now : Nat) : Option Phase → List Lasted → Option Phase → Prop
  | nil (m : Option Phase) : Leads P asked me now m [] m
  | born {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome} {d : Deed} {g : List Lasted} {m : Option Phase}
      (real : Spec.Born P.spec me c args r) (time : c.time = now) (founds : P.Created asked c args r.state d) (rest : Leads P asked me now (some (.idle r.state)) g m) :
      Leads P asked me now none (.made d :: g) m
  | call {s : Spec.State} {c : Spec.Call} {v : Visit} {vs : List Visit} {g : List Lasted} {m : Option Phase} (real : c.ctx.Real) (self : c.ctx.self = me)
      (goes : Spec.Succeeds P.spec me c.ctx.time (P.spec.enter s c.ctx c.input) c.acts c.inside c.result) (time : c.ctx.time = now) (records : P.Records c.toEntered v) (state : P.At asked (account v.frame.owner v.result.pending) (.idle c.result.state))
      (inside : P.Inside asked c.inside vs) (rest : Leads P asked me now (some (.idle c.result.state)) g m) :
      Leads P asked me now (some (.idle s)) (.call v vs :: g) m
  /-- A call while the contract is waiting. -/
  | inner {w : Spec.Window} {x : Spec.Entered} {xs : List Spec.Entered} {v : Visit} {vs : List Visit} {g : List Lasted} {m : Option Phase}
      (real : x.ctx.Real) (self : x.ctx.self = me) (time : x.ctx.time = now)
      (goes : Spec.Succeeds P.spec me now (Spec.entry P.spec (some w.methods) w.state x.ctx x.input) x.acts xs x.result)
      (records : P.Records x v) (state : P.At asked (account v.frame.owner v.result.pending) (.busy (some {w with state := x.result.state})))
      (inside : P.Inside asked xs vs) (rest : Leads P asked me now (some (.busy (some {w with state := x.result.state}))) g m) :
      Leads P asked me now (some (.busy (some w))) (.call v vs :: g) m

section
variable {P : Package} {me now : Nat}

omit H in
theorem visits_append (g g' : List Lasted) : visits (g ++ g') = visits g ++ visits g' := by
  induction g with
  | nil => rfl
  | cons x g ih => cases x <;> simp [visits,ih]

omit H in
theorem tops_append (g g' : List Lasted) : tops (g ++ g') = tops g ++ tops g' := by
  induction g with
  | nil => rfl
  | cons x g ih => cases x <;> simp [tops,ih]

theorem Leads.trans {m n o : Option Phase} {g g' : List Lasted} (x : Leads P asked me now m g n) (y : Leads P asked me now n g' o) :
    Leads P asked me now m (g ++ g') o := by
  induction x with
  | nil => exact y
  | born real time founds _ ih => exact .born real time founds (ih y)
  | call real self goes time records state inside _ ih => exact .call real self goes time records state inside (ih y)
  | inner real self time goes records state inside _ ih => exact .inner real self time goes records state inside (ih y)

/-- The contract is not waiting for anybody, or there is none yet. -/
def Rest : Option Phase → Prop
  | some (.busy _) => False
  | _ => True

theorem Leads.rest {m n : Option Phase} {g : List Lasted} (x : Leads P asked me now m g n) : Rest m → Rest n := by
  induction x with
  | nil m => exact id
  | born _ _ _ _ ih => exact fun _ => ih trivial
  | call _ _ _ _ _ _ _ _ ih => exact fun _ => ih trivial
  | inner => exact fun h => h.elim

theorem Leads.run {m n : Option Phase} {g : List Lasted} (x : Leads P asked me now m g n) : (∀ v ∈ tops g, v.frame.sender.val ≠ me) →
    ∀ s, m = some (.idle s) → ∀ t, n = some (.idle t) → 
      ∃ cs, Spec.Run P.spec me s cs t ∧ P.Counts asked cs g ∧ ∀ c ∈ cs, c.ctx.time = now := by
  induction x with
  | nil m => intro _ s e t e'; cases e.symm.trans e'; exact ⟨[],.nil s,.nil,nofun⟩
  | born | inner => intro _ s e; cases e
  | call real self goes time records state inside _ ih =>
    intro strange s e t e'
    cases e
    obtain ⟨cs,run,counts,times⟩ := ih (fun v m => strange v (List.mem_cons_of_mem _ m)) _ rfl t e'
    exact ⟨_,.cons ⟨real,self,by have := strange _ List.mem_cons_self; rw [show _ = _ from records.ctx]; exact this,goes⟩ run,.cons records state inside counts,List.forall_mem_cons.mpr ⟨time,times⟩⟩

theorem Leads.stays {m n : Option Phase} {g : List Lasted} (x : Leads P asked me now m g n) : ∀ φ, m = .some φ → ∃ ψ, n = .some ψ := by
  induction x with
  | nil m => exact fun φ e => ⟨φ,e⟩
  | born => intro φ e; cases e
  | call _ _ _ _ _ _ _ _ ih | inner _ _ _ _ _ _ _ _ ih => exact fun _ _ => ih _ rfl

theorem Leads.none_ {g : List Lasted} (x : Leads P asked me now none g none) : g = [] := by
  cases x with
  | nil => rfl
  | born _ _ _ rest => obtain ⟨_,e⟩ := rest.stays _ rfl; cases e

/-- What has lasted over several transactions, whose block times never decrease. The first one is not before `now`. -/
inductive Ages (P : Package) (asked : List Bytes) (me : Nat) : Nat → Option Phase → List Lasted → Option Phase → Prop
  | nil (now : Nat) (m : Option Phase) : Ages P asked me now m [] m
  | next {now next : Nat} {m n o : Option Phase} {g g' : List Lasted} (later : now ≤ next) (lead : Leads P asked me next m g n)
      (strange : ∀ v ∈ tops g, v.frame.sender.val ≠ me) (rests : Rest n)
      (rest : Ages P asked me next n g' o) : Ages P asked me now m (g ++ g') o

omit H in
theorem _root_.Hence.Core.Package.Counts.append [Hash] {cs ds : List Spec.Call} {g g' : List Lasted} (a : P.Counts asked cs g) (b : P.Counts asked ds g') :
    P.Counts asked (cs ++ ds) (g ++ g') := by
  induction a with
  | nil => exact b
  | cons one state inside _ ih => exact .cons one state inside ih

omit H in
/-- Calls at one time, and then calls that are not earlier. -/
private theorem forward_append {born : Nat} {cs ds : List Spec.Call} (le : born ≤ now) (a : ∀ c ∈ cs, c.ctx.time = now) (b : Spec.Forward now ds) :
    Spec.Forward born (cs ++ ds) := by
  have ⟨first,rest⟩ := List.pairwise_cons.mp b
  refine List.pairwise_cons.mpr ⟨fun n m => ?_,?_⟩
  · rw [List.map_append,List.mem_append] at m
    rcases m with m | m
    · obtain ⟨c,k,rfl⟩ := List.mem_map.mp m; rw [a c k]; exact le
    · exact Nat.le_trans le (first n m)
  · rw [List.map_append,List.pairwise_append]
    refine ⟨?_,rest,fun n m k l => ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun x y _ => ?_) (List.pairwise_of_forall fun _ _ => trivial)
      obtain ⟨c,m,rfl⟩ := List.mem_map.mp x; obtain ⟨d,l,rfl⟩ := List.mem_map.mp y
      rw [a c m,a d l]; exact Nat.le_refl _
    · obtain ⟨c,i,rfl⟩ := List.mem_map.mp m; rw [a c i]; exact first k l

theorem Ages.run {m n : Option Phase} {g : List Lasted} (x : Ages P asked me now m g n) :
    ∀ s, m = some (.idle s) → ∀ t, n = some (.idle t) → ∃ cs, Spec.Run P.spec me s cs t ∧ P.Counts asked cs g ∧ Spec.Forward now cs := by
  induction x with
  | nil => intro s e t e'; cases e.symm.trans e'; exact ⟨[],.nil s,.nil,by simp [Spec.Forward]⟩
  | next later lead strange rests rest ih =>
    intro s e t e'
    subst e
    obtain ⟨ψ,rfl⟩ := lead.stays _ rfl
    cases ψ with
    | busy => exact rests.elim
    | idle u =>
      obtain ⟨cs,run,counts,times⟩ := lead.run strange _ rfl _ rfl
      obtain ⟨ds,run',counts',times'⟩ := ih _ rfl t e'
      exact ⟨_,run.append run',counts.append counts',forward_append later times times'⟩

theorem Ages.life {m n : Option Phase} {g : List Lasted} (x : Ages P asked me now m g n) : m = none → ∀ s, n = some (.idle s) →
    ∃ l : Spec.Life P.spec, l.me = me ∧ l.state = s ∧ P.Tells asked l g := by
  induction x with
  | nil => intro e s e'; cases e.symm.trans e'
  | @next _ _ _ n _ _ _ later lead strange rests rest ih =>
    intro e s e'
    subst e
    rcases n with _ | (u | w)
    · rw [lead.none_]; exact ih rfl s e'
    · cases lead with
      | born real time founds more =>
        obtain ⟨cs,run,counts,times⟩ := more.run strange _ rfl _ rfl
        obtain ⟨ds,run',counts',times'⟩ := rest.run _ rfl _ e'
        exact ⟨⟨me,_,_,_,real,cs ++ ds,s,run.append run',forward_append (Nat.le_of_eq time) times times'⟩,rfl,rfl,_,_,rfl,founds,counts.append counts'⟩
    · exact rests.elim

omit H in
/-- Without a lock everything is open during a call. The source names all methods, and `receive` if there is one, so what comes in
    is a call of something that it names. -/
theorem entry_all {ms : List String} (names : P.Names ms) (free : P.guard = none) {s : Spec.State} {c : Spec.Ctx}
    {i : Spec.Input} {acts : List Spec.Act} {xs : List Spec.Entered} {r : Spec.Outcome}
    (h : Spec.Succeeds P.spec me now (P.spec.enter s c i) acts xs r) : Spec.Succeeds P.spec me now (Spec.entry P.spec (some ms) s c i) acts xs r := by
  have named : (P.spec.found i).any (ms.contains ·.name) = true ∨ P.spec.enter s c i = .fail .empty := by
    cases i with
    | invalid => exact .inr rfl
    | plain =>
      cases f : P.spec.receive with
      | none => exact .inr (by unfold Spec.enter; simp only [f])
      | some m =>
        refine .inl ?_
        unfold Spec.found; dsimp only
        rw [f]; exact List.contains_iff_mem.mpr (names free m (List.mem_append_right _ (by rw [f]; exact List.mem_singleton_self m)))
    | method sig args =>
      cases f : P.spec.methods.find? (·.canonical == sig) with
      | none => exact .inr (by unfold Spec.enter; simp only [f])
      | some m =>
        refine .inl ?_
        unfold Spec.found; dsimp only
        rw [f]; exact List.contains_iff_mem.mpr (names free m (List.mem_append_left _ (List.mem_of_find?_eq_some f)))
  rcases named with open_ | bad
  · unfold Spec.entry Spec.reenter
    dsimp only
    rw [ite_eq_left open_]
    exact h
  · rw [bad] at h; exact nomatch h

/-- What others do in a window, as the specification says it, with a lock or without. The contract itself has asked for its own calls by `q`. -/
theorem Leads.window {q : Spec.Request} {m n : Option Phase} {g : List Lasted} (x : Leads P asked me now m g n) :
    (∀ v ∈ tops g, v.frame.sender.val = me → q.to = some me ∧ q.seen P.spec = Abi.input P.spec v.frame.data) →
    ∀ w : Spec.Window, P.Names w.methods → m = some (P.waiting w) →
      ∃ s xs, n = some (P.waiting {w with state := s}) ∧ Spec.Meanwhile P.spec me now q (some w.methods) w.state xs s ∧ P.Inside asked xs (visits g) := by
  induction x with
  | nil m => intro _ w _ e; exact ⟨w.state,[],e,.none _ _ _,.nil⟩
  | born => intro _ w _ e; cases e
  | call real self goes time records state inside _ ih =>
    rename_i c _ _ _ _ _
    intro mine w names e
    by_cases free : P.guard = none
    · rw [Package.waiting_none free] at e
      cases e
      obtain ⟨s,xs,e,moves,more⟩ := ih (fun v m => mine v (List.mem_cons_of_mem _ m)) ⟨c.result.state,w.methods⟩ names (by rw [Package.waiting_none free])
      exact ⟨s,_,e,.call _ _ real self time (fun own => by
        have := mine _ List.mem_cons_self (by rw [← own,show _ = _ from records.ctx]; rfl)
        rw [show _ = _ from records.input]; exact this) (entry_all names free (time ▸ goes)) moves,
        inside.append (.cons (ms := w.methods) records (by rw [Package.waiting_none free]; exact state) more)⟩
    · rw [Package.waiting_some free] at e; cases e
  | inner real self time goes records state inside _ ih =>
    rename_i v x _ _ _ _ _ _
    intro mine w names e
    by_cases free : P.guard = none
    · rw [Package.waiting_none free] at e; cases e
    · rw [Package.waiting_some free] at e
      cases e
      obtain ⟨s,xs,e,moves,more⟩ := ih (fun v m => mine v (List.mem_cons_of_mem _ m)) ⟨x.result.state,v.methods⟩ names (by rw [Package.waiting_some free])
      exact ⟨s,_,e,.call _ _ real self time (fun own => by
        have := mine _ List.mem_cons_self (by rw [← own,show _ = _ from records.ctx]; rfl)
        rw [show _ = _ from records.input]; exact this) goes moves,
        inside.append (.cons (ms := v.methods) records (by rw [Package.waiting_some free]; exact state) more)⟩

theorem Leads.closed {m n : Option Phase} {g : List Lasted} (x : Leads P asked me now m g n) (e : m = some (.busy none)) : g = [] := by
  cases x with
  | nil => rfl
  | born | call | inner => cases e

end

/-! ### What came in while a call was waiting -/

variable (asked a) in
/-- The calls `g` into the contract at `a` came in during the talk `v` of this contract with somebody. Before the first of them the
    contract is as it was before the payment of its own call. -/
def During (P : Package) (now : Nat) (v : Talk) (g : List Visit) : Prop :=
  match v.result with
  | .called t _ => step v.parent = .enter t ∧ (t.child.readOnly = true ∨ (P.library v).isSome = true → ∀ x ∈ g, x.frame.readOnly = true) ∧
      ∀ φ, P.At asked (prior a t.entry t.child) φ → φ.Worded P.spec →
        ∃ kept ψ, visits kept = g ∧ (∀ x ∈ tops kept, x.frame.owner = a ∧ (x.frame.sender = a → x.frame = t.child)) ∧ Leads P asked a.val now (some φ) kept (some ψ) ∧
          P.At asked (account a v.after) ψ ∧ ψ.Worded P.spec
  | _ => g = []

variable (asked a) in
/-- Each of these calls came in during one of the talks. -/
inductive Split (P : Package) (now : Nat) : List Talk → List Visit → Prop
  | nil : Split P now [] []
  | cons {v : Talk} {vs : List Talk} {g g' : List Visit} (one : During asked a P now v g) (rest : Split P now vs g') :
      Split P now (v :: vs) (g ++ g')

section
variable {P : Package} {now : Nat}

omit H in
/-- The frame of a request goes to the address that it names, and reads the bytes that it sends. -/
theorem _root_.Hence.Core.Package.sent_frame [Hash] (P : Package) {v : Talk} {t : Execution.Call} {b : Outcome} {q : Spec.Request}
    (act : step v.parent = .enter t) (called : v.result = .called t b) (sends : P.Sends v q) :
    q.to = some t.child.owner.val ∧ q.seen P.spec = Abi.input P.spec t.child.data := by
  cases q with
  | call to value sig args trust =>
    have ⟨owner,_,data⟩ := asked_frame act (k := if sig.view then .staticCall else .call value) sends (by split <;> nofun)
    rw [owner,data]; exact ⟨rfl,rfl⟩
  | send to value gas =>
    have ⟨owner,_,data⟩ := asked_frame act (k := .call value) sends.1 nofun
    rw [owner,data]; exact ⟨rfl,rfl⟩
  | create =>
    obtain ⟨_,_,makes⟩ := sends
    unfold Talk.makes at makes
    rw [called] at makes
    cases makes

/-- A library is asked statically, so only views can come in meanwhile. -/
theorem Split.foreign {vs : List Talk} {g : List Visit} (h : Split asked a P now vs g) :
    (P.foreign vs = [] → ∀ x ∈ g, x.frame.readOnly = true) ∧
    ∀ v rest, P.foreign vs = v :: rest → ∃ g₀ g₁ g₂ vs', g = g₀ ++ (g₁ ++ g₂) ∧ (∀ x ∈ g₀, x.frame.readOnly = true) ∧
      During asked a P now v g₁ ∧ rest = P.foreign vs' ∧ Split asked a P now vs' g₂ := by
  induction h with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ _ e => (nomatch e)⟩
  | @cons v vs g g' one more ih =>
    cases lib : P.library v with
    | none =>
      have e : P.foreign (v :: vs) = v :: P.foreign vs := by simp [Package.foreign,lib]
      rw [e]
      exact ⟨fun h => (nomatch h),fun _ _ e => by cases e; exact ⟨[],g,g',vs,rfl,fun _ m => (nomatch m),one,rfl,more⟩⟩
    | some L =>
      have e : P.foreign (v :: vs) = P.foreign vs := by simp [Package.foreign,lib]
      have views : ∀ x ∈ g, x.frame.readOnly = true := by
        unfold During at one
        split at one
        · exact one.2.1 (.inr (by rw [lib]; rfl))
        · rw [one]; exact fun _ m => nomatch m
      rw [e]
      refine ⟨fun none_ x m => (List.mem_append.mp m).elim (views x) (ih.1 none_ x),fun w rest e => ?_⟩
      obtain ⟨g₀,g₁,g₂,vs',rfl,old,during,rfl,split_⟩ := ih.2 w rest e
      exact ⟨g ++ g₀,g₁,g₂,vs',by simp,fun x m => (List.mem_append.mp m).elim (views x) (old x),during,rfl,split_⟩

/-- A call that succeeded, with all calls that came in meanwhile. -/
theorem _root_.Hence.Core.Package.Walk.succeeds (one : P.Determined) {φ : Phase} {f h : Spec.Flow} {ws : List Talk} {r : Spec.Outcome}
    (walk : P.Walk asked a now φ f ws h) (ends : h = .done r) : ∀ {vs : List Talk} {g : List Visit}, ws = P.foreign vs →
    Split asked a P now vs g → Traced P.spec f →
    ∃ acts xs, Spec.Succeeds P.spec a.val now f acts xs r ∧ P.Heard acts ws ∧ P.Inside asked xs g ∧ (P.spec.shut = false → Spec.Worded r.state) := by
  induction walk with
  | nil g =>
    subst ends
    intro vs g e split_ traced
    refine ⟨[],[],.done r,.nil,.views (split_.foreign.1 e.symm),fun shut => ?_⟩
    rcases traced with ⟨x,_⟩ | ⟨_,_,holds⟩
    · exact nomatch x.symm.trans shut
    · exact holds.2
  | skip refused _ ih =>
    intro vs g e split_ traced
    obtain ⟨g₀,g₁,g₂,vs',rfl,old,during,rfl,more⟩ := split_.foreign.2 _ _ e.symm
    obtain ⟨acts,xs,goes,heard,inside,words⟩ := ih ends rfl more traced
    have none_ : g₁ = [] := by
      unfold During at during
      rcases refused with e | ⟨_,_,e⟩ <;> · rw [e] at during; exact during
    subst none_
    exact ⟨acts,xs,goes,.skip refused heard,(Package.Inside.views old).append inside,words⟩
  | @shut q k v rest h s sends phase _ ih =>
    intro vs g e split_ traced
    obtain ⟨g₀,g₁,g₂,vs',rfl,old,during,rfl,more⟩ := split_.foreign.2 _ _ e.symm
    obtain ⟨acts,xs,goes,heard,inside,words⟩ := ih ends rfl more (by
      rcases traced with ⟨x,y⟩ | ⟨x,y,z⟩
      · exact .inl ⟨x,y.2 _ _⟩
      · exact .inr ⟨x,y,z _ _⟩)
    have views : P.Inside asked [] g₁ := by
      unfold During at during
      split at during
      · next t b called =>
        rcases phase t b called with closed | ⟨static,_⟩
        · obtain ⟨kept,_,rfl,_,lead,_⟩ := during.2.2 _ closed fun _ _ e => nomatch e
          rw [lead.closed rfl]; exact .nil
        · exact .views (during.2.1 (.inl static))
      · subst during; exact .nil
    exact ⟨_,xs,.shut s _ goes,.next sends rfl heard,(Package.Inside.views old).append (views.append inside),words⟩
  | @window q w k v rest h s sends names phase moves still back _ ih =>
    intro vs g e split_ traced
    obtain ⟨g₀,g₁,g₂,vs',rfl,old,during,rfl,more⟩ := split_.foreign.2 _ _ e.symm
    rcases traced with ⟨_,y⟩ | ⟨shut,small,holds⟩
    · exact nomatch y.1
    have after := moves.worded small holds.1
    obtain ⟨acts,xs,goes,heard,inside,words⟩ := ih ends rfl more (.inr ⟨shut,small,holds.2 _ _ after⟩)
    have ⟨ys,mean,came⟩ : ∃ ys, Spec.Meanwhile P.spec a.val now q (some w.methods) w.state ys s ∧ P.Inside asked ys g₁ := by
      by_cases called : ∃ t b, v.result = .called t b
      · obtain ⟨t,b,called⟩ := called
        unfold During at during
        rw [called] at during
        obtain ⟨act,_,during⟩ := during
        obtain ⟨kept,ψ,rfl,mine,lead,there,words⟩ := during _ (phase t b called) fun _ _ e => by cases (P.waiting_state w).symm.trans e; exact holds.1.2
        obtain ⟨s',ys,e,mean,came⟩ := lead.window (q := q) (fun x m own => by
          have ⟨owner,same⟩ := mine x m
          have same := same (Fin.eq_of_val_eq own)
          have ⟨to,seen⟩ := P.sent_frame act called sends
          rw [same] at owner ⊢
          exact ⟨owner ▸ to,seen⟩) w names rfl
        cases e
        have same : s' = s := Package.At.same one (w := {w with state := s'}) there back (words shut _ (P.waiting_state _)) after.2
        exact ⟨ys,same ▸ mean,came⟩
      · have none_ : g₁ = [] := by
          unfold During at during
          split at during
          · next t b e => exact absurd ⟨t,b,e⟩ called
          · exact during
        rw [still fun t b e => called ⟨t,b,e⟩,none_]
        exact ⟨[],.none _ _ _,.nil⟩
    exact ⟨_,_,.window _ mean goes,.next sends rfl heard,(Package.Inside.views old).append (came.append inside),words⟩

end

/-! ### One step of a history -/

variable (asked a C) in
/-- The contract `C` stands at the address `a` in this phase, at this block time, or nobody of ours does. `x` is its account in the world `j`.
    For a contract that is called it is the account before the payment. -/
def Here (now : Nat) (r : Ours) (j : State) (x : Account) (m : Option Phase) : Prop :=
  blockTime j = now ∧ match m with
    | none => ∀ D, (a,D) ∉ r
    | some φ => (a,C) ∈ r ∧ C.package.At asked x φ ∧ φ.Worded C.package.spec

variable (asked a C) in
/-- What has lasted leads the contract from one world to the other. Only a history in which nobody else gets the address is of interest. -/
def Goes (r : Ours) (j : State) (x : Account) (g : List Lasted) (s : Ours) (k : State) : Prop :=
  (∀ D, (a,D) ∈ s → D = C) → ∀ now m, Here asked a C now r j x m → ∃ n, Leads C.package asked a.val now m g n ∧ Here asked a C now s k (account a k) n

variable (asked a C) in
/-- What is already known about the deeds of a history. -/
structure Clear (l : List Deed) : Prop where
  exact : ∀ v, .visit v ∈ l → v.exact = true
  meets : ∀ d ∈ l, (∀ v, d = .visit v → v.frame.owner = a ∧ v.contract = C) → d.Meets asked ∧ d.Real

theorem Clear.left {l l' : List Deed} (h : Clear asked a C (l ++ l')) : Clear asked a C l :=
  ⟨fun v m => h.exact v (List.mem_append_left _ m),fun d m => h.meets d (List.mem_append_left _ m)⟩

theorem Clear.right {l l' : List Deed} (h : Clear asked a C (l ++ l')) : Clear asked a C l' :=
  ⟨fun v m => h.exact v (List.mem_append_right _ m),fun d m => h.meets d (List.mem_append_right _ m)⟩

/-- An account is as before, but it may have received ether. -/
def Alike (P : Package) (x y : Account) : Prop :=
  y.code = x.code ∧ y.storage = x.storage ∧ y.transient = x.transient ∧ (P.spec.owes ≠ none → x.balance ≤ y.balance)

omit H in
private theorem alike_same {P : Package} {x y : Account} (h : y = x) : Alike P x y := h ▸ ⟨rfl,rfl,rfl,fun _ => Nat.le_refl _⟩

omit H in
private theorem alike_credit {P : Package} {x y : Account} {v : Nat} (h : y = x.credit v) : Alike P x y := h ▸ ⟨rfl,rfl,rfl,fun _ => Nat.le_add_right _ v⟩

omit H in
private theorem alike_debit {P : Package} {x y : Account} {v : Nat} (h : x = y.debit v) : Alike P x y := h ▸ ⟨rfl,rfl,rfl,fun _ => Nat.sub_le _ v⟩

variable {r s : Ours} {j k : State} {x y : Account} {m : Option Phase} {now : Nat}

theorem Here.like (h : Here asked a C now r j x m) (time : blockTime k = blockTime j)
    (same : (a,C) ∈ r → C.package.Image x.code → Alike C.package x y) : Here asked a C now r k y m := by
  obtain ⟨at_time,h⟩ := h
  refine ⟨time.trans at_time,?_⟩
  cases m with
  | none => exact h
  | some φ =>
    have ⟨x,y,z,e⟩ := same h.1 h.2.1.code
    exact ⟨h.1,h.2.1.like x y z e,h.2.2⟩

theorem Goes.refl (alike : ∀ now m, Here asked a C now r j x m → Here asked a C now r k (account a k) m) : Goes asked a C r j x [] r k :=
  fun _ now m h => ⟨m,.nil m,alike now m h⟩

theorem Goes.back {g : List Lasted} {i : State} (alike : ∀ now m, Here asked a C now r j x m → Here asked a C now r k y m) (h : Goes asked a C r k y g s i) :
    Goes asked a C r j x g s i := fun one now m here => h one now m (alike now m here)

theorem Goes.on {g : List Lasted} {i : State} (h : Goes asked a C r j x g s i)
    (alike : ∀ now m, Here asked a C now s i (account a i) m → Here asked a C now s k (account a k) m) : Goes asked a C r j x g s k := fun one now m here => have ⟨n,lead,there⟩ := h one now m here; ⟨n,lead,alike now n there⟩

theorem Goes.trans {u : Ours} {i : State} {g g' : List Lasted} (h : Goes asked a C r j x g s k) (kept : ∀ x ∈ s, x ∈ u)
    (y : Goes asked a C s k (account a k) g' u i) : Goes asked a C r j x (g ++ g') u i := fun one now m here =>
  have ⟨_,lead,there⟩ := h (fun D h => one D (kept _ h)) now m here
  have ⟨_,lead',there'⟩ := y one now _ there
  ⟨_,lead.trans lead',there'⟩

/-- A new contract appears at the address `n`. -/
theorem Goes.add {n : Address} {D : Child} {d : Deed}
    (alike : ∀ now m, Here asked a C now r j x m → Here asked a C now r k (account a k) m)
    (free : ∀ now m, n = a → Here asked a C now r j x m → m = none)
    (makes : d.Creates a ↔ n = a)
    (born : n = a → D = C → ∃ c args o, Spec.Born C.package.spec a.val c args o ∧ c.time = blockTime k ∧ C.package.Created asked c args o.state d ∧ C.package.At asked (account a k) (.idle o.state))
    (traced : C.package.spec.traced = true) : Goes asked a C r j x (d.created a) ((n,D) :: r) k := by
  intro one now m h
  have there := alike now m h
  by_cases here : n = a
  · have same : D = C := one D (here ▸ List.mem_cons_self)
    cases free now m here h
    obtain ⟨c,args,o,real,time,founds,at_⟩ := born here same
    rw [show d.created a = [.made d] from ite_eq_left (makes.mpr here)]
    exact ⟨some (.idle o.state),.born real (time.trans there.1) founds (.nil _),there.1,by rw [← here,← same]; exact List.mem_cons_self,at_,
      fun shut _ e => by cases e; exact real.worded traced shut⟩
  · rw [show d.created a = [] from ite_eq_right fun x => here (makes.mp x)]
    refine ⟨m,.nil m,there.1,?_⟩
    have there := there.2
    cases m with
    | none =>
      intro E mem
      rcases List.mem_cons.mp mem with e | mem
      · cases e; exact here rfl
      · exact there E mem
    | some s => exact ⟨List.mem_cons_of_mem _ there.1,there.2⟩

/-! ### Static calls -/

private def Views (g : List Lasted) : Prop := ∀ v ∈ visits g, v.frame.readOnly = true

omit H in
private theorem Views.append {g g' : List Lasted} (x : Views g) (y : Views g') : Views (g ++ g') := fun v m => by
  rw [visits_append] at m; exact (List.mem_append.mp m).elim (x v) (y v)

omit H in
private theorem Views.nil : Views [] := fun _ m => nomatch m

omit H in
private theorem Views.created (d : Deed) : Views (d.created a) := by
  unfold Deed.created; split <;> exact fun _ m => nomatch m

omit H in
private theorem visits_created (d : Deed) : visits (d.created a) = [] := by unfold Deed.created; split <;> rfl

omit H in
private theorem tops_created (d : Deed) : tops (d.created a) = [] := by unfold Deed.created; split <;> rfl

omit H in
/-- Code calls with its own address, so a call to somebody else says who has made it. -/
private theorem sender_enter [Hash] {p : Process} {t : Execution.Call} (act : step p = .enter t) (ne : t.child.owner ≠ p.env.owner) :
    t.child.sender = p.env.owner := by
  have go := (begin_entered (entered_step act)).1
  unfold dial at go
  dsimp only at go
  split at go <;> try contradiction
  simp only [invoke] at go
  split at go <;> try contradiction
  split at go <;> try contradiction
  next child routed =>
  split at go <;> try contradiction
  cases go
  dsimp only at ne ⊢
  unfold Frame.child at routed
  split at routed
  · split at routed <;> cases routed; rfl
  · cases routed; rfl
  · cases routed; exact absurd rfl ne

/-- `f` is the only call among these that the contract can have made itself. -/
private def By (a : Address) (f : Frame) (g : List Lasted) : Prop := ∀ v ∈ tops g, v.frame.owner = a ∧ (v.frame.sender = a → v.frame = f)
private def Strange (a : Address) (g : List Lasted) : Prop := ∀ v ∈ tops g, v.frame.owner = a ∧ v.frame.sender ≠ a

omit H in
private theorem tops_none {Q : Visit → Prop} : ∀ v ∈ tops [], Q v := fun _ m => (List.not_mem_nil m).elim

omit H in
/-- A call that comes from somebody else with the address `a` would be `f`, and `f` does not come from there. -/
private theorem By.strange {f : Frame} {g : List Lasted} (x : By a f g) (no : f.owner = a → f.sender ≠ a) : Strange a g := fun v m =>
  ⟨(x v m).1,fun own => by
    have same := (x v m).2 own
    have owner := (x v m).1
    rw [same] at own owner
    exact no owner own⟩

omit H in
private theorem Strange.by {f : Frame} {g : List Lasted} (x : Strange a g) : By a f g := fun v m => ⟨(x v m).1,fun e => absurd e (x v m).2⟩

omit H in
private theorem Strange.append {g g' : List Lasted} (x : Strange a g) (y : Strange a g') : Strange a (g ++ g') := fun v m => by
  rw [tops_append] at m; exact (List.mem_append.mp m).elim (x v) (y v)

omit H in
private theorem Strange.created (d : Deed) : Strange a (d.created a) := fun v m => by rw [tops_created] at m; cases m

/-- Who makes the calls that last: during a call of somebody else nobody has the address `a`, since `Keeps` asks for this at `enter`. -/
private theorem callers {static : Bool} {l : List Deed} {w v : Chain} : (∀ {steps : Steps cs asked static w l v} {g : List Lasted}, steps.Keeps a g → Strange a g) ∧
    ∀ {j : State} {f : Frame} {b : Outcome} {call : Called cs asked r j f l b s} {g : List Lasted}, call.Keeps a g → By a f g := by
  have next {p q : Process} {g : List Lasted} (act : LocalCreate.step p = .next q) (ih : q.env.owner ≠ a → Strange a g) (ne : p.env.owner ≠ a) : Strange a g :=
    ih (by rw [(top_stays act).1]; exact ne)
  have call {r : Ours} {p : Process} {t : Execution.Call} {b : Outcome} {g g' : List Lasted} (act : LocalCreate.step p = .enter t) (ihc : By a t.child g)
      (ihr : (resume t b).env.owner ≠ a → Strange a g') (ne : p.env.owner ≠ a) : Strange a (g ++ g') :=
    have go := top_enter act
    .append (ihc.strange fun owner own => ne ((sender_enter go fun e => ne (e.symm.trans owner)).symm.trans own)) (ihr (by rw [(enter_stays (b := b) go).1]; exact ne))
  have ours {D : Child} {j : State} {r : Ours} {f : Frame} {vs : List Talk} {x : Bool} {b : Outcome} {g : List Lasted}
      (ih : (start j f).env.owner ≠ a → Strange a g) : By a f (lasts b (Visit.outer a ⟨D,j,r,f,vs,x,b⟩ g)) := by
    unfold lasts Visit.outer
    split
    · split
      next own => intro v m; cases List.mem_singleton.mp m; exact ⟨own,fun _ => rfl⟩
      next other => exact (ih other).by
    · exact tops_none
  have others {f : Frame} {b : Outcome} {g : List Lasted} (ih : Strange a g) : By a f (lasts b g) := by
    unfold lasts
    split
    · exact ih.by
    · exact tops_none
  have enter {static : Bool} {w : Chain} {D : Child} {f : Frame} {k : State} {g g' : List Lasted} (step : Enters static w D f k) (stranger : Stranger w f.sender)
      (ihc : By a f g) (ihr : Strange a g') : Strange a (g ++ g') :=
    .append (ihc.strange fun owner own => absurd (show (f.sender,D) ∈ w.ours by rw [own.trans owner.symm]; exact step.ours) (stranger D)) ihr
  constructor
  · intro steps g h
    exact Steps.Keeps.rec (cs := cs) (asked := asked) (a := a) (motive_1 := fun {_ _ p _ _ _ _ _} _ g _ => p.env.owner ≠ a → Strange a g)
      (motive_2 := fun {_ _ f _ _ _} _ g _ => By a f g) (motive_3 := fun {_ _ _ _} _ g _ => Strange a g)
      (fun _ _ => tops_none) (fun _ _ _ => tops_none) (fun act _ _ _ ih => next act ih) (fun _ act _ _ _ ih ne => .append (.created _) (next act ih ne))
      (fun {_ r _ _ _ _ _ _ _ _ _ _ _ _} act _ _ _ _ ihc ihr => call (r := r) act ihc ihr) (fun _ _ _ _ ih => ours ih) (fun _ _ _ _ _ _ ih => others ih)
      (fun _ => tops_none) (fun _ _ _ ih => ih) (fun step _ _ stranger _ _ ihc ihr => enter step stranger ihc ihr) (fun _ _ _ _ ih => .append (.created _) ih)
      (fun _ _ _ ih => ih) h
  · intro j f b c g h
    exact Called.Keeps.rec (cs := cs) (asked := asked) (a := a) (motive_1 := fun {_ _ p _ _ _ _ _} _ g _ => p.env.owner ≠ a → Strange a g)
      (motive_2 := fun {_ _ f _ _ _} _ g _ => By a f g) (motive_3 := fun {_ _ _ _} _ g _ => Strange a g)
      (fun _ _ => tops_none) (fun _ _ _ => tops_none) (fun act _ _ _ ih => next act ih) (fun _ act _ _ _ ih ne => .append (.created _) (next act ih ne))
      (fun {_ r _ _ _ _ _ _ _ _ _ _ _ _} act _ _ _ _ ihc ihr => call (r := r) act ihc ihr) (fun _ _ _ _ ih => ours ih) (fun _ _ _ _ _ _ ih => others ih)
      (fun _ => tops_none) (fun _ _ _ ih => ih) (fun step _ _ stranger _ _ ihc ihr => enter step stranger ihc ihr) (fun _ _ _ _ ih => .append (.created _) ih)
      (fun _ _ _ ih => ih) h

/-- Nobody but the frame `f` itself can have called the contract at `a` with this address. -/
theorem Called.Keeps.callers {j : State} {f : Frame} {l : List Deed} {b : Outcome} {call : Called cs asked r j f l b s} {g : List Lasted}
    (h : call.Keeps a g) : ∀ v ∈ tops g, v.frame.owner = a ∧ (v.frame.sender = a → v.frame = f) :=
  (Open.callers (static := false) (w := ⟨j,[]⟩) (v := ⟨j,[]⟩)).2 h

/-- In one transaction nobody calls the contract at `a` with this address, unless it does so itself during a call. -/
theorem Steps.Keeps.strange {static : Bool} {l : List Deed} {w v : Chain} {steps : Steps cs asked static w l v} {g : List Lasted}
    (h : steps.Keeps a g) : ∀ x ∈ tops g, x.frame.sender ≠ a := fun x m => ((Open.callers (r := []) (s := [])).1 h x m).2

/-- Whoever is called during a static call is called statically. -/
theorem Called.Keeps.static {j : State} {f : Frame} {l : List Deed} {b : Outcome} {call : Called cs asked r j f l b s} {g : List Lasted}
    (h : call.Keeps a g) (ro : f.readOnly = true) : ∀ v ∈ visits g, v.frame.readOnly = true := by
  revert ro
  refine Called.Keeps.rec (cs := cs) (asked := asked) (a := a)
    (motive_1 := fun {_ _ p _ _ _ _ _} _ g _ => p.env.readOnly = true → Views g)
    (motive_2 := fun {_ _ f _ _ _} _ g _ => f.readOnly = true → Views g)
    (motive_3 := fun {static _ _ _} _ g _ => static = true → Views g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun _ _ => .nil
  · exact fun _ _ _ => .nil
  · exact fun act _ _ _ ih ro => ih (still_next ro act).1
  · exact fun _ act _ _ _ ih ro => .append (.created _) (ih (still_next ro act).1)
  · exact fun act _ _ _ _ ihc ihr ro => have go := still_enter ro (top_enter act); .append (ihc go.1) (ihr go.2.2.1)
  · intro r s j f l vs x b D g mem code run during ih ro
    have inner := ih ro
    unfold lasts Visit.outer
    split
    · split
      · intro v m
        simp only [visits,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with m | rfl
        · exact inner v m
        · exact ro
      · exact inner
    · exact .nil
  · intro r j l w b g f out steps post gas size during ih ro
    unfold lasts
    split
    · exact ih ro
    · exact .nil
  · exact fun _ _ => .nil
  · exact fun _ _ _ ih ro => ih ro
  · exact fun step _ _ _ _ _ ihc ihr ro => .append (ihc (step.static ro).1) (ihr ro)
  · exact fun _ _ _ _ ih ro => .append (.created _) (ih ro)
  · exact fun _ _ _ ih ro => ih ro

/-! ### The induction -/

/-- One of our contracts that is not at the address `a`, or that is. -/
private def Owns (asked : List Bytes) (a : Address) (C : Child) (i : State) (r : Ours) (p : Process) (l : List Deed) (vs : List Talk) (x : Bool)
    (o : Outcome) (s : Ours) (g : List Lasted) : Prop :=
  x = true → Clear asked a C l → (blockTime i = blockTime p.journal → blockTime o.pending = blockTime p.journal) ∧
    (o.exit.success = true → (∀ x ∈ r, x ∈ s) ∧ (p.env.owner ≠ a → Goes asked a C r p.journal (account a p.journal) g s o.pending) ∧
      (p.env.owner = a → (∀ D, (a,D) ∈ s → D = C) → (a,C) ∈ r → Split asked a C.package (blockTime p.journal) vs (visits g)))

private def Calls (asked : List Bytes) (a : Address) (C : Child) (r : Ours) (j : State) (f : Frame) (l : List Deed) (o : Outcome) (s : Ours)
    (g : List Lasted) : Prop :=
  Clear asked a C l → blockTime o.pending = blockTime j ∧
    (o.exit.success = true → (∀ x ∈ r, x ∈ s) ∧ Goes asked a C r j (prior a j f) g s o.pending) ∧ (¬ o.exit.success = true → g = [])

private def Others (asked : List Bytes) (a : Address) (C : Child) (w : Chain) (l : List Deed) (v : Chain) (g : List Lasted) : Prop :=
  Clear asked a C l → blockTime v.state = blockTime w.state ∧ (∀ x ∈ w.ours, x ∈ v.ours) ∧ Goes asked a C w.ours w.state (account a w.state) g v.ours v.state

/-- One visit of the contract itself. -/
private theorem visited (one_ : C.package.Determined)
    (traced : C.package.spec.traced = true) {f : Frame} {l : List Deed} {vs : List Talk}
    {o : Outcome} {g : List Visit} (clear : Clear asked a C l)
    (there : .visit ⟨C,j,r,f,vs,true,o⟩ ∈ l) (owner : f.owner = a) (mem : (f.owner,C) ∈ r) (worked : o.exit.success = true)
    (kept : ∀ x ∈ r, x ∈ s) (time : blockTime o.pending = blockTime j)
    (split_ : (∀ D, (a,D) ∈ s → D = C) → Split asked a C.package (blockTime j) vs g) :
    Goes asked a C r j (prior a j f) [.call ⟨C,j,r,f,vs,true,o⟩ g] s o.pending := by
  subst owner
  intro one now m here
  have ⟨⟨_,_,acts,_⟩,real⟩ := clear.meets _ there fun v e => by cases e; exact ⟨rfl,rfl⟩
  have real : Genuine f.owner (blockTime j) (ctx j f) := real
  obtain ⟨at_time,here⟩ := here
  subst at_time
  cases m with
  | none => exact absurd mem (here C)
  | some φ =>
    obtain ⟨_,at_,words⟩ := here
    obtain ⟨ψ,act,after⟩ := acts _ at_
    cases act with
    | short _ exit | static _ _ exit | unhelped _ _ exit => rw [show o.exit = _ from exit] at worked; cases worked
    | failed _ _ _ _ _ exit => rw [show o.exit = _ from exit,Abi.exit_fails] at worked; cases worked
    | done q walk exit threads =>
      obtain ⟨acts,xs,goes,heard,inside,small⟩ := walk.succeeds one_ rfl rfl (split_ one) (Package.flow_traced traced at_.valid words real.real _)
      have ends (ψ : Phase) (e : φ.put q.state = ψ) (state : ψ.state? = some q.state) :
          Here asked f.owner C (blockTime j) s o.pending (account f.owner o.pending) (some (φ.put q.state)) :=
        ⟨time,kept _ mem,after,fun shut _ e' => by rw [e,state] at e'; cases e'; exact small shut⟩
      rcases φ with t | (_ | w)
      · exact ⟨_,.call (c := ⟨⟨ctx j f,Abi.input C.package.spec f.data,acts,q⟩,xs⟩) real.real real.self (real.time ▸ goes) real.time ⟨rfl,rfl,heard,exit,threads⟩ after inside
          (.nil _),
          ends _ rfl rfl⟩
      · exact nomatch goes
      · exact ⟨_,.inner (x := ⟨ctx j f,Abi.input C.package.spec f.data,acts,q⟩) real.real real.self real.time goes ⟨rfl,rfl,heard,exit,threads⟩ after
          inside (.nil _),ends _ rfl rfl⟩

private theorem owner_next {p q : Process} (h : LocalCreate.step p = .next q) (ne : p.env.owner ≠ a) : q.env.owner ≠ a := by
  rw [(top_stays h).1]; exact ne

/-- Another frame of ours does one instruction. -/
private theorem here_next (solid : C.package.runtime ≠ []) {p q : Process} (h : LocalCreate.step p = .next q) (ne : p.env.owner ≠ a)
    (now : Nat) (m : Option Phase) (here : Here asked a C now r p.journal (account a p.journal) m) :
    Here asked a C now r q.journal (account a q.journal) m :=
  here.like (top_time h) fun _ code => alike_same (top_foreign ne (code.solid solid) h).1

omit H in
/-- If the call of a contract fails, it has its payment again. -/
private theorem entry_alike {P : Package} {t : Execution.Call} (own : t.suspended.env.owner = a) :
    Alike P (prior a t.entry t.child) (account a t.suspended.journal) := by
  subst own
  unfold prior Alike
  simp only [Sound.Account.debit,account,Ticket.entry,Ledger.transfer]
  split
  · exact ⟨rfl,rfl,rfl,fun _ => Nat.sub_le _ _⟩
  · next pays =>
    refine ⟨rfl,rfl,rfl,fun _ => Nat.le_trans (Nat.sub_le _ _) ?_⟩
    dsimp only
    rw [ite_eq_left rfl]
    exact Nat.sub_le _ _

omit H in
private theorem asked_static [Hash] {p : Process} {t : Execution.Call} {e : Event} {to : Nat} {bs : Bytes}
    (act : step p = .enter t) (asks : (Talk.mk p e).asks = some (.staticCall,to,bs)) : t.child.readOnly = true := by
  have go := (begin_entered (entered_step act)).1
  unfold Talk.asks image at asks
  unfold dial at go
  dsimp only at asks go
  split at go <;> try contradiction
  next msg parsed =>
  rw [parsed] at asks
  dsimp only at asks
  cases msg with | mk kind =>
  cases asks
  simp only [invoke] at go
  split at go <;> try contradiction
  split at go <;> try contradiction
  next child routed =>
  split at go <;> try contradiction
  cases go
  cases routed
  rfl

private theorem library_static {P : Package} {p : Process} {t : Execution.Call} {b : Outcome} (h : step p = .enter t)
    (library : (P.library ⟨p,.called t b⟩).isSome = true) : t.child.readOnly = true := by
  unfold Package.library at library
  split at library
  · next asks => exact asked_static h asks
  · cases library

/-- Nothing comes in during an instruction that calls nobody. -/
private theorem Split.note {P : Package} {p q : Process} {vs : List Talk} {g : List Visit} (h : Split asked a P now vs g) :
    Split asked a P now (note p q ++ vs) g := by
  unfold Open.note
  split
  · exact .cons (g := []) rfl h
  · split
    · exact .cons (g := []) rfl h
    · exact .cons (g := []) rfl h
    · exact h

theorem Steps.goes (cert : Certificate cs) (known : C ∈ cs) (traced : C.package.traced = true) {static : Bool} {l : List Deed} {w v : Chain}
    {steps : Steps cs asked static w l v} {g : List Lasted} (h : steps.Keeps a g) (clear : Clear asked a C l) :
    blockTime v.state = blockTime w.state ∧ (∀ x ∈ w.ours, x ∈ v.ours) ∧ Goes asked a C w.ours w.state (account a w.state) g v.ours v.state := by
  have solid := cert.code C known
  revert clear
  refine Steps.Keeps.rec (cs := cs) (asked := asked) (a := a)
    (motive_1 := fun {i r p l vs x b s} _ g _ => Owns asked a C i r p l vs x b s g)
    (motive_2 := fun {r j f l b s} _ g _ => Calls asked a C r j f l b s g)
    (motive_3 := fun {_ w l v} _ g _ => Others asked a C w l v g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- our code ends
    intro i r p e left act _ _
    refine ⟨fun time => ?_,fun ok => ⟨fun _ m => m,fun _ => .refl fun _ m here => ?_,fun _ _ _ => .nil⟩⟩
    · unfold close; dsimp only; split
      · rfl
      · exact time
    · rw [show (close i p e left).pending = p.journal from ite_eq_left ok]
      exact here
  · exact fun _ _ no => nomatch no
  · intro i r s p q l vs x b g act asks rest after ih sure clear
    obtain ⟨time,ih⟩ := ih sure clear
    have same := top_time act
    refine ⟨fun e => (time (e.trans same.symm)).trans same,fun ok => ?_⟩
    obtain ⟨kept,goes,split_⟩ := ih ok
    refine ⟨kept,fun ne => .back (here_next solid act ne) (goes (owner_next act ne)),fun own one mem => ?_⟩
    exact .note (same ▸ split_ ((top_stays act).1.trans own) one mem)
  · -- our code creates a contract of the family
    intro i r s p q l vs x b D data value g ours act asks rest after ih sure clear
    obtain ⟨time,ih⟩ := ih sure (Clear.right (l := [_]) clear)
    have same_time := top_time act
    refine ⟨fun e => (time (e.trans same_time.symm)).trans same_time,fun ok => ?_⟩
    obtain ⟨kept,goes,split_⟩ := ih ok
    have old : ∀ x ∈ r, x ∈ (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,D) :: r) := by
      intro x m
      split
      · exact m
      · exact List.mem_cons_of_mem _ m
    refine ⟨fun x m => kept x (old x m),fun ne => .trans ?_ kept (goes (owner_next act ne)),fun own one mem => ?_⟩
    · by_cases failed : (raised p q).Fails
      · rw [ite_eq_left failed]
        have none_ : (Deed.child D data value ⟨p,.created q⟩).created a = [] := ite_eq_right fun x => x.2 failed
        rw [none_]
        exact .refl (here_next solid act ne)
      · rw [ite_eq_right failed]
        refine .add (here_next solid act ne) (fun _ m same here => ?_) ⟨And.left,fun e => ⟨e,failed⟩⟩ (fun same own => ?_) (Package.traced_spec traced)
        · subst same
          cases m with
          | none => rfl
          | some t => exact absurd (raised_empty ours.creates act failed) (here.2.2.1.code.solid solid)
        · subst own same
          have ⟨⟨raises,_⟩,real⟩ := clear.meets _ List.mem_cons_self fun v e => by cases e
          have real := real failed ne
          have same : (Talk.mk p (.created q)).reply (.create "" [] [] 0) = raised p q := rfl
          rw [same] at raises
          revert raises failed
          generalize raised p q = answer
          intro failed raises
          cases raises with
          | barred | short | failed => exact absurd trivial failed
          | done o flow ready =>
            have ⟨args,decodes,flow⟩ := Abi.create_done flow
            exact ⟨_,args,o,.of real decodes.2.2.2 flow,real.time.trans same_time.symm,.child rfl decodes ready,ready⟩
    · rw [visits_append,visits_created,List.nil_append]
      exact .note (same_time ▸ split_ ((top_stays act).1.trans own) one (old _ mem))
  · -- our code calls somebody
    intro i r r' s p t b o l l' vs x g g' act child rest during after ihc ihr sure clear
    have ⟨inner_time,good,bad⟩ := ihc clear.left
    obtain ⟨time,ihr⟩ := ihr sure clear.right
    have go := top_enter act
    have back := resume_time go inner_time
    refine ⟨fun e => (time (e.trans back.symm)).trans back,fun ok => ?_⟩
    obtain ⟨kept,goes,split_⟩ := ihr ok
    have owner := (enter_stays (b := b) go).1
    have views : t.child.readOnly = true ∨ (C.package.library ⟨p,.called t b⟩).isSome = true → ∀ x ∈ visits g, x.frame.readOnly = true :=
      fun h => during.static (h.elim id (library_static go))
    by_cases fine : b.exit.success = true
    · obtain ⟨old,first⟩ := good fine
      have now : (settle ⟨t.entry,r⟩ r' b).ours = r' := by unfold settle; rw [ite_eq_left fine]
      rw [now] at kept goes split_
      refine ⟨fun x m => kept x (old x m),fun ne => .trans (.on (.back (fun _ m here => ?_) first) fun _ m here => ?_) kept
        (goes (by rw [owner]; exact ne)),fun own one mem => ?_⟩
      · exact here.like (enter_time go).1 fun _ _ => alike_same (enter_prior ne go)
      · exact here.like (back.trans ((enter_time go).1.symm.trans inner_time.symm)) fun _ _ => alike_same (account_resume.trans (ite_eq_left fine))
      · rw [visits_append]
        refine .cons ⟨go,views,fun φ at_ words => ?_⟩ (back ▸ split_ (owner.trans own) one (old _ mem))
        obtain ⟨n,lead,_,there⟩ := first (fun D m => one D (kept _ m)) _ (some φ) ⟨(enter_time go).1,mem,at_,words⟩
        obtain ⟨ψ,rfl⟩ := lead.stays _ rfl
        have ⟨x,y,z,e⟩ : Alike C.package _ _ := alike_same (account_resume.trans (ite_eq_left fine) : account a (resume t b).journal = account a b.pending)
        exact ⟨g,ψ,rfl,during.callers,lead,there.2.1.like x y z e,there.2.2⟩
    · have now : (settle ⟨t.entry,r⟩ r' b).ours = r := by unfold settle; rw [ite_eq_right fine]
      rw [now] at kept goes split_
      cases bad fine
      refine ⟨kept,fun ne => .trans (.refl fun _ m here => ?_) kept (goes (by rw [owner]; exact ne)),fun own one mem => ?_⟩
      · obtain ⟨_,_,same,_⟩ := foreign_enter ne go
        exact here.like back fun _ _ => alike_same ((account_resume.trans (ite_eq_right fine)).trans same)
      · refine .cons (g := []) ⟨go,views,fun φ at_ words => ?_⟩ (back ▸ split_ (owner.trans own) one mem)
        have ⟨x,y,z,e⟩ := entry_alike (P := C.package) (a := a) (t := t) ((entered (entered_step go)).owner.trans own)
        have at_ := at_.like x y z e
        exact ⟨[],φ,rfl,tops_none,.nil _,by
          rw [show account a (Talk.after ⟨p,.called t b⟩) = _ from account_resume.trans (ite_eq_right fine)]; exact at_,words⟩
  · -- one of ours is called
    intro r s j f l vs x b D g mem code run during ih clear
    have there : Deed.visit ⟨D,j,r,f,vs,x,b⟩ ∈ l ++ [.visit ⟨D,j,r,f,vs,x,b⟩] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have sure : x = true := clear.exact _ there
    subst sure
    obtain ⟨time,ih⟩ := ih rfl clear.left
    have time : blockTime b.pending = blockTime j := time rfl
    refine ⟨time,fun ok => ?_,fun no => ite_eq_right no⟩
    obtain ⟨kept,goes,split_⟩ := ih ok
    refine ⟨kept,?_⟩
    rw [show lasts b (Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g) = Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g from ite_eq_left ok]
    by_cases own : f.owner = a
    · rw [show Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g = [.call ⟨D,j,r,f,vs,true,b⟩ (visits g)] from ite_eq_left own]
      intro one
      have same : D = C := one D (own ▸ kept _ mem)
      subst same
      exact visited (cert.determined D known) (Package.traced_spec traced) clear there own mem ok kept time (fun one => split_ own one (own ▸ mem)) one
    · rw [show Visit.outer a ⟨D,j,r,f,vs,true,b⟩ g = g from ite_eq_right own]
      rw [prior_foreign own]
      exact goes own
  · -- others are called
    intro r j l w b g f out steps post gas size during ih clear
    obtain ⟨time,kept,goes⟩ := ih clear
    refine ⟨?_,fun ok => ?_,fun no => ite_eq_right no⟩
    · rw [post]; split
      · exact time
      · rfl
    rw [show lasts b g = g from ite_eq_left ok,post,ite_eq_left ok]
    exact ⟨kept,.back (fun _ m here => here.like rfl fun _ _ => alike_debit rfl) goes⟩
  · exact fun w _ => ⟨rfl,fun _ m => m,.refl fun _ _ here => here⟩
  · intro static l k g w v step rest after ih clear
    obtain ⟨time,kept,goes⟩ := ih clear
    refine ⟨time.trans step.time,kept,.back (fun _ m here => here.like step.time fun mem _ => ?_) goes⟩
    obtain ⟨_,e,_⟩ := step.kept a C mem
    exact alike_credit e
  · -- others call one of ours
    intro static k D f l l' b s g g' w v step call rest _ during after ihc ihr clear
    have ⟨inner_time,good,bad⟩ := ihc clear.left
    obtain ⟨time,kept,goes⟩ := ihr clear.right
    by_cases fine : b.exit.success = true
    · obtain ⟨old,first⟩ := good fine
      have now : settle w s b = ⟨b.pending,s⟩ := ite_eq_left fine
      rw [now] at kept goes time
      exact ⟨time.trans (inner_time.trans step.time),fun x m => kept x (old x m),
        .trans (.back (fun _ m here => here.like step.time fun mem _ => alike_same (step.prior mem)) first) kept goes⟩
    · have now : settle w s b = w := ite_eq_right fine
      rw [now] at kept goes time
      rw [bad fine]
      exact ⟨time,kept,goes⟩
  · -- others create one of ours
    intro static l g w v D o step asks rest after ih clear
    obtain ⟨time,kept,goes⟩ := ih (Clear.right (l := [_]) clear)
    have ⟨meets,real⟩ := clear.meets _ List.mem_cons_self fun v e => by cases e
    have drift (now m) (here : Here asked a C now w.ours w.state (account a w.state) m) :
        Here asked a C now w.ours o.world (account a o.world) m := here.like step.drift.time fun mem _ => by
      obtain ⟨_,e,_⟩ := step.drift.kept a C mem
      exact alike_credit e
    have real : Genuine o.me (blockTime o.world) (ctx (o.entry (D.package.initcode D.init o)) (o.frame (D.package.initcode D.init o))) := real
    revert meets time kept goes
    generalize made : birth o (D.package.initcode D.init o) = b
    intro time kept goes ⟨b',same,begins,_⟩
    subst same
    cases begins with
    | invalid | long | short | failed =>
      refine ⟨time.trans step.drift.time,kept,.trans ?_ kept goes⟩
      rw [show Deed.created a (.birth D o _) = [] from ite_eq_right fun ⟨_,_,e⟩ => nomatch e]
      exact .refl drift
    | done k q flow logs ready =>
      have ⟨others,_,_,later,_⟩ := birth_world (cert.alone D step.known) step.lawful made
      refine ⟨time.trans (later.trans step.drift.time),fun x m => kept x (List.mem_cons_of_mem _ m),
        .trans (.add (fun _ m here => ?_) (fun _ m same here => ?_) ⟨And.left,fun e => ⟨e,_,rfl⟩⟩ (fun same own => ?_) (Package.traced_spec traced)) kept goes⟩
      · by_cases same : a = o.me
        · cases m with
          | none => exact ⟨later.trans (drift _ _ here).1,here.2⟩
          | some t => exact absurd (same ▸ step.lawful.code) ((drift _ _ here).2.2.1.code.solid solid)
        · exact (drift _ m here).like later fun mem _ => have ⟨x,y,z,e⟩ := others a same
          ⟨x,y,z,fun owes => Nat.le_of_eq (e fun src => step.payer C (src ▸ mem) ((cert.creation C known).counts owes)).symm⟩
      · subst same
        cases m with
        | none => rfl
        | some t => exact absurd step.lawful.code ((drift _ _ here).2.2.1.code.solid solid)
      · subst own same
        have ⟨args,decodes,flow⟩ := Abi.create_done flow
        exact ⟨_,args,q,.of real decodes.2.2.2 flow,real.time.trans later.symm,.birth rfl decodes ready,ready⟩
  · exact fun _ _ _ ih clear => ih clear.right

/-- Between two transactions the block time can grow, and the contract rests. -/
theorem Forward.goes (cert : Certificate cs) (known : C ∈ cs) (traced : C.package.traced = true) {l : List Deed} {w v : Chain}
    {past : Forward cs asked w l v} {g : List Lasted} (h : past.Keeps a g) (clear : Clear asked a C l) :
    (∀ x ∈ w.ours, x ∈ v.ours) ∧ ((∀ D, (a,D) ∈ v.ours → D = C) → ∀ m, Rest m →
      Here asked a C (blockTime w.state) w.ours w.state (account a w.state) m →
      ∃ n, Rest n ∧ Ages C.package asked a.val (blockTime w.state) m g n ∧ Here asked a C (blockTime v.state) v.ours v.state (account a v.state) n) := by
  induction h with
  | done w => exact ⟨fun _ m => m,fun _ m rests here => ⟨m,rests,.nil _ m,here⟩⟩
  | @next _ _ k _ _ w _ _ opens later steps rest during after ih =>
    obtain ⟨time,old,first⟩ := steps.goes cert known traced during clear.left
    obtain ⟨kept,goes⟩ := ih clear.right
    refine ⟨fun x m => kept x (old x m),fun one m rests here => ?_⟩
    have opened : Here asked a C (blockTime k) w.ours k (account a k) m := by
      refine ⟨rfl,?_⟩
      have here := here.2
      rcases m with _ | (s | w)
      · exact here
      · exact ⟨here.1,here.2.1.later (opens.code a C here.1) (opens.storage a C here.1) (opens.transient a C here.1)
          fun owes => opens.keeps a C here.1 ((cert.creation C known).counts owes),here.2.2⟩
      · exact rests.elim
    obtain ⟨n,lead,there⟩ := first (fun D m => one D (kept _ m)) _ m opened
    have rests := lead.rest rests
    obtain ⟨n',rests',ages,there'⟩ := goes one n rests ⟨rfl,there.2⟩
    exact ⟨n',rests',.next later lead (fun v m e => during.strange v m (Fin.eq_of_val_eq e)) rests (time ▸ ages),there'⟩

/-- Every contract of a closed group has a life that tells what has happened to it. -/
theorem Certificate.tells (cert : Certificate cs) (traced : C.package.traced = true) {j : State} {l : List Deed} {w : Chain}
    (past : Forward cs asked ⟨j,[]⟩ l w) (safe : ¬ Collides H (risk cs) asked) {G : Group} (closed : Closed asked l G) (mem : (a,C) ∈ w.ours)
    (inside : G a C) {g : List Lasted} (kept : past.Keeps a g) :
    ∃ h : Spec.Life C.package.spec, h.me = a.val ∧ C.package.At asked (account a w.state) (.idle h.state) ∧ C.package.Tells asked h g := by
  -- The history begins with no contract.
  have limits := (Standing.empty (cs := cs) (before := asked) j).limits
  have ⟨fits,_,rested,exact_⟩ := (past.history.plain G.wide .none limits).explained (K := .plain cs G.wide .none limits) cert (cert.loose rfl rfl) safe
    (.none j fun _ _ => rfl) closed.wide
  have clear : Clear asked a C l := ⟨exact_,fun d m own => by
    have fits := fits d m (by
      cases d with
      | visit v => have ⟨x,y⟩ := own v rfl; exact .inl (by rw [x,y]; exact inside)
      | birth | child => trivial)
    exact ⟨fits.meets,fits.real⟩⟩
  obtain ⟨n,rests,lead,_,here⟩ := (Forward.goes cert (rested.solid a C mem).known traced kept clear).2 (fun D m => rested.one a D C m mem) none
    trivial ⟨rfl,fun _ => List.not_mem_nil⟩
  rcases n with _ | (s | w)
  · exact absurd mem (here C)
  · obtain ⟨h,me,rfl,tells⟩ := lead.life rfl _ rfl
    exact ⟨h,me,here.2.1,tells⟩
  · exact rests.elim

end
end Open
end Hence.Core
