import Hence.Core.Theory.Counted

/-!
**No way of moving value is forgotten.** `Request.own` says what the contract itself loses or gets by a request, for every kind of request
and without a look at `gain`. `Request.conserved` shows that `gain` counts the same amount for those who get it. Both go through the
kinds of requests one by one, so a new kind does not compile until somebody has decided who gets its ether.
-/
namespace Hence.Core.Spec

/-- The answers after which a method goes on. -/
def Request.Taken : Request → Reply → Prop
  | .call _ _ sig _ _, r => ∃ vs, r = .returned vs ∧ accepts sig.outputs vs = true
  | .send .., r => ∃ vs, r = .returned vs
  | .create .., r => ∃ a, r = .returned [a] ∧ a ≠ 0 ∧ a < 2^160

/-- The arguments fit the declaration. -/
def Request.Typed : Request → Prop
  | .call _ _ sig args _ => accepts sig.inputs args = true
  | .send .. | .create .. => True

/-- Everybody who can get or lose something by the request, besides the contract. -/
def Request.parties : Request → Reply → List Address
  | .call a _ _ args _, _ => a :: args
  | .send a .., _ => [a]
  | .create .., .returned as => as
  | .create .., .failed _ => []

/-- What a token has done if it confirms the call: from whom, to whom and how much. `none` if nobody can say it from the name. -/
def Signature.moves (me : Address) (sig : Signature) (args : List Nat) : Option (Address × Address × Nat) :=
  if sig.view then some (me,me,0) else match sig.name, args with
    | "transfer", [to,n] => some (me,to,n)
    | "transferFrom", [a,b,n] => some (a,b,n)
    | _, _ => none

/-- What the contract at `me` has more after the request, negative if it has less. The ether of a request leaves the contract, whatever
    kind of request it is. `none`: the token was asked for something that this list does not know. -/
def Request.own (me : Address) (token : Address) (q : Request) (r : Reply) : Option Int :=
  if token = Spec.ether then some ((if me ∈ payee q r then (q.paid : Int) else 0) - q.paid) else match q with
    | .call a _ sig args _ =>
      if a = token ∧ r.confirms then (sig.moves me args).map fun ((a,b,n) : Address × Address × Nat) => (if b = me then (n : Int) else 0) - (if a = me then (n : Int) else 0)
      else some 0
    | .send .. => some 0
    | .create .. => some 0
where
  /-- Who gets the ether. -/
  payee : Request → Reply → List Address
  | .call a .., _ => [a]
  | .send a .., _ => [a]
  | .create .., .returned as => as
  | .create .., .failed _ => []

private theorem accepts_length {xs : List Slot} {vs : List Nat} (h : accepts xs vs = true) (one : ∀ x ∈ xs, x.count = none) : vs.length = xs.length := by
  have e : flat xs = xs := by
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have := ih fun y m => one y (List.mem_cons_of_mem _ m)
      simp only [flat,List.flatMap_cons] at this ⊢
      have := one x List.mem_cons_self
      cases x; cases this; simp_all
  unfold accepts at h
  rw [e] at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.symm

/-- **What the contract gives away by a request is what `gain` counts for everybody else together**, for ether always, and for a token if
    the call is one that `gain` can read. The group `A` has everybody who takes part. Nobody has code at the address 0. -/
theorem Request.conserved {me token : Address} {A : Group} (out : me ∉ A) {q : Request} {r : Reply} (typed : q.Typed) (taken : q.Taken r)
    (all : ∀ a ∈ q.parties r, a = me ∨ a ∈ A) (known : token = Spec.ether ∧ q.to ≠ some Spec.ether ∨ token ≠ Spec.ether ∧ (q.to = some token → q.Counted)) :
    ∃ n, q.own me token r = some n ∧ Request.gain A token (q,r) + n = 0 := by
  have who {a : Address} (m : a ∈ q.parties r) (n : Int) : (if a ∈ A then n else 0) + (if a = me then n else 0) = n := by
    rcases all a m with rfl | m
    · simp [out]
    · have : a ≠ me := fun e => out (e ▸ m)
      simp [m,this]
  cases q with
  | send a v =>
    have := who (a := a) (by simp [Request.parties]) v
    rcases known with ⟨rfl,_⟩ | ⟨no,_⟩
    · refine ⟨_,by rw [Request.own,ite_eq_left rfl],?_⟩
      simp only [Request.gain,Request.own.payee,Request.paid,List.mem_singleton,true_and,eq_comm (a := me)]; omega
    · exact ⟨0,by simp [Request.own,no],by simp [Request.gain,no]⟩
  | create c xs vs v =>
    obtain ⟨a,rfl,_⟩ := taken
    have := who (a := a) (by simp [Request.parties]) v
    rcases known with ⟨rfl,_⟩ | ⟨no,_⟩
    · refine ⟨_,by rw [Request.own,ite_eq_left rfl],?_⟩
      simp only [Request.gain,Request.own.payee,Request.paid,List.mem_singleton,true_and,eq_comm (a := me)]; omega
    · exact ⟨0,by simp [Request.own,no],by simp [Request.gain,no]⟩
  | call a v sig args trust =>
    rcases known with ⟨rfl,far⟩ | ⟨no,seen⟩
    · have := who (a := a) (by simp [Request.parties]) v
      have far : a ≠ Spec.ether := fun e => far (congrArg some e)
      refine ⟨_,by rw [Request.own,ite_eq_left rfl],?_⟩
      simp only [Request.gain,Request.own.payee,Request.paid,List.mem_singleton,true_and,eq_comm (a := me),far,false_and,ite_false]; omega
    · by_cases at_ : a = token ∧ r.confirms = true
      case neg => exact ⟨0,by simp [Request.own,no,at_],by simp only [Request.gain,no,at_,false_and,ite_false]; rfl⟩
      obtain ⟨rfl,ok⟩ := at_
      have seen : sig.counted = true := seen rfl
      unfold Signature.counted at seen
      simp only [Bool.and_eq_true] at seen
      have seen' := seen.2
      clear seen
      simp only [Request.own,no,ite_false,Request.gain,false_and,ok,and_self,ite_true,Signature.moves,Int.zero_add]
      have size (h : ∀ x ∈ sig.inputs, x.count = none) := accepts_length typed h
      split at seen'
      · next name =>
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at seen' name
        have shape := congrArg (List.map Prod.snd) seen'.2
        have len := congrArg List.length seen'.2
        simp only [List.length_map,List.length_cons,List.length_nil] at len
        have : args.length = 2 := (size fun x m => by
          have : x.count ∈ sig.inputs.map Slot.count := List.mem_map_of_mem m
          simp only [List.map_map] at shape
          have e : (Prod.snd ∘ fun s : Slot => (s.wire,s.count)) = Slot.count := rfl
          rw [e] at shape; rw [shape] at this; simpa using this).trans len
        obtain ⟨to,n,rfl⟩ : ∃ a b, args = [a,b] := by
          match args, this with | [a,b], _ => exact ⟨a,b,rfl⟩
        have := who (a := to) (by simp [Request.parties]) n
        refine ⟨_,by simp only [name,seen'.1,Bool.false_eq_true,ite_false,Option.map_some]; rfl,?_⟩
        simp only [name,ite_true]; omega
      · split at seen'
        · next name =>
          simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at seen' name
          have shape := congrArg (List.map Prod.snd) seen'.1.2
          have len := congrArg List.length seen'.1.2
          simp only [List.length_map,List.length_cons,List.length_nil] at len
          have : args.length = 3 := (size fun x m => by
            have : x.count ∈ sig.inputs.map Slot.count := List.mem_map_of_mem m
            simp only [List.map_map] at shape
            have e : (Prod.snd ∘ fun s : Slot => (s.wire,s.count)) = Slot.count := rfl
            rw [e] at shape; rw [shape] at this; simpa using this).trans len
          obtain ⟨x,y,n,rfl⟩ : ∃ a b c, args = [a,b,c] := by
            match args, this with | [a,b,c], _ => exact ⟨a,b,c,rfl⟩
          have to := who (a := y) (by simp [Request.parties]) n
          have from_ := who (a := x) (by simp [Request.parties]) n
          refine ⟨_,by simp only [name,seen'.1.1,Bool.false_eq_true,ite_false,Option.map_some]; rfl,?_⟩
          have cast (P : Prop) [Decidable P] : ((if P then n else 0 : Nat) : Int) = if P then (n : Int) else 0 := by split <;> rfl
          simp only [name,cast]; omega
        · next one two =>
          simp only [beq_iff_eq] at one two
          refine ⟨0,by simp [seen'],?_⟩
          split
          · next e => exact absurd ‹sig.name = _› one
          · next e => exact absurd ‹sig.name = _› two
          · rfl


/-! ### Every request of a history is like this -/

/-- A flow that goes on after a request has an answer that the method takes. -/
def Flow.Heeds : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call q _ k => ∀ s r, (∃ why, k s r = .fail why) ∨ (q.Typed ∧ q.Taken r) ∧ (k s r).Heeds

theorem Flow.Heeds.goes : ∀ {f : Flow} {xs : List Act} {o : Outcome}, f.Heeds → f.Goes xs o → ∀ x ∈ xs, x.request.Typed ∧ x.request.Taken x.reply
  | .done _, [], _, _, _ => nofun
  | .call q w k, x :: xs, o, e, g => by
    intro y m
    have ⟨⟨same,_⟩,rest⟩ := g
    subst same
    rcases e x.state x.reply with ⟨_,no⟩ | ⟨here,e⟩
    · rw [no] at rest; cases xs <;> exact rest.elim
    · rcases List.mem_cons.mp m with rfl | m
      · exact here
      · exact e.goes rest y m
  | .done _, _ :: _, _, _, g | .fail _, _, _, _, g | .stuck, _, _, _, g => by simp [Flow.Goes] at g
  | .call .., [], _, _, g => by simp [Flow.Goes] at g

variable {p : Core.Spec} {first : Bool} {c : Ctx}

private theorem step_heeds {st : Step} {next : Frame → Flow} (go : ∀ g : Frame, (next g).Heeds) (f : Frame) : (st.run p first c f next).Heeds := by
  cases st with
  | bind e => dsimp only [Step.run]; split; · exact go _
              · trivial
  | choose k test =>
    dsimp only [Step.run]; split
    · exact go _
    · split <;> trivial
  | require test why => dsimp only [Step.run]; split; · trivial
                        · trivial
                        · exact go _
  | write table keys change => dsimp only [Step.run]; split; · exact go _
                               · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _
      · trivial
    · trivial
  | call target sig es value trust during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · next ok =>
        have ok := (Classical.not_not.mp ok).1
        split
        · intro t r
          cases r with
          | failed => exact .inl ⟨_,rfl⟩
          | returned rs =>
            dsimp only; split
            · next yes => exact .inr ⟨⟨ok,_,rfl,yes⟩,go _⟩
            · exact .inl ⟨_,rfl⟩
        · split
          · intro t r
            cases r with
            | failed => exact .inl ⟨_,rfl⟩
            | returned rs =>
              dsimp only; split
              · next yes => exact .inr ⟨⟨ok,_,rfl,yes⟩,go _⟩
              · exact .inl ⟨_,rfl⟩
          · trivial
          · trivial
    · trivial
  | send target value gas during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => exact .inl ⟨_,rfl⟩
          | returned vs => exact .inr ⟨⟨trivial,vs,rfl⟩,go _⟩
        · split
          · intro t r
            cases r with
            | failed => exact .inl ⟨_,rfl⟩
            | returned vs => exact .inr ⟨⟨trivial,vs,rfl⟩,go _⟩
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro t r
        dsimp only
        split
        · split
          · next yes => exact .inr ⟨⟨trivial,_,rfl,yes⟩,go _⟩
          · exact .inl ⟨_,rfl⟩
        · exact .inl ⟨_,rfl⟩
    · trivial

private theorem body_heeds (b : Body) : ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs g, (back vs g).Heeds) → (∀ g, (next g).Heeds) →
    ∀ f, (b.run p first c f back next).Heeds := by
  induction b with
  | stop => exact fun _ go => go
  | ret es =>
    intro back next ret _ f
    dsimp only [Body.run]; split
    · exact ret _ f
    · trivial
  | step line names st rest ih => intro back next ret go; exact step_heeds (ih ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f
    dsimp only [Body.run]; split
    · trivial
    · exact in_ ret (fun g => ir ret go _) f
    · exact iy ret (fun g => ir ret go _) f
  | inline line name names args body rest ib ir =>
    intro back next ret go f
    dsimp only [Body.run]; split
    · trivial
    · exact ib (fun vs g => ir ret go _) (fun g => ir ret go _) _

theorem Method.heeds {m : Method} (s : State) (args : List Nat) : (m.flow p first s c args).Heeds := by
  have last (vs : List Nat) (f : Frame) : (finish p first m.outputs vs f).Heeds := by
    unfold finish; split
    · trivial
    · split <;> trivial
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_heeds m.body last (last []) _

theorem enter_heeds (s : State) (i : Input) : (p.enter s c i).Heeds := by
  unfold Core.Spec.enter
  cases i with
  | invalid => trivial
  | plain =>
    dsimp only; split
    · exact Method.heeds s []
    · trivial
  | method sig args =>
    dsimp only; split
    · exact Method.heeds s args
    · trivial

theorem entry_heeds (d : Doors) (s : State) (i : Input) : (entry p d s c i).Heeds := by
  unfold entry; split
  · exact enter_heeds s i
  · unfold Core.Spec.reenter; dsimp only; split
    · exact enter_heeds s _
    · trivial

/-- The requests of an entry fit their declarations, and the method went on after each answer. -/
def Entered.Heeds (e : Entered) : Prop := ∀ x ∈ e.acts, x.request.Typed ∧ x.request.Taken x.reply

theorem Succeeds.heeds {me now : Nat} {f : Flow} {acts : List Act} {xs : List Entered} {r : Outcome} (h : Succeeds p me now f acts xs r) : ∀ e ∈ xs, e.Heeds := by
  induction h using Succeeds.rec (motive_1 := fun _ _ _ xs _ _ => ∀ e ∈ xs, e.Heeds) with
  | none => rename_i m; cases m
  | done => exact fun _ m => absurd m List.not_mem_nil
  | shut _ _ _ ih => exact ih
  | window _ _ _ ih ih' => exact fun e m => (List.mem_append.mp m).elim (ih e) (ih' e)
  | call c i _ _ _ _ goes _ ih ih' =>
    rename_i e m
    rcases List.mem_append.mp m with m | m
    · exact ih e m
    · rcases List.mem_cons.mp m with rfl | m
      · exact (entry_heeds _ _ _).goes goes.goes
      · exact ih' e m

theorem Run.heeds {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) : ∀ e ∈ cs.flatMap Call.all, e.Heeds := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons fits _ ih =>
    intro e m
    rcases List.mem_append.mp (by simpa only [List.flatMap_cons] using m) with m | m
    · rcases List.mem_append.mp m with m | m
      · exact fits.goes.heeds e m
      · cases List.mem_singleton.mp m
        exact (enter_heeds _ _).goes fits.goes.goes
    · exact ih e m

/-! ### The law for a whole history -/

/-- What the contract has more after an entry, without what others did meanwhile: the ether that came with it, and what its requests
    have moved. -/
def Entered.own (me token : Address) (e : Entered) : Int :=
  (e.acts.map fun x => (x.request.own me token x.reply).getD 0).sum + if token = Spec.ether ∧ e.ctx.sender ≠ me then (e.ctx.value : Int) else 0

/-- `gain` can read this request, if it goes to the token. Nobody has code at the address 0, so no call there gets an answer. -/
def Request.Clear (token : Address) (q : Request) : Prop :=
  token = Spec.ether ∧ q.to ≠ some Spec.ether ∨ token ≠ Spec.ether ∧ (q.to = some token → q.Counted)

theorem Entered.conserved {me token : Address} {A : Group} (out : me ∉ A) {e : Entered} (heeds : e.Heeds)
    (payer : e.ctx.sender = me ∨ e.ctx.sender ∈ A) (all : ∀ x ∈ e.acts, ∀ a ∈ x.request.parties x.reply, a = me ∨ a ∈ A)
    (clear : ∀ x ∈ e.acts, x.request.Clear token) : e.gain A token + e.own me token = 0 := by
  have asked : ∀ xs : List Act, (∀ x ∈ xs, x ∈ e.acts) →
      ((xs.map (·.said)).map (Request.gain A token)).sum + (xs.map fun x => (x.request.own me token x.reply).getD 0).sum = 0 := by
    intro xs sub
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have m := sub x List.mem_cons_self
      obtain ⟨n,own,sum⟩ := Request.conserved out (heeds x m).1 (heeds x m).2 (all x m) (clear x m)
      have ih := ih fun y k => sub y (List.mem_cons_of_mem _ k)
      simp only [List.map_cons,List.sum_cons,own,Option.getD_some,Act.said]
      simp only [Act.said] at ih
      omega
  have asked := asked e.acts fun _ m => m
  have paid : ((if token = Spec.ether ∧ e.ctx.sender ∈ A then e.ctx.value else 0 : Nat) : Int) =
      if token = Spec.ether ∧ e.ctx.sender ≠ me then (e.ctx.value : Int) else 0 := by
    rcases payer with same | other
    · simp [same,out]
    · have : e.ctx.sender ≠ me := fun h => out (h ▸ other)
      by_cases t : token = Spec.ether <;> simp [t,other,this]
  unfold Entered.gain moved Entered.own
  omega

/-- What two groups without a common member get is what they get together. -/
theorem Entered.gain_split {token : Address} {A G H : Group} (parts : ∀ a, a ∈ A ↔ a ∈ G ∨ a ∈ H) (apart : ∀ a ∈ G, a ∉ H) (e : Entered) :
    e.gain A token = e.gain G token + e.gain H token := by
  have one (a : Address) (n : Int) : (if a ∈ A then n else 0) = (if a ∈ G then n else 0) + if a ∈ H then n else 0 := by
    by_cases g : a ∈ G
    · simp [parts,g,apart a g]
    · simp [parts,g]
  have cast (P : Prop) [Decidable P] (n : Nat) : ((if P then n else 0 : Nat) : Int) = if P then (n : Int) else 0 := by split <;> rfl
  have each (x : Request × Reply) : Request.gain A token x = Request.gain G token x + Request.gain H token x := by
    obtain ⟨q,r⟩ := x
    cases q with
    | send a v => by_cases t : token = Spec.ether <;> simp [Request.gain,t,one a v]
    | create c xs vs v => rcases r with _ | _ | ⟨a,_ | _⟩
                          · rfl
                          · rfl
                          · by_cases t : token = Spec.ether <;> simp [Request.gain,t,one a v]
                          · rfl
    | call a v sig args trust =>
      have value : (if token = Spec.ether ∧ a ∈ A then (v : Int) else 0) =
          (if token = Spec.ether ∧ a ∈ G then (v : Int) else 0) + if token = Spec.ether ∧ a ∈ H then (v : Int) else 0 := by
        by_cases t : token = Spec.ether <;> simp [t,one a v]
      simp only [Request.gain]
      rw [value]
      by_cases ok : a = token ∧ r.confirms = true
      case neg => simp only [ok,ite_false]; omega
      · simp only [ok,and_self,ite_true]
        have swap (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by omega
        have same : ∀ name : String, (match name, args with
            | "transfer", [to,n] => if to ∈ A then (n : Int) else 0
            | "transferFrom", [a,b,n] => (if b ∈ A then (n : Int) else 0) - if a ∈ A then n else 0
            | _, _ => 0) = (match name, args with
            | "transfer", [to,n] => if to ∈ G then (n : Int) else 0
            | "transferFrom", [a,b,n] => (if b ∈ G then (n : Int) else 0) - if a ∈ G then n else 0
            | _, _ => 0) + (match name, args with
            | "transfer", [to,n] => if to ∈ H then (n : Int) else 0
            | "transferFrom", [a,b,n] => (if b ∈ H then (n : Int) else 0) - if a ∈ H then n else 0
            | _, _ => 0) := by
          intro name
          split
          · simp only [one]
          · simp only [cast,one]; omega
          · rfl
        exact (congrArg (_ + ·) (same sig.name)).trans (swap _ _ _ _)
  have sum : ∀ xs : List (Request × Reply), (xs.map (Request.gain A token)).sum = (xs.map (Request.gain G token)).sum + (xs.map (Request.gain H token)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,each]; omega
  have paid : ((if token = Spec.ether ∧ e.ctx.sender ∈ A then e.ctx.value else 0 : Nat) : Int) =
      ((if token = Spec.ether ∧ e.ctx.sender ∈ G then e.ctx.value else 0 : Nat) : Int) +
        ((if token = Spec.ether ∧ e.ctx.sender ∈ H then e.ctx.value else 0 : Nat) : Int) := by
    have := one e.ctx.sender e.ctx.value
    simp only [cast]
    by_cases t : token = Spec.ether <;> simp [t,this]
  unfold Entered.gain moved
  rw [sum,paid]; omega

/-- Everybody who took part in the history besides the contract. -/
def Life.everybody (h : Life p) : Group :=
  (h.creator.sender :: h.entries.flatMap fun e => e.ctx.sender :: e.acts.flatMap fun x => x.request.parties x.reply).filter (· ≠ h.me)

/-- What the contract has more because of its creation and of all entries. Ether that arrives without a call is not in it, for example from a
    SELFDESTRUCT or as a reward of a block, so the contract can have more than this. -/
def Life.own (h : Life p) (token : Address) : Int :=
  (if token = Spec.ether ∧ h.creator.sender ≠ h.me then (h.creator.value : Int) else 0) + (h.entries.map (Entered.own h.me token)).sum

theorem Life.gain_entries (h : Life p) (G : Group) (token : Address) :
    h.gain G token = (h.entries.map (Entered.gain (h.outside G) token)).sum - paidIn (h.outside G) token h.creator := by
  unfold Life.gain Spec.gain Life.entries
  rw [List.drop_zero]
  refine congrArg (· - _) ?_
  induction h.calls with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]; rfl

/-- **No way of moving value is forgotten.** In every history, the creation included, what a group has gained, what everybody else has gained
    and what the contract has make 0 together. For ether this needs no condition about the methods that are called. For a token, a request that `gain`
    cannot read has to go to somebody else, and the report names each one that may not. -/
theorem Life.conserved (h : Life p) (G : Group) {token : Address} (clear : ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.Clear token) :
    h.gain G token + h.gain (h.everybody.filter (· ∉ G)) token + h.own token = 0 := by
  have heeds : ∀ e ∈ h.entries, e.Heeds := by simpa [Life.entries] using h.run.heeds
  let H := h.outside (h.everybody.filter (· ∉ G))
  let A := h.outside G ++ H
  have out : h.me ∉ A := by simp [A,H,Life.outside]
  have here {e : Entered} (m : e ∈ h.entries) {a : Address} (k : a ∈ e.ctx.sender :: e.acts.flatMap fun x => x.request.parties x.reply) :
      a = h.me ∨ a ∈ A := by
    by_cases s : a = h.me
    · exact .inl s
    · have : a ∈ h.everybody := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,m,k⟩),by simpa using s⟩
      by_cases g : a ∈ G <;> simp [A,H,Life.outside,s,g,this]
  have each (e : Entered) (m : e ∈ h.entries) :
      Entered.gain (h.outside G) token e + Entered.gain H token e + e.own h.me token = 0 := by
    have all := Entered.conserved (token := token) out (heeds e m) (here m List.mem_cons_self)
      (fun x k a l => here m (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,k,l⟩))) (clear e m)
    have split_ := Entered.gain_split (token := token) (A := A) (G := h.outside G) (H := H) (by simp [A])
      (by intro a g k; simp only [H,Life.outside,List.mem_filter,decide_eq_true_eq] at g k; exact k.1.2 g.1) e
    omega
  have paid : paidIn (h.outside G) token h.creator + paidIn H token h.creator =
      if token = Spec.ether ∧ h.creator.sender ≠ h.me then (h.creator.value : Int) else 0 := by
    by_cases t : token = Spec.ether
    · by_cases s : h.creator.sender = h.me
      · simp [paidIn,H,Life.outside,s]
      · by_cases g : h.creator.sender ∈ G <;> simp [paidIn,H,Life.outside,Life.everybody,t,s,g]
    · simp [paidIn,t]
  rw [h.gain_entries,h.gain_entries]
  unfold Life.own
  rw [← paid]
  suffices sums : (h.entries.map (Entered.gain (h.outside G) token)).sum + (h.entries.map (Entered.gain H token)).sum + (h.entries.map (Entered.own h.me token)).sum = 0 by
    simp only [H] at sums ⊢; omega
  generalize h.entries = es at each
  induction es with
  | nil => rfl
  | cons e es ih =>
    have := each e List.mem_cons_self
    have := ih fun d m => each d (List.mem_cons_of_mem _ m)
    simp only [List.map_cons,List.sum_cons]; omega

end Hence.Core.Spec
