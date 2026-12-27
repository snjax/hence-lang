import Lean
import Hence.Core.Theory.Words
import Hence.Core.Theory.Import
import Hence.Core.Theory.Asks
import Hence.Core.Exec.Answer

/-!
Several contracts in one history. `Together p` has the lives of the contracts `p i` and all their calls in the real order. Each
of them follows its own specification, and what one asks another is a call of the other one, with the same caller, ether,
arguments and time, and it reads the results as the bytecode does, by what it has declared itself. `life i` is an ordinary life, so theorems about one contract apply to it.

A theorem about `Together` is one about the specifications only. No theorem says yet that deployed contracts have such a history.
What these histories leave out:
* a call that comes in while a contract without a lock waits (`during`). For each such contract the report makes it a condition that nobody
  makes one. With a lock only a view answers then, and the history has it;
* a contract that asks a view of its own. On the chain the view answers while the contract waits for it. The report names each such call;
* contracts that are created during the history. All of them exist from the start.
-/
namespace Hence.Core.Spec
variable {ι : Type} [DecidableEq ι]

/-- Specifications that can have a history together. -/
class Family (p : ι → Core.Spec) where
  members : List ι
  complete : ∀ i, i ∈ members
  once : members.Nodup

/-- How the one that is asked sees the request. -/
def Request.input : Request → Input
  | .call _ _ sig args _ => .method sig.canonical args
  | .send .. | .create .. => .plain

/-- The plain name of the method that is asked for. -/
def Signature.plain (sig : Signature) : String := Input.name (.method sig.canonical [])
/-- The same for a request, `receive` for a payment. -/
def Request.method : Request → String
  | .call _ _ sig _ _ => sig.plain
  | .send .. | .create .. => "receive"

theorem Request.input_name (q : Request) : q.input.name = q.method := by cases q <;> rfl

theorem Flow.Typed.goes {outs : List Slot} : ∀ {f : Flow} {xs : List Act} {r : Outcome}, f.Typed outs → f.Goes xs r → accepts outs r.values = true
  | .done _, [], _, h, g => by cases (show _ = _ from g); exact h
  | .call _ _ _, _ :: _, _, h, g => (h _ _).goes g.2
  | .done _, _ :: _, _, _, g | .fail _, _, _, _, g | .stuck, _, _, _, g => by simp [Flow.Goes] at g
  | .call .., [], _, _, g => by simp [Flow.Goes] at g

/-- `d` is the call that `x` asks the contract `q` for, seen by this contract, and `x` has what the caller reads of its results. -/
structure Act.IsCall (q : Core.Spec) (x : Act) (d : Call) : Prop where
  to : x.request.to = some d.ctx.self
  ether : x.request.paid = d.ctx.value
  /-- The chain finds the method by its selector, so it can have another name than the one that `x` asks for. -/
  input : x.request.seen q = d.input
  answer : x.reply = x.request.hears (declares q d.input) d.result.values

/-- The same where the caller reads exactly the values that the other one has returned. -/
structure Act.Same (x : Act) (d : Call) : Prop where
  to : x.request.to = some d.ctx.self
  input : x.request.input = d.input
  answer : x.reply = .returned d.result.values

/-- Computed from the two sources: where a request of `p` has the selector of a method of `q`, `p` declares this method, with its name, arguments and
    results. If `q` has `receive any()`, every request of `p` names a method of `q`, since `receive` would answer any other. The names of arguments and results do not matter, and a truth value may stand for an acknowledgement. Then `q` reads the arguments
    that `p` has sent, and `p` reads what `q` has returned. -/
def hearsAll (p q : Core.Spec) : Bool :=
  ((asks p).all fun a => q.methods.all fun m => EVM.methodID m.canonical != EVM.methodID a.sig.canonical ||
      (m.canonical == a.sig.canonical && Abi.alike a.sig.inputs m.inputs && Abi.plain m.inputs && Abi.alike a.sig.outputs m.outputs && Abi.plain m.outputs)) &&
    decide (q.methods.map fun m => EVM.methodID m.canonical).Nodup && (!q.any || (asks p).all fun a => q.methods.any fun m =>
      EVM.methodID m.canonical == EVM.methodID a.sig.canonical) && q.receive.all fun m => m.outputs.isEmpty

/-- `hearsAll` for two sources, computed. -/
macro "hears" : tactic => `(tactic| first | native_decide | assumption | fail "One of the two contracts calls a method of the other one, and the two sources do not agree about it: the caller declares another name, other arguments or other results than the method with this selector has, or it takes or returns a string or bytes. This theorem does not apply then.")

theorem declares_typed {q : Core.Spec} {me : Nat} {s : State} {c : Call} (h : c.Fits q me s) (ends : q.receive.all (fun m => m.outputs.isEmpty) = true) :
    accepts (declares q c.input) c.result.values = true := by
  have goes := h.goes.goes
  revert goes
  cases c.input with
  | invalid => exact fun goes => (goes_fail.mp goes).elim
  | method sig args =>
    unfold declares
    cases found : q.methods.find? (·.canonical == sig) with
    | none => intro goes; unfold Spec.enter at goes; dsimp only at goes; rw [found] at goes; exact (goes_fail.mp goes).elim
    | some m => intro goes; dsimp only; rw [found]; exact (enter_typed found).goes goes
  | plain =>
    cases found : q.receive with
    | none => intro goes; unfold Spec.enter at goes; dsimp only at goes; rw [found] at goes; exact (goes_fail.mp goes).elim
    | some m =>
      intro goes
      rw [found] at ends
      have none_ : m.outputs = [] := by simpa using ends
      have typed := (Method.flow_typed (p := q) (c := c.ctx) (s := s) (args := []) (first := false) (m := m)).goes (by unfold Spec.enter at goes; dsimp only at goes; rwa [found] at goes)
      rwa [none_] at typed

/-- The other contract sees the request as its own source names it, if `hearsAll` holds. -/
theorem Act.IsCall.named {p q : Core.Spec} {x : Act} {d : Call} (agree : hearsAll p q = true) {K : State → Prop} {pay : Bool} (from_ : x.request.From K (asks p) pay)
    {me : Nat} {s : State} (fits : d.Fits q me s) (h : x.IsCall q d) : x.request.input = d.input := by
  obtain ⟨to,_,input,_⟩ := h
  simp only [hearsAll,Bool.and_eq_true] at agree
  have goes := fits.goes.goes
  rw [← input] at goes ⊢
  obtain ⟨request,_,_,_⟩ := x
  cases request with
  | create => cases to
  | send => rfl
  | call a v sig args trust =>
    obtain ⟨a,mem,rfl,_,typed⟩ := from_
    by_cases one : ∃ m ∈ q.methods, EVM.methodID m.canonical = EVM.methodID a.sig.canonical
    · obtain ⟨m,there,same⟩ := one
      have ok := List.all_eq_true.mp (List.all_eq_true.mp agree.1.1.1 a mem) m there
      simp only [same,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨name,ins⟩,plainIn⟩,_⟩,_⟩ := ok
      dsimp only [Request.input,Request.seen]
      rw [← name,Abi.alike_encode ins plainIn,Abi.input_encode there (of_decide_eq_true agree.1.1.2) plainIn (Abi.alike_accepts ins args ▸ typed)]
    · dsimp only [Request.seen] at goes
      have closed : q.any = false := by
        cases all : q.any with
        | false => rfl
        | true =>
          have named := agree.1.2
          rw [all,Bool.not_true,Bool.false_or] at named
          obtain ⟨m,there,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp named a mem)
          exact absurd ⟨m,there,by simpa using same⟩ one
      rw [Abi.input_none closed (fun m there same => one ⟨m,there,same⟩)] at goes
      exact (goes_fail.mp goes).elim

/-- **Contracts that declare the same methods hear each other.** -/
theorem Act.IsCall.same {p q : Core.Spec} {x : Act} {d : Call} (agree : hearsAll p q = true) {K : State → Prop} {pay : Bool} (from_ : x.request.From K (asks p) pay)
    {me : Nat} {s : State} (fits : d.Fits q me s) (h : x.IsCall q d) : x.Same d := by
  have input := h.named agree from_ fits
  obtain ⟨to,_,_,answer⟩ := h
  refine ⟨to,input,answer.trans ?_⟩
  simp only [hearsAll,Bool.and_eq_true] at agree
  have typed := declares_typed fits agree.2
  have goes := fits.goes.goes
  rw [← input] at typed goes ⊢
  obtain ⟨request,_,_,_⟩ := x
  cases request with
  | create => cases to
  | send => rw [show d.result.values = [] by simp only [Request.input,declares,accepts,flat,List.flatMap_nil,Bool.and_eq_true,beq_iff_eq] at typed; exact List.eq_nil_of_length_eq_zero typed.1.symm]; rfl
  | call a v sig args trust =>
    obtain ⟨a,mem,rfl,_⟩ := from_
    cases found : q.methods.find? (·.canonical == a.sig.canonical) with
    | none =>
      dsimp only [Request.input] at goes
      unfold Spec.enter at goes; dsimp only at goes; rw [found] at goes; exact (goes_fail.mp goes).elim
    | some m =>
      have here : declares q (.method a.sig.canonical args) = m.outputs := by unfold declares; dsimp only; rw [found]; rfl
      dsimp only [Request.input] at typed ⊢
      rw [here] at typed ⊢
      have name : m.canonical = a.sig.canonical := by simpa using List.find?_some found
      have ok := List.all_eq_true.mp (List.all_eq_true.mp agree.1.1.1 a mem) m (List.mem_of_find?_eq_some found)
      simp only [name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at ok
      unfold Request.hears; dsimp only
      exact Abi.heard_alike ok.1.2 ok.2 typed

/-- What a contract asked others for, and the calls that they saw, one by one. No method goes on after a call that has failed, so every
    request of a call that succeeded has been answered. -/
inductive Paired (p : ι → Core.Spec) : List Act → List (ι × Call) → Prop
  | nil : Paired p [] []
  | call {x : Act} {d : ι × Call} {xs : List Act} {ds : List (ι × Call)} (is : x.IsCall (p d.1) d.2) (rest : Paired p xs ds) : Paired p (x :: xs) (d :: ds)

/-- The calls that the contract at `me` made to the addresses `them` in the call `c` are, one by one, those in `made` that come
    from it. -/
def Matched (p : ι → Core.Spec) (them : List Nat) (me : Nat) (c : Call) (made : List (ι × Call)) : Prop :=
  Paired p (c.acts.filter fun x => x.request.to.any (them.contains ·)) (made.filter fun d => d.2.ctx.sender = me)

/-- Calls of several contracts in their real order. The contracts in `busy` wait for an answer, the first one for the innermost
    call. What happened while `c` waited, `inner`, stands before `c`, as it ended before. The second list has only the calls that were not
    made inside of another one in the first list.

    **A contract with a lock that waits can still answer.** On the chain it does so only during a static call, and then nobody can change anything
    before this call is over. So it answers from the state that it had when it began to wait, and it and all calls inside of the answer leave
    everything as it is. The history does not ask what the contract waits for: it has every such entry that changes nothing. In `busy` this contract
    stands twice then. A contract without a lock waits in the state that it has already written. It is never entered here, since `s` does not know
    this state. -/
inductive Turns (p : ι → Core.Spec) (me : ι → Nat) (them : List Nat) :
    List ι → (ι → State) → List (ι × Call) → List (ι × Call) → (ι → State) → Prop
  | nil {busy : List ι} (s : ι → State) : Turns p me them busy s [] [] s
  | cons {busy : List ι} {s t u : ι → State} {inner made rest more : List (ι × Call)} (i : ι) (c : Call)
      (still : ¬ (i :: busy).Nodup → OneCallAtATime (p i) ∧ c.result.state = s i) (fits : c.Fits (p i) (me i) (s i))
      /- Nobody calls the contract itself while it waits. With a lock that is a theorem, see `Call.Fits.inside_nil`, and for every other contract
         the report names it as an assumption. -/
      (alone : c.inside = [])
      /- One of the contracts makes a call only while it waits for this call. -/
      (caller : c.ctx.sender ∈ them → ∃ j, busy.head? = some j ∧ c.ctx.sender = me j)
      (meanwhile : Turns p me them (i :: busy) s inner made t) (same : ∀ d ∈ inner, d.2.ctx.time = c.ctx.time)
      (heard : Matched p them (me i) c made)
      (after : Turns p me them busy (fun j => if j = i then c.result.state else t j) rest more u) :
      Turns p me them busy s (inner ++ (i,c) :: rest) ((i,c) :: more) u

/-- The calls of one contract. -/
def only (i : ι) (cs : List (ι × Call)) : List Call := cs.filterMap fun d => if d.1 = i then some d.2 else none

theorem only_append (i : ι) (cs ds : List (ι × Call)) : only i (cs ++ ds) = only i cs ++ only i ds := by simp [only]
theorem only_same (i : ι) (c : Call) (cs : List (ι × Call)) : only i ((i,c) :: cs) = c :: only i cs := by simp [only]
theorem only_other {i j : ι} (h : i ≠ j) (c : Call) (cs : List (ι × Call)) : only i ((j,c) :: cs) = only i cs := by
  simp [only,Ne.symm h]

theorem Turns.alone {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} {busy : List ι} {s t : ι → State} {cs ls : List (ι × Call)}
    (h : Turns p me them busy s cs ls t) : ∀ d ∈ cs, d.2.inside = [] := by
  induction h with
  | nil => nofun
  | cons i c _ _ alone _ _ _ _ _ ih ih' =>
    intro d m
    rcases List.mem_append.mp m with m | m
    · exact ih d m
    · exact (List.mem_cons.mp m).elim (fun e => e ▸ alone) (ih' d)

theorem mem_only {i : ι} {c : Call} {cs : List (ι × Call)} : c ∈ only i cs ↔ (i,c) ∈ cs := by
  simp only [only,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,d⟩,m,e⟩
    split at e
    · next h => cases h; cases e; exact m
    · cases e
  · exact fun m => ⟨_,m,by simp⟩

theorem only_times (i : ι) (cs : List (ι × Call)) : ((only i cs).map (·.ctx.time)).Sublist (cs.map (·.2.ctx.time)) := by
  induction cs with
  | nil => exact .slnil
  | cons d cs ih =>
    obtain ⟨j,c⟩ := d
    by_cases e : i = j
    · cases e; rw [only_same]; exact ih.cons_cons _
    · rw [only_other e]; exact ih.cons _

omit [DecidableEq ι] in
theorem Paired.asked {p : ι → Core.Spec} {xs : List Act} {ds : List (ι × Call)} (h : Paired p xs ds) : ∀ d ∈ ds, ∃ x ∈ xs, x.IsCall (p d.1) d.2 := by
  induction h with
  | nil => nofun
  | call is _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self,is⟩,fun d m => (ih d m).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩⟩


section
variable {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} {busy : List ι} {s t u : ι → State} {cs ds ls ks : List (ι × Call)}

theorem Turns.append (h : Turns p me them busy s cs ls t) (g : Turns p me them busy t ds ks u) : Turns p me them busy s (cs ++ ds) (ls ++ ks) u := by
  induction h with
  | nil => exact g
  | cons i c still fits alone caller inner same heard _ _ ih => simpa using .cons i c still fits alone caller inner same heard (ih g)

/-- A contract that waits stays as it is. -/
theorem Turns.waits (h : Turns p me them busy s cs ls t) : ∀ i ∈ busy, t i = s i := by
  induction h with
  | nil => intros; rfl
  | @cons busy _ _ _ _ _ _ _ i c still _ _ _ _ _ _ _ ih ih' =>
    intro j m
    refine (ih' j m).trans ?_
    by_cases e : j = i
    · subst e; simpa using (still fun h => (List.nodup_cons.mp h).1 m).2
    · simpa [e] using ih j (List.mem_cons_of_mem _ m)

/-- Inside of a static call everything stays as it is. -/
theorem Turns.frozen (h : Turns p me them busy s cs ls t) (twice : ¬ busy.Nodup) : t = s := by
  induction h with
  | nil => rfl
  | cons i c still _ _ _ _ _ _ _ ih ih' =>
    have more : ¬ (i :: _).Nodup := fun h => twice (List.nodup_cons.mp h).2
    rw [ih' twice,ih more]
    funext j
    split
    · next e => rw [e]; exact (still more).2
    · rfl

/-- Each contract has a run of its own. -/
theorem Turns.run (h : Turns p me them busy s cs ls t) (i : ι) : Run (p i) (me i) (s i) (only i cs) (t i) := by
  induction h with
  | nil => exact .nil _
  | cons j c _ fits _ _ meanwhile _ _ _ ih ih' =>
    by_cases n : i = j
    · subst n
      simp only [ite_true] at ih'
      rw [only_append,only_same]
      rw [meanwhile.waits i List.mem_cons_self] at ih
      exact ih.append (.cons fits ih')
    · simp only [n,ite_false] at ih'
      rw [only_append,only_other n]
      exact ih.append ih'

/-- Something that is true of each contract, kept by every call. `Q j` is what `j` asks for, and the proof for a call that comes from
    `j` may use it. `W` is known of all calls. -/
theorem Turns.keeps {W : ι → Call → Prop} {Q : ι → Act → Prop} {I : ι → State → Prop}
    (each : ∀ i s c, W i c → c.Fits (p i) (me i) s → (c.ctx.sender ∈ them → ∃ j x, c.ctx.sender = me j ∧ Q j x ∧ x.IsCall (p i) c) → I i s →
      I i c.result.state ∧ ∀ x ∈ c.acts, Q i x)
    (h : Turns p me them busy s cs ls t) (known : ∀ d ∈ cs, W d.1 d.2)
    (asked : ∀ j, busy.head? = some j → ∀ d ∈ ls, d.2.ctx.sender = me j → ∃ x, Q j x ∧ x.IsCall (p d.1) d.2)
    (start : ∀ i, I i (s i)) : ∀ i, I i (t i) := by
  induction h with
  | nil => exact start
  | cons i c _ fits _ caller _ _ heard _ ih ih' =>
    have one := each i _ c (known (i,c) (by simp)) fits (fun m => by
      obtain ⟨j,e,f⟩ := caller m
      obtain ⟨x,q,y⟩ := asked j e (i,c) (by simp) f
      exact ⟨j,x,f,q,y⟩) (start i)
    have mid := ih (fun d m => known d (by simp [m])) (fun j e d m f => by
      cases e
      obtain ⟨x,m,y⟩ := heard.asked d (List.mem_filter.mpr ⟨m,by simpa using f⟩)
      exact ⟨x,one.2 _ (List.mem_filter.mp m).1,y⟩) start
    refine ih' (fun d m => known d (by simp [m])) (fun j e d m f => asked j e d (by simp [m]) f) fun j => ?_
    by_cases e : j = i
    · subst e; simpa using one.1
    · simpa [e] using mid j

/-! ### What one contract asks another -/

/-- How the requests `xs` of the contract at `from_` and the calls of all others change the contract `q`, one after the other. -/
inductive Worked (q : Core.Spec) (self from_ : Nat) : List Act → State → List Call → State → Prop
  | nil (s : State) : Worked q self from_ [] s [] s
  | other {xs : List Act} {s t : State} {c : Call} {cs : List Call} (fits : c.Fits q self s) (free : c.ctx.sender ≠ from_ ∨ c.result.state = s)
      (rest : Worked q self from_ xs c.result.state cs t) : Worked q self from_ xs s (c :: cs) t
  | asked {x : Act} {xs : List Act} {s t : State} {c : Call} {cs : List Call} (to : x.request.to = some self) (fits : c.Fits q self s)
      (sender : c.ctx.sender = from_) (same : x.Same c) (rest : Worked q self from_ xs c.result.state cs t) : Worked q self from_ (x :: xs) s (c :: cs) t

/-- Calls inside of other calls do not come from a contract that waits further out, or they change nothing. -/
theorem Turns.idle (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them) {i j : ι} (h : Turns p me them busy s cs ls t) (waits : i ∈ busy)
    (inside : busy.head? = some i → ¬ busy.Nodup) {xs : List Act} {ds : List Call} {u : State} (rest : Worked (p j) (me j) (me i) xs (t j) ds u) :
    Worked (p j) (me j) (me i) xs (s j) (only j cs ++ ds) u := by
  induction h generalizing ds with
  | nil => exact rest
  | @cons busy s t _ inner made _ _ k c still fits _ caller meanwhile _ _ _ ih ih' =>
    have last := ih' waits inside rest
    have deep : ∀ {ds}, Worked (p j) (me j) (me i) xs (t j) ds u → Worked (p j) (me j) (me i) xs (s j) (only j inner ++ ds) u :=
      ih (List.mem_cons_of_mem _ waits) fun e h => (List.nodup_cons.mp h).1 (Option.some.inj e ▸ waits)
    by_cases e : j = k
    · subst e
      simp only [ite_true] at last
      rw [only_append,only_same,List.append_assoc]
      refine deep ?_
      rw [meanwhile.waits j List.mem_cons_self]
      refine .other fits ?_ last
      by_cases one : busy.Nodup
      · refine .inl fun e => ?_
        obtain ⟨l,m,y⟩ := caller (e ▸ mine i)
        exact inside (m.trans (congrArg some (inj _ _ (y.symm.trans e)))) one
      · exact .inr (still fun h => one (List.nodup_cons.mp h).2).2
    · simp only [e,ite_false] at last
      rw [only_append,only_other e,List.append_assoc]
      exact deep last

/-! ### Two contracts, one of which moves a quantity of the other

A pool mints and burns the shares, and the token holds their supply. `i` is the contract that asks, `j` the one that is asked, and
`N` the quantity of `j`. -/

/-- The arguments of a request. -/
def Request.args : Request → List Nat
  | .call _ _ _ args _ => args
  | .send .. | .create .. => []

/-- How the requests to the contract at `to` move a quantity from `n` to `m`, one after the other. `Moves` says what a method with
these arguments and results does to it, and `G` is known of it after each of them. -/
def Moved {α σ : Type} (to : Nat) (Moves : String → List Nat → List Nat → α → α → Prop) (G : α → Prop) : List (Asked σ) → α → α → Prop
  | [], n, m => m = n
  | x :: xs, n, m => if x.request.to = some to
      then ∃ vs k, x.reply = .returned vs ∧ Moves x.request.method x.request.args vs n k ∧ G k ∧ Moved to Moves G xs k m
      else Moved to Moves G xs n m

variable [M : ∀ i, Model (p i)]

omit [DecidableEq ι] M in
/-- A request that leaves the quantity as it is, whoever gets it. -/
theorem Moved.skip {α σ : Type} {to : Nat} {Moves : String → List Nat → List Nat → α → α → Prop} {G : α → Prop} {x : Asked σ} {xs : List (Asked σ)} {n m : α}
    {P : Prop} (idle : ∀ vs k, Moves x.request.method x.request.args vs n k → k = n) (h : Moved to Moves G (x :: xs) n m)
    (go : Moved to Moves G xs n m → P) : P := by
  unfold Moved at h
  split at h
  · obtain ⟨vs,k,_,a,_,b⟩ := h; exact go (idle _ _ a ▸ b)
  · exact go h
omit [DecidableEq ι] M in
/-- A request to the contract with this quantity. -/
theorem Moved.take {α σ : Type} {to : Nat} {Moves : String → List Nat → List Nat → α → α → Prop} {G : α → Prop} {q : Request} {vs : List Nat}
    {between : Option (σ × σ)} {xs : List (Asked σ)} {n m : α}
    {P : Prop} (asked : q.to = some to) (h : Moved to Moves G (⟨q,.returned vs,between⟩ :: xs) n m)
    (go : ∀ k, Moves q.method q.args vs n k → G k → Moved to Moves G xs k m → P) : P := by
  unfold Moved at h
  rw [ite_eq_left asked] at h
  obtain ⟨vs',k,e,a,b,c⟩ := h
  cases e
  exact go k a b c

omit M in
theorem Turns.own (h : Turns p me them busy s cs ls t) : ∀ d ∈ cs, d.2.ctx.self = me d.1 := by
  induction h with
  | nil => nofun
  | cons i c _ fits _ _ _ _ _ _ ih ih' =>
    intro d m
    rcases List.mem_append.mp m with m | m
    · exact ih d m
    · rcases List.mem_cons.mp m with rfl | m
      · exact fits.self
      · exact ih' d m

omit [DecidableEq ι] in
/-- What `j` does in a part of the history. `Q` is what `i` asks for. -/
theorem follow {α : Type} {j : ι} {i₀ : Nat} {s t : State} {cs : List Call} {I : (M j).State → Prop} {N : (M j).State → α}
    {Moves : String → List Nat → List Nat → α → α → Prop} {G : α → Prop} {Q : Request → Prop}
    (free : ∀ a c m xs b, (M j).Valid a → (M j).Valid b → (M j).Step a c m xs b → c.sender ≠ i₀ → I a → I b ∧ N b = N a)
    (moves : ∀ a c q xs b vs, (M j).Valid a → (M j).Valid b → (M j).Answers a c (Request.method q) q.args xs b vs → c.sender = i₀ → Q q → I a →
      I b ∧ Moves q.method q.args vs (N a) (N b))
    {xs : List Act} (run : Worked (p j) (me j) i₀ xs s cs t) (valid : Valid (p j) s) (start : I ((M j).view s))
    (good : ∀ c ∈ cs, G (N ((M j).view c.result.state))) (asks : ∀ x ∈ xs, Q x.request) {σ : Type} (v : State → σ) :
    Valid (p j) t ∧ I ((M j).view t) ∧ Moved (me j) Moves G (xs.map (Act.seen v)) (N ((M j).view s)) (N ((M j).view t)) := by
  induction run with
  | nil => exact ⟨valid,start,rfl⟩
  | @other xs s t c cs fits free_ _ ih =>
    have ⟨after,step⟩ := fits.step valid
    have ⟨i1,same⟩ : I ((M j).view c.result.state) ∧ N ((M j).view c.result.state) = N ((M j).view s) := free_.elim
      (fun e => free _ _ _ _ _ ((M j).valid valid) ((M j).valid after) step e start) fun e => by rw [e]; exact ⟨start,rfl⟩
    have r := ih after i1 (fun d m => good d (List.mem_cons_of_mem _ m)) asks
    rwa [same] at r
  | @asked x xs s t c cs to fits e call _ ih =>
    have ⟨after,_⟩ := fits.step valid
    have ans := fits.answers valid
    have name : c.method = x.request.method := by rw [← Request.input_name,call.input]
    have args : c.input.args = x.request.args := by rw [← call.input]; cases x.request <;> rfl
    rw [name,args] at ans
    have ⟨i1,m1⟩ := moves _ _ _ _ _ _ ((M j).valid valid) ((M j).valid after) ans e (asks x List.mem_cons_self) start
    have ⟨a,b,m2⟩ := ih after i1 (fun d m => good d (List.mem_cons_of_mem _ m)) fun y m => asks y (List.mem_cons_of_mem _ m)
    refine ⟨a,b,?_⟩
    simp only [List.map_cons,Moved,Act.seen,to,ite_true]
    exact ⟨_,_,call.answer,m1,good c List.mem_cons_self,m2⟩

omit M in
/-- **What the call `c` of `i` asks `j` for, and what `j` has done meanwhile, belong together one by one.** `agree` is what `hearsAll` gives, so
    `i` reads what `j` has returned. -/
theorem Turns.worked {i j : ι} (agree : hearsAll (p i) (p j) = true) (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them) {a : State} {c : Call}
    (fits : c.Fits (p i) (me i) a) (h : Turns p me them busy s cs ls t) (first : busy.head? = some i) {xs : List Act}
    (heard : Paired p xs (ls.filter fun d => d.2.ctx.sender = me i)) (some_ : ∀ x ∈ xs, x ∈ c.acts) :
    Worked (p j) (me j) (me i) (xs.filter (·.request.to = some (me j))) (s j) (only j cs) (t j) := by
  induction h generalizing xs with
  | nil => cases heard; exact .nil _
  | @cons busy s t _ inner made _ _ k d still fits' _ caller meanwhile _ _ _ _ ih' =>
    have waits : i ∈ busy := List.mem_of_head? first
    have deep : ∀ {xs ds u}, Worked (p j) (me j) (me i) xs (t j) ds u → Worked (p j) (me j) (me i) xs (s j) (only j inner ++ ds) u :=
      meanwhile.idle inj mine (List.mem_cons_of_mem _ waits) fun e h => (List.nodup_cons.mp h).1 (Option.some.inj e ▸ waits)
    have to_ : ∀ {x : Act}, x.IsCall (p k) d → x.request.to = some (me k) := fun is => is.to.trans (congrArg some fits'.self)
    rw [only_append]
    by_cases from_ : d.ctx.sender = me i
    · simp only [List.filter_cons,from_,decide_true,ite_true] at heard
      cases heard with | @call x _ ys _ is rest =>
      have last := ih' first rest fun y m => some_ y (by simp [m])
      by_cases e : j = k
      · subst e
        simp only [ite_true] at last
        rw [only_same]
        refine deep ?_
        rw [meanwhile.waits j List.mem_cons_self]
        simp only [List.filter_cons,to_ is,decide_true,ite_true]
        exact .asked (to_ is) fits' from_ (is.same agree (K := fun _ => True) (enter_from trivial fits.goes.goes (fun _ _ _ => trivial) x (some_ x (by simp))) fits') last
      · simp only [e,ite_false] at last
        have other : ¬ some (me k) = some (me j) := fun h => e (inj _ _ (Option.some.inj h).symm)
        rw [only_other e]
        simp only [List.filter_cons,to_ is,other,decide_false,Bool.false_eq_true,ite_false]
        exact deep last
    · simp only [List.filter_cons,from_,decide_false,Bool.false_eq_true,ite_false] at heard
      have last := ih' first heard some_
      by_cases e : j = k
      · subst e
        simp only [ite_true] at last
        rw [only_same]
        refine deep ?_
        rw [meanwhile.waits j List.mem_cons_self]
        exact .other fits' (.inl from_) last
      · simp only [e,ite_false] at last
        rw [only_other e]
        exact deep last

omit M in
/-- The same for a call and what belongs to it in a history. -/
theorem Turns.heard {i j : ι} (agree : hearsAll (p i) (p j) = true) (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them) {a : State} {c : Call}
    (fits : c.Fits (p i) (me i) a) (h : Turns p me them (i :: busy) s cs ls t) (heard : Matched p them (me i) c ls) :
    Worked (p j) (me j) (me i) (c.acts.filter (·.request.to = some (me j))) (s j) (only j cs) (t j) := by
  have all := h.worked (j := j) agree inj mine fits rfl heard fun x m => (List.mem_filter.mp m).1
  rwa [List.filter_filter,List.filter_congr (q := fun x => decide (x.request.to = some (me j))) fun x _ => by
    by_cases e : x.request.to = some (me j)
    · simp only [e,decide_true,Bool.true_and]; simpa using mine j
    · simp [e]] at all

/-- Requests to others do not count. -/
theorem Moved.filter {α σ : Type} {to : Nat} {Moves : String → List Nat → List Nat → α → α → Prop} {G : α → Prop} {v : State → σ} :
    ∀ {xs : List Act} {n m : α}, Moved to Moves G ((xs.filter (·.request.to = some to)).map (Act.seen v)) n m → Moved to Moves G (xs.map (Act.seen v)) n m
  | [], _, _, h => h
  | x :: xs, n, m, h => by
    by_cases e : x.request.to = some to
    · simp only [List.filter_cons,e,decide_true,ite_true,List.map_cons,Moved,Act.seen] at h ⊢
      obtain ⟨vs,k,a,b,c,d⟩ := h
      exact ⟨vs,k,a,b,c,Moved.filter d⟩
    · simp only [List.filter_cons,e,decide_false,Bool.false_eq_true,ite_false,List.map_cons,Moved,Act.seen] at h ⊢
      exact Moved.filter h

theorem Turns.coupled {α : Type} {i j : ι} (ne : i ≠ j) (agree : hearsAll (p i) (p j) = true) (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them)
    {I : (M j).State → Prop} {N : (M j).State → α} {Moves : String → List Nat → List Nat → α → α → Prop} {G : α → Prop} {Q : Request → Prop}
    {W : Ctx → String → Prop} {J : (M i).State → Prop} {R : (M i).State → α → (M i).State → α → Prop}
    (free : ∀ a c m xs b, (M j).Valid a → (M j).Valid b → (M j).Step a c m xs b → c.sender ≠ me i → I a → I b ∧ N b = N a)
    (moves : ∀ a c q xs b vs, (M j).Valid a → (M j).Valid b → (M j).Answers a c (Request.method q) q.args xs b vs → c.sender = me i → Q q → I a →
      I b ∧ Moves q.method q.args vs (N a) (N b))
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → W c m → J a → ∀ x ∈ xs, Q x.request)
    (lead : ∀ a c m xs b n n', (M i).Valid a → (M i).Valid b → c.Real → (M i).Step a c m xs b → W c m → J a → G n → G n' →
      Moved (me j) Moves G xs n n' → J b ∧ R a n b n')
    (refl : ∀ a n, R a n a n) (trans : ∀ a n b m d k, G n → G m → G k → R a n b m → R b m d k → R a n d k)
    (h : Turns p me them busy s cs ls t) (out : i ∉ busy) (vi : Valid (p i) (s i)) (vj : Valid (p j) (s j))
    (wi : ∀ c ∈ only i cs, W c.ctx c.method) (gj : ∀ c ∈ only j cs, G (N ((M j).view c.result.state)))
    (i0 : I ((M j).view (s j))) (j0 : J ((M i).view (s i))) (g0 : G (N ((M j).view (s j)))) :
    (Valid (p i) (t i) ∧ Valid (p j) (t j)) ∧ (I ((M j).view (t j)) ∧ J ((M i).view (t i)) ∧ G (N ((M j).view (t j)))) ∧
      R ((M i).view (s i)) (N ((M j).view (s j))) ((M i).view (t i)) (N ((M j).view (t j))) := by
  induction h with
  | nil => exact ⟨⟨vi,vj⟩,⟨i0,j0,g0⟩,refl _ _⟩
  | @cons busy s t u inner _ rest _ k c _ fits _ caller meanwhile _ matched _ ih ih' =>
    have wi' : ∀ d ∈ only i inner ++ only i ((k,c) :: rest), W d.ctx d.method := by simpa only [only_append] using wi
    have gj' : ∀ d ∈ only j inner ++ only j ((k,c) :: rest), G (N ((M j).view d.result.state)) := by simpa only [only_append] using gj
    simp only [List.forall_mem_append] at wi' gj'
    by_cases e : k = i
    · subst e
      rw [only_same,List.forall_mem_cons] at wi'
      rw [only_other (Ne.symm ne)] at gj'
      have ⟨after,step⟩ := fits.step vi
      have q := asks _ _ _ _ _ ((M k).valid vi) ((M k).valid after) step wi'.2.1 j0
      have ⟨vj1,i1,moved⟩ := follow (Q := Q) free moves (meanwhile.heard agree inj mine fits matched) vj i0 gj'.1
        (fun x m => q (x.seen (M k).view) (List.mem_map.mpr ⟨x,(List.mem_filter.mp m).1,rfl⟩)) (M k).view
      have moved := Moved.filter moved
      have g1 : G (N ((M j).view (t j))) := by
        have last : ∀ {a b : State} {ds : List Call}, Run (p j) (me j) a ds b → G (N ((M j).view a)) → (∀ d ∈ ds, G (N ((M j).view d.result.state))) →
            G (N ((M j).view b)) := by
          intro a b ds r
          induction r with
          | nil => exact fun g _ => g
          | cons _ _ ih => exact fun _ g => ih (g _ List.mem_cons_self) fun d m => g d (List.mem_cons_of_mem _ m)
        exact last (meanwhile.run j) g0 gj'.1
      have ⟨j1,r1⟩ := lead _ _ _ _ _ _ _ ((M k).valid vi) ((M k).valid after) fits.real step wi'.2.1 j0 g0 g1 moved
      have nj : ¬ j = k := Ne.symm ne
      have go := ih' out
      simp only [ite_true,nj,ite_false] at go
      have ⟨a,b,r2⟩ := go after vj1 wi'.2.2 gj'.2 i1 j1 g1
      exact ⟨a,b,trans _ _ _ _ _ _ g0 g1 b.2.2 r1 r2⟩
    · rw [only_other (Ne.symm e)] at wi'
      have ni : ¬ i = k := Ne.symm e
      have ⟨⟨vi1,vj1⟩,⟨i1,j1,g1⟩,r1⟩ := ih (by simp [ni,out]) vi vj wi'.1 gj'.1 i0 j0 g0
      have go := ih' out
      by_cases f : k = j
      · subst f
        rw [only_same,List.forall_mem_cons] at gj'
        have quiet := meanwhile.waits k List.mem_cons_self
        have ⟨after,step⟩ := fits.step vj
        have other : c.ctx.sender ≠ me i := fun x => by
          obtain ⟨l,m,y⟩ := caller (x ▸ mine i)
          have := inj _ _ (x.symm.trans y)
          subst this
          cases busy with
          | nil => cases m
          | cons b bs => cases m; exact out List.mem_cons_self
        have ⟨i2,same⟩ := free _ _ _ _ _ ((M k).valid vj) ((M k).valid after) step other i0
        simp only [ni,ite_true,ite_false] at go
        rw [quiet] at r1
        have ⟨a,b,r2⟩ := go vi1 after wi'.2 gj'.2.2 i2 j1 gj'.2.1
        refine ⟨a,b,?_⟩
        rw [same] at r2
        exact trans _ _ _ _ _ _ g0 g0 b.2.2 r1 r2
      · have nj : ¬ j = k := Ne.symm f
        rw [only_other nj] at gj'
        simp only [ni,nj,ite_false] at go
        have ⟨a,b,r2⟩ := go vi1 vj1 wi'.2 gj'.2 i1 j1 g1
        exact ⟨a,b,trans _ _ _ _ _ _ g0 g1 b.2.2 r1 r2⟩

end

variable {p : ι → Core.Spec}

/-- Several contracts from their creation to some moment. -/
@[takes_for_granted "block times never decrease, and no transaction is sent from the address of one of these contracts (an account that delegates to the code of one by EIP-7702 is none of them, and nothing is said about it)"]
structure Together (p : ι → Core.Spec) [Family p] where
  /-- The creation of each one. Constructors call nobody, so their order does not matter. -/
  birth : ∀ i, {l : Life (p i) // l.calls = []}
  apart : ∀ i j, (birth i).1.me = (birth j).1.me → i = j
  /-- All calls that succeeded, also those between the contracts. A call stands behind everything that happened while it waited. -/
  calls : List (ι × Call)
  state : ι → State
  turns : ∃ outer, Turns p (fun i => (birth i).1.me) ((Family.members p).map fun i => (birth i).1.me) []
    (fun i => (birth i).1.first.state) calls outer state
  /-- The time never goes back. A contract can be created after calls to another one. -/
  ordered : (calls.map (·.2.ctx.time)).Pairwise (· ≤ ·)
  created : ∀ d ∈ calls, (birth d.1).1.creator.time ≤ d.2.ctx.time

namespace Together
variable [Family p]

abbrev me (h : Together p) (i : ι) : Nat := (h.birth i).1.me
/-- The addresses of the contracts. -/
abbrev family (h : Together p) : List Nat := (Family.members p).map h.me

/-- The life of one of them, for theorems about this contract alone. -/
def life (h : Together p) (i : ι) : Life (p i) :=
  let b := (h.birth i).1
  ⟨b.me,b.creator,b.args,b.first,b.born,only i h.calls,h.state i,h.turns.elim fun _ turns => turns.run i,by
    refine List.pairwise_cons.mpr ⟨fun n m => ?_,h.ordered.sublist (only_times i h.calls)⟩
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
    exact h.created (i,c) (mem_only.mp k)⟩

/-- Nobody comes in while one of them waits: for a contract without a lock that is an assumption, see `Turns`. -/
theorem uninterrupted (h : Together p) (i : ι) : (h.life i).uninterrupted := fun _ m => h.turns.elim fun _ turns => turns.alone _ (mem_only.mp m)

theorem me_inj (h : Together p) {i j : ι} (e : h.me i = h.me j) : i = j := h.apart i j e

theorem mem_family (h : Together p) (i : ι) : h.me i ∈ h.family := List.mem_map.mpr ⟨i,Family.complete i,rfl⟩

/-- `h ≤ g`: `g` is the same history at the same or a later moment. **Both moments lie between two calls from outside**, so none of
    the contracts is in the middle of a call. A theorem about them says nothing about what somebody reads during a call. In
    `add_liquidity` of a pool the new shares exist while the pool still has its old reserves, and a contract that reads the price of a
    share at that point sees a wrong one (read-only reentrancy). -/
instance : LE (Together p) := ⟨fun h g => h.birth = g.birth ∧ ∃ cs outer, g.calls = h.calls ++ cs ∧ Turns p h.me h.family [] h.state cs outer g.state⟩

theorem le_refl (h : Together p) : h ≤ h := ⟨rfl,[],[],by simp,.nil _⟩

theorem le_trans {h g k : Together p} (a : h ≤ g) (b : g ≤ k) : h ≤ k := by
  obtain ⟨e,cs,_,x,s⟩ := a; obtain ⟨f,ds,_,y,t⟩ := b
  have same : g.me = h.me := by funext i; simp only [me,e]
  have same' : g.family = h.family := by simp only [family,same]
  rw [same,same'] at t
  exact ⟨e.trans f,cs ++ ds,_,by simp [x,y],s.append t⟩

/-- The calls from `h` to the later moment `g`. -/
def since (g h : Together p) : List (ι × Call) := g.calls.drop h.calls.length

/-- The group without the contracts themselves, which are never members. -/
def outside (h : Together p) (G : Group) : Group := G.filter (· ∉ h.family)
/-- The calls of everybody else. What the contracts ask each other is not among them: it belongs to the call from outside that
    led to it. -/
def others (h : Together p) (G : Group) : List (ι × Call) :=
  h.calls.filter fun d => d.2.ctx.sender ∉ h.outside G ∧ d.2.ctx.sender ∉ h.family
/-- What the group has gained over all contracts, less the ether with which members have created them. -/
def gain (h : Together p) (G : Group) (token : Address) : Int :=
  Spec.gain (h.outside G) token (h.calls.map (·.2)) - ((Family.members p).map fun i => paidIn (h.outside G) token (h.life i).creator).sum

/-- The gain in one contract after the other, each of them counted in its own life. -/
theorem gain_sum (h : Together p) (G : Group) (token : Address) :
    h.gain G token = ((Family.members p).map fun i => Spec.gain (h.outside G) token (h.life i).calls - paidIn (h.outside G) token (h.life i).creator).sum := by
  have less (a b : ι → Int) : ∀ is : List ι, (is.map fun i => a i - b i).sum = (is.map a).sum - (is.map b).sum := by
    intro is; induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [less]; refine congrArg (· - _) ?_
  have one (c : ι × Call) (f : Call → Int) : ∀ is : List ι, is.Nodup → c.1 ∈ is →
      (is.map fun i => if c.1 = i then f c.2 else 0).sum = f c.2 := by
    intro is
    induction is with
    | nil => intro _ m; cases m
    | cons i is ih =>
      intro nd m
      have ⟨no,nd⟩ := List.nodup_cons.mp nd
      by_cases e : c.1 = i
      · have rest : ∀ js : List ι, c.1 ∉ js → (js.map fun i => if c.1 = i then f c.2 else 0).sum = 0 := by
          intro js
          induction js with
          | nil => intro _; rfl
          | cons j js ih => intro n; simp only [List.mem_cons,not_or] at n; simp [n.1,ih n.2]
        rw [List.map_cons,List.sum_cons,rest is (e ▸ no),ite_eq_left e,Int.add_zero]
      · simp only [List.map_cons,List.sum_cons,e,ite_false,Int.zero_add]
        exact ih nd ((List.mem_cons.mp m).resolve_left e)
  have add (a b : ι → Int) : ∀ is : List ι, (is.map fun i => a i + b i).sum = (is.map a).sum + (is.map b).sum := by
    intro is; induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  show Spec.gain _ _ _ = (_ : List Int).sum
  simp only [life]
  generalize h.calls = cs
  unfold Spec.gain
  induction cs with
  | nil =>
    have : ∀ is : List ι, (is.map fun _ => (0 : Int)).sum = 0 := by intro is; induction is <;> simp_all
    simpa [only] using (this _).symm
  | cons c cs ih =>
    have split (i : ι) : ((only i (c :: cs)).map (Call.gain (h.outside G) token)).sum =
        (if c.1 = i then Call.gain (h.outside G) token c.2 else 0) + ((only i cs).map (Call.gain (h.outside G) token)).sum := by
      by_cases e : c.1 = i <;> simp [only,e]
    simp only [split,add,List.map_cons,List.sum_cons,ih]
    rw [one c _ _ (Family.once (p := p)) (Family.complete c.1)]

variable [M : ∀ i, Model (p i)]

/-- What happened to one contract between two moments, for theorems about this contract alone. -/
theorem between {h g : Together p} (later : h ≤ g) (i : ι) :
    (M i).History (h.life i).now ((only i (g.since h)).map (Call.turn (M := M i))) (g.life i).now := by
  obtain ⟨_,cs,_,e,turns⟩ := later
  have : g.since h = cs := by simp [since,e]
  rw [this]
  exact ((turns.run i).history (M := M i) ((h.life i).run.history (M := M i) (h.life i).birth.1).1).2

/-- The rule for claims about several contracts. `I i` is a claim about the contract `i`, and `Q i` says what it asks others. For a
    call that comes from the contract `j` the proof may use `Q j`, and so `j` cannot do more to the others than its source says.
    `W` is known of all calls between the two moments. -/
theorem keeps {h g : Together p} (later : h ≤ g) {W : ι → Ctx → String → Prop} {Q : ι → Request → Prop} {I : ∀ i, (M i).State → Prop}
    (known : ∀ d ∈ g.since h, W d.1 d.2.ctx d.2.method)
    (each : ∀ i a c m xs b, (M i).Valid a → (M i).Valid b → c.Real → c.self = h.me i → (M i).Step a c m xs b → W i c m →
      (c.sender ∈ h.family → ∃ j q, c.sender = h.me j ∧ Q j q ∧ q.to = some c.self ∧ q.paid = c.value ∧ q.method = m) →
      I i a → I i b ∧ ∀ x ∈ xs, Q i x.request)
    (start : ∀ i, I i (h.life i).now) (agree : ∀ j i, hearsAll (p j) (p i) = true := by intro j i; cases j <;> cases i <;> hears) :
    ∀ i, I i (g.life i).now := by
  obtain ⟨_,cs,_,e,turns⟩ := later
  have known : ∀ d ∈ cs, W d.1 d.2.ctx d.2.method := by simpa [since,e] using known
  have all := turns.keeps (W := fun i c => W i c.ctx c.method) (Q := fun i x => Q i x.request ∧ x.request.From (fun _ => True) (asks (p i)) (pays (p i)))
    (I := fun i s => Spec.Valid (p i) s ∧ I i ((M i).view s))
    (fun i s c w fits by_ start => by
      have ⟨valid,step⟩ := fits.step start.1
      have ⟨last,asks⟩ := each i _ _ _ _ _ ((M i).valid start.1) ((M i).valid valid) fits.real fits.self step w (fun m => by
        obtain ⟨j,x,s,q,y⟩ := by_ m
        exact ⟨j,x.request,s,q.1,y.to,y.ether,by rw [← Request.input_name,y.named (agree j i) q.2 fits]⟩) start.2
      exact ⟨⟨valid,last⟩,fun x m => ⟨asks _ (List.mem_map.mpr ⟨x,m,rfl⟩),enter_from trivial fits.goes.goes (fun _ _ _ => trivial) x m⟩⟩)
    known (fun j e => by cases e) (fun i => ⟨((h.life i).run.history (h.life i).birth.1).1,start i⟩)
  exact fun i => (all i).2

/-- The rule for a quantity `N` of the contract `j` that moves only when the contract `i` asks for it, such as the supply of the shares
of a pool. `R` relates the state of `i` and this quantity at the two moments.
* `free`: calls of `j` by anybody else leave it as it is.
* `moves`: what a call by `i` does to it, by method, arguments and results.
* `asks`: what `i` asks others for.
* `lead`: a call of `i` keeps the relation, if the quantity has moved as its requests say.
* `quiet` and `good` are premises about every call between the two moments: `W` about those of `i`, and `G` about the quantity after
  each call of `j`. -/
theorem coupled {h g : Together p} (later : h ≤ g) {α : Type} {i j : ι} (ne : i ≠ j)
    {I : (M j).State → Prop} {N : (M j).State → α} {Moves : String → List Nat → List Nat → α → α → Prop} {G : α → Prop} {Q : Request → Prop}
    {W : Ctx → String → Prop} {J : (M i).State → Prop} {R : (M i).State → α → (M i).State → α → Prop}
    (quiet : ∀ c ∈ only i (g.since h), W c.ctx c.method) (good : ∀ c ∈ only j (g.since h), G (N ((M j).view c.result.state)))
    (free : ∀ a c m xs b, (M j).Valid a → (M j).Valid b → (M j).Step a c m xs b → c.sender ≠ h.me i → I a → I b ∧ N b = N a)
    (moves : ∀ a c q xs b vs, (M j).Valid a → (M j).Valid b → (M j).Answers a c (Request.method q) q.args xs b vs → c.sender = h.me i → Q q → I a →
      I b ∧ Moves q.method q.args vs (N a) (N b))
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → W c m → J a → ∀ x ∈ xs, Q x.request)
    (lead : ∀ a c m xs b n n', (M i).Valid a → (M i).Valid b → c.Real → (M i).Step a c m xs b → W c m → J a → G n → G n' →
      Moved (h.me j) Moves G xs n n' → J b ∧ R a n b n')
    (refl : ∀ a n, R a n a n) (trans : ∀ a n b m d k, G n → G m → G k → R a n b m → R b m d k → R a n d k)
    (i0 : I (h.life j).now) (j0 : J (h.life i).now) (g0 : G (N (h.life j).now)) (agree : hearsAll (p i) (p j) = true := by hears) :
    R (h.life i).now (N (h.life j).now) (g.life i).now (N (g.life j).now) := by
  obtain ⟨_,cs,_,e,turns⟩ := later
  have same : g.since h = cs := by simp [since,e]
  rw [same] at quiet good
  have valid (i : ι) : Spec.Valid (p i) (h.state i) := ((h.life i).run.history (M := M i) ((h.life i).birth (M := M i)).1).1
  exact (turns.coupled ne agree (fun _ _ => h.me_inj) h.mem_family free moves asks lead refl trans nofun (valid i) (valid j) quiet good i0 j0 g0).2.2

end Together
end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Elab Command

/-- The name of a method that a contract asks for, where the request is written out. -/
simproc_decl plain_name (Spec.Signature.plain _) := fun e => do
  let sig ← Meta.whnfR (← instantiateMVars e.appArg!)
  if sig.hasFVar || sig.hasMVar || !sig.isAppOfArity ``Spec.Signature.mk 6 then return .continue
  let name ← Meta.whnfR (sig.getArg! 0)
  let some word := (match name with | .lit (.strVal w) => some w | _ => none) | return .continue
  let same ← (computed (← Meta.mkDecide (← Meta.mkEq e (toExpr word)))).run'
  return .done {expr := toExpr word, proof? := some (← Meta.mkAppM ``of_decide_eq_true #[same])}

/-- Reads from `h : Moved …` how the requests move the quantity. The names in brackets are the definition of the moves and what says
which contract is asked. -/
syntax "follow_requests " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| follow_requests $h:ident [$ls,*]) => `(tactic| (
      repeat first
        | (refine Spec.Moved.take ?_ $h ?_
           focus (simp [Spec.Request.to,$ls,*]; done)
           clear $h
           simp only [Spec.Request.method,Spec.Request.args,plain_name,$ls,*]
           intro k moved good $h:ident
           simp at moved)
        | (refine Spec.Moved.skip ?_ $h ?_
           focus (intro vs k; simp [Spec.Request.method,plain_name,$ls,*]; done)
           clear $h
           intro $h:ident)
      unfold Spec.Moved at $h:ident))

end Hence.Core.Theory
