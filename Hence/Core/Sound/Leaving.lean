import Hence.Core.Sound.Versions

/-! Every call into a contract that can be replaced, whatever comes after it. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

section
variable {P : Package} [H : Hash] {asked : List Bytes} {me : Address} {j k : State} {f : Frame} {a : Outcome}
  {s t : Spec.State}

omit H in
/-- A successful call without calls of its own is one step of the specification. -/
theorem step_of {p : Core.Spec} {c : Spec.Ctx} {i : Spec.Input} {r : Spec.Outcome} (h : p = P.spec)
    (flow : (p.enter s c i).Permits [] (.success r)) {now : Nat} (real : Genuine me now c) :
    P.Moves me now none s r.state := by
  subst h
  obtain ⟨g,e,rfl⟩ := flow
  rw [Exec.after_nil] at e
  exact .step c i real (by change P.Runs me now (P.spec.enter s c i) r; rw [Option.some.inj e]; exact .done r) (.refl _ _)

omit H in
theorem genuine (own : f.owner = me) (sane : Sane j f) : Genuine me (blockTime j) (ctx j f) := by
  subst own
  exact ⟨rfl,f.sender.isLt,sane.value,Nat.lt_of_le_of_lt (le_supply _ _) sane.ether,rfl,j.ledger.state.timestamp.isLt⟩

theorem meets_moves (own : f.owner = me) (sane : Sane j f) (h : P.Meets asked j f s a t) :
    P.Moves me (blockTime j) none s t := by
  cases h with
  | short | static | failed => exact .refl _ _
  | done r flow => exact step_of rfl flow (genuine own sane)

theorem passes_moves (own : f.owner = me) (sane : Sane j f) (h : P.Passes asked j f s a t) :
    P.Moves me (blockTime j) none s t := by
  cases h with
  | short | late | deep | static | failed => exact .refl _ _
  | done r flow => exact step_of rfl flow (genuine own sane)

/-- No call of the version changes a table that its methods do not write. -/
theorem passes_still {T : String} (still : P.spec.spares T = true) (h : P.Passes asked j f s a t) : t T = s T := by
  cases h with
  | short | late | deep | static | failed => rfl
  | done r flow =>
    obtain ⟨g,e,rfl⟩ := flow
    rw [Exec.after_nil] at e
    have := Spec.enter_still (c := ctx j f) (s := s) (i := Abi.input P.spec f.data) still
    rw [Option.some.inj e] at this
    exact this

omit H in
theorem account_ledger {V : Bytes} (same : k.ledger = j.ledger) : account me (install me V k) = account me (install me V j) := by
  unfold account install blockTime
  rw [same]

omit H in
theorem account_rests {V : Bytes} (r : Rests me j k) :
    ∃ v, account me (install me V k) = (account me (install me V j)).credit v := by
  obtain ⟨v,e⟩ := r.account
  exact ⟨v,by rw [account_install,account_install,e]; rfl⟩

theorem at_rests {x y : Account} (h : P.At asked x (.idle s)) (r : ∃ v, y = x.credit v) : P.At asked y (.idle s) := by
  obtain ⟨v,rfl⟩ := r
  exact ⟨h.code,h.words,h.brief,h.phase⟩

end

theorem find_same {α : Type} {p q : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.find?_cons,List.find?_cons,h x List.mem_cons_self,find_same fun y m => h y (List.mem_cons_of_mem _ m)]

/-- The arguments of a method that takes one address. -/
theorem address_args {ins : List Spec.Slot} (e : ins = [{name := "next", ty := .address, wire := .address}]) (data : Bytes) :
    Abi.values (Spec.flat ins) (Abi.head data 1) = [EVM.read 32 (data.drop 4)] := by
  subst e; rfl

/-- A successful call of the method that upgrades names one address, and its caller is the authority. -/
theorem upgrade_called {P : Package} {g : Spec.Upgradeable} {n cost steps at_ : Nat} {ts : List String}
    (ok : arrives P g.signature at_ cost steps = true)
    (entry : P.spec.methods.find? (·.canonical == g.signature) = some (g.entry n)) (closed : g.who.within ts = true)
    {data : Bytes} {c : Spec.Ctx} {s : Spec.State} {r : Spec.Outcome} (chosen : Selects data g.signature)
    (flow : (P.spec.enter s c (Abi.input P.spec data)).Permits [] (.success r)) :
    ∃ x : Address, Abi.input P.spec data = .method g.signature [x.val] ∧ nextWord data = x.val ∧ 36 ≤ data.length ∧
      g.Allows s c ∧ r = ⟨s.update [⟨Spec.seat,[],.set (Spec.seated n x.val)⟩],[],[]⟩ := by
  simp only [arrives,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne] at ok
  have apart_ := ok.1.2
  have name : (g.entry n).canonical = g.signature := by simpa using List.find?_some entry
  have target : Abi.target P.spec data = some (g.entry n) := by
    unfold Abi.target
    rw [ite_eq_right chosen.1,← entry]
    refine find_same fun m mem => ?_
    rw [← chosen.2]
    by_cases e : m.canonical = g.signature
    · simp [e]
    · have := (apart_ m mem).resolve_left e
      simp [e,this]
  obtain ⟨g',eq,done⟩ := flow
  rw [Exec.after_nil] at eq
  cases eq
  have some_ : data ≠ [] := by rintro rfl; exact chosen.1 (by decide)
  unfold Abi.input at done ⊢
  rw [ite_eq_right some_,target] at done ⊢
  dsimp only at done ⊢
  have words : Abi.words (g.entry n).inputs = 1 := rfl
  rw [words] at done ⊢
  split at done
  · contradiction
  next long =>
  rw [ite_eq_right long]
  have args : Abi.values (Spec.flat (g.entry n).inputs) (Abi.head data 1) = [nextWord data] := address_args rfl data
  rw [args,name] at done ⊢
  generalize nextWord data = w at done ⊢
  obtain ⟨x,e,small,allowed,result⟩ := Spec.entry_success entry closed done
  obtain rfl : w = x := List.head_eq_of_cons_eq e
  exact ⟨⟨w,small⟩,rfl,rfl,by omega,allowed,result⟩

theorem at_of_ready {P : Package} [H : Hash] {asked : List Bytes} {me : Address} {J : State} {s : Spec.State}
    (free : P.guard = none) (r : P.Ready asked me J s) : P.At asked (account me J) (.idle s) :=
  ⟨r.code,r.words,r.brief,by unfold Package.lock; rw [free],r.stands,r.valid⟩

theorem seated_shift {n x : Nat} (small : x < 2^160) : Spec.seated n x >>> 160 = n := by
  unfold Spec.seated
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm,Nat.mul_add_div (Nat.two_pow_pos 160),Nat.div_eq_of_lt small,Nat.add_zero]

theorem seated_address {n : Nat} (x : Address) : (Fin.ofNat (2^160) (Spec.seated n x.val) : Address) = x := by
  apply Fin.ext
  change Spec.seated n x.val % 2^160 = x.val
  unfold Spec.seated
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.isLt]

variable [H : Hash] {B : Replaceable} {asked : List Bytes} {me x : Address} {j k : State} {f : Frame} {a : Outcome}
  {s : Spec.State}

omit H in
theorem seat_written {v : Nat} : s.update [⟨Spec.seat,[],.set v⟩] Spec.seat [] = v := by
  unfold Spec.State.update
  simp [Spec.deltas,Spec.result,Spec.assigned]

omit H in
theorem _root_.Hence.Core.Replaceable.Checked.solid (h : B.Checked) : B.code ≠ [] := by
  intro e
  have := h.fronts.real.dests 56 List.mem_cons_self
  rw [e] at this
  cases this

/-- The first version answers by itself, or it arrives at the place where it hands over. -/
theorem _root_.Hence.Core.Replaceable.Checked.opening (h : B.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H B.old.layout.fieldBits asked)
    (at_ : B.At asked me j (.first s)) :
    (∃ a t, run j f = some a ∧ B.old.Meets asked j f s a t ∧ (Selects f.data B.sig → a.exit.success = false) ∧
      B.old.At asked (account me (install me B.old.runtime a.pending)) (.idle t)) ∨
    ∃ (q : Process) (x : Address), Steps (start j f) q ∧ q.cpu.pc = 59 ∧ q.cpu.stack.length ≤ 1000 ∧ f.gas ≤ q.env.gas + B.cost ∧
      Selects f.data B.sig ∧ Abi.input B.old.spec f.data = .method B.sig [x.val] ∧ nextWord f.data = x.val ∧
      36 ≤ f.data.length ∧ B.gate.Allows s (ctx j f) ∧ q.journal.ledger.state.logs = j.ledger.state.logs ∧
      _root_.Hence.Core.Kept f.owner (install me B.old.runtime j) (install me B.old.runtime q.journal) ∧
      B.old.At asked (account me (install me B.old.runtime q.journal)) (.idle (s.update [⟨Spec.seat,[],.set (Spec.seated B.number x.val)⟩])) := by
  obtain ⟨code,tick,at_⟩ := at_
  obtain ⟨steps,arrive⟩ := h.arrives
  have start_ : B.old.Ready asked me (install me B.old.runtime j) s :=
    ⟨at_.code,at_.phase.2.1,at_.phase.2.2,at_.words,at_.brief,tick⟩
  have entry : Seen B.old.runtime (headPlaces ++ bodyPlaces B.old.runtime) (start j f).cpu.pc :=
    .inl (List.mem_append_left _ List.mem_cons_self)
  have image_ : image (start j f) = B.code := by
    change j.ledger.code f.codeAt = _; rw [own.2]; exact code
  have hashes : ∀ b ∈ hashed (install me B.old.runtime j) (start (install me B.old.runtime j) f), b ∈ asked := by
    have := twin_hashed (me := me) h.fronts.whole (fun i m => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact .inr h.fronts.wards.1
      · exact .inl h.fronts.wards.2) (p := start j f) image_ entry j (install me B.old.runtime j)
    have same : host me B.old.runtime (start j f) = start (install me B.old.runtime j) f := by
      unfold host Execution.start
      rw [← own.2]
    rw [same] at this
    exact fun b m => known b (this b m)
  have phys : Physical me f := ⟨own.1,own.2,native,sane.gas,sane.value,sane.data⟩
  have arrived {q : Process} {d : Bytes} {left : Nat} (go : Steps (start (install me B.old.runtime j) f) (host me B.old.runtime q))
      (stop : step (host me B.old.runtime q) = .halt (.returned d) left) :=
    arrives_sound arrive h.runtime.size start_ phys sane.ether hashes go stop
  obtain ⟨o,t,meets,ready,ends⟩ := h.fronts.call h.runtime own native sane code tick at_ known safe
  rcases ends with ⟨q,e,left,go,stop,out,honest⟩ | ⟨q,go,pc,go',stop',out⟩
  · -- The first version has answered by itself.
    have ran := go.run (by rw [own.2]; exact native) stop
    generalize mine : close j q e left = a at ran out
    subst out
    have codes : a.pending.ledger.code = j.ledger.code := run_code ran
    refine .inl ⟨a,t,ran,meets_real own.1 code ((congrFun codes me).trans code) meets,fun chosen => ?_,
      at_of_ready h.fronts.free ready⟩
    cases good : a.exit.success with
    | false => rfl
    | true =>
      exfalso
      rw [← mine] at good
      have good : e.success = true := good
      obtain ⟨ne,go',stop'⟩ := honest good
      cases e <;> first | cases good | skip
      have := arrived go' stop'
      rw [ite_eq_left chosen] at this
      exact ne this.1
  -- It has handed over.
  have there := arrived go' stop'
  have chosen : Selects f.data B.sig := by
    by_cases c : Selects f.data B.sig
    · exact c
    · rw [ite_eq_right c] at there; exact absurd pc there
  rw [ite_eq_left chosen] at there
  obtain ⟨_,stack,paid⟩ := there
  subst out
  obtain ⟨r,flow,rfl,logs,kept⟩ : ∃ r, (B.old.spec.enter s (ctx j f) (Abi.input B.old.spec f.data)).Permits [] (.success r) ∧
      t = r.state ∧ q.journal.ledger.state.logs = j.ledger.state.logs ++ r.logs.map (Abi.log B.old.spec f.owner.val) ∧
      _root_.Hence.Core.Kept f.owner (install me B.old.runtime j) (install me B.old.runtime q.journal) := by
    cases meets with
    | short _ out => cases congrArg Attempt.exit out
    | static _ _ out => cases congrArg Attempt.exit out
    | failed _ _ exit => cases exit
    | done r flow _ logs _ kept => exact ⟨r,flow,rfl,logs,kept⟩
  obtain ⟨x,input,word,long,allowed,rfl⟩ := upgrade_called arrive h.entry h.who chosen flow
  exact .inr ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,logs.trans (by simp),kept,at_of_ready h.fronts.free ready⟩

/-- An address without code never takes over. -/
theorem nobody {R : Bytes} {n G : Nat} {K : State} {b : Outcome} (F : Fronts B.old R n)
    (at_ : B.old.At asked (account me (install me B.old.runtime (lentWorld K x)))
      (.idle (s.update [⟨Spec.seat,[],.set (Spec.seated n x.val)⟩])))
    (empty : K.ledger.code x = []) (child : run (lentWorld K x) (relayed f x (handed f.data) G) = some b) (D : Bytes) :
    (settled n me b.exit.success (returned K x b) D).success = false := by
  have stop := step_empty (p := start (lentWorld K x) (relayed f x (handed f.data) G)) empty
  have := (run_eval child).symm.trans (halt stop _)
  cases this
  have seat : seatOf (returned K x (close (lentWorld K x)
      (start (lentWorld K x) (relayed f x (handed f.data) G)) (.returned [])
      (start (lentWorld K x) (relayed f x (handed f.data) G)).env.gas)) me = Spec.seated n x.val := by
    have := F.word at_
    rw [seat_written] at this
    exact this
  unfold settled
  rw [ite_eq_right (fun ⟨_,more⟩ => by
    have more : n < _ := more
    rw [seat,seated_shift x.isLt] at more
    exact Nat.lt_irrefl _ more)]
  rfl

/-- A call while this version runs. -/
theorem _root_.Hence.Core.Replaceable.Checked.first (h : B.Checked) (own : Own me f) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H B.old.layout.fieldBits asked)
    (ran : run j f = some a) (at_ : B.At asked me j (.first s)) :
    ∃ t, B.At asked me a.pending t ∧ B.Later me (blockTime j) (.first s) t ∧ B.Does asked j f a (.first s) t := by
  have native : precompile me = false := own.2 ▸ run_native ran
  have time : blockTime a.pending = blockTime j := ran_time ran
  have codes : a.pending.ledger.code = j.ledger.code := run_code ran
  have ⟨code,tick,_⟩ := at_
  rcases h.opening own native sane known safe at_ with ⟨a',t,ran',meets,honest,after⟩ |
    ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,logs,kept,mine⟩
  · obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
    exact ⟨.first t,⟨(congrFun codes me).trans code,by rw [time]; exact tick,after⟩,
      .first (meets_moves own.1 sane meets),.first meets honest⟩
  have undone (fail : a.exit.success = false) (back : a.pending = j) :
      ∃ t, B.At asked me a.pending t ∧ B.Later me (blockTime j) (.first s) t ∧ B.Does asked j f a (.first s) t :=
    ⟨.first s,by rw [back]; exact at_,.first (.refl _ _),.undone x input allowed fail back⟩
  have next : (Fin.ofNat (2^160) (nextWord f.data) : Address) = x := by
    rw [word]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have full := handed_over h.fronts.real own native code go pc stack paid
  rw [next] at full
  obtain ⟨a',ran',relay⟩ := full.resolve_right fun lost => by have := lost.run; rw [ran] at this; cases this
  obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
  cases relay with
  | short low out => exact undone (by rw [out]; rfl) (by rw [out])
  | deep full fail back => exact undone fail back
  | late G b paid child asks fine _ low exit back => exact undone (by rw [exit]; rfl) back
  | called G b paid child asks fine _ exit left =>
    cases ok : a'.exit.success with
    | false => exact undone ok (by rw [left,ok]; rfl)
    | true =>
      have some_ : j.ledger.code x ≠ [] := by
        intro empty
        rw [← account_ledger (k := lentWorld q.journal x) (j := q.journal) rfl] at mine
        rw [exit,nobody h.fronts mine ((congrFun go.code x).trans empty) child] at ok
        cases ok
      exact ⟨.left x (j.ledger.code x),(congrFun codes me).trans code,.leave (.refl _ _) (genuine own.1 sane) allowed some_,
        .leave x input allowed some_⟩

/-- A call without an end waits for the code that the authority has named. -/
theorem _root_.Hence.Core.Replaceable.Checked.waits (h : B.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H B.old.layout.fieldBits asked)
    (at_ : B.At asked me j (.first s)) (none_ : run j f = none) :
    LocalCreate.run j f = none ∧ ∃ x : Address, Abi.input B.old.spec f.data = .method B.sig [x.val] ∧
      B.gate.Allows s (ctx j f) := by
  rcases h.opening own native sane known safe at_ with ⟨a,_,ran,_⟩ |
    ⟨q,x,go,pc,stack,paid,_,input,word,_,allowed,_⟩
  · rw [ran] at none_; cases none_
  have full := handed_over h.fronts.real own native at_.1 go pc stack paid
  have lost := full.resolve_left fun ⟨_,ran,_⟩ => by rw [ran] at none_; cases none_
  exact ⟨lost.top,x,input,allowed⟩

/-- All that has to be shown about the frames of the contract. -/
theorem _root_.Hence.Core.Replaceable.Checked.staged (h : B.Checked) (safe : ¬ Collides H B.old.layout.fieldBits asked) :
    Staged me asked (B.At asked me) (B.Later me) (B.Does asked) where
  refl := fun _ s => by
    cases s with
    | first => exact .first (.refl _ _)
    | left => exact .left _ _
  trans := fun a b => by
    cases a with
    | first m => cases b with
      | first n => exact .first (m.trans n)
      | leave n r w o => exact .leave (m.trans n) r w o
    | leave m r w o => cases b with | left => exact .leave m r w o
    | left => exact b
  rests := fun {j k s} at_ r => by
    cases s with
    | first s =>
      obtain ⟨code,tick,at_⟩ := at_
      have time : blockTime k = blockTime j := by
        obtain ⟨v,e⟩ := r.account
        exact congrArg Account.time e
      exact ⟨(r.code me (by rw [code]; exact h.solid)).trans code,by rw [time]; exact tick,at_rests at_ (account_rests r)⟩
    | left x c =>
      have code : j.ledger.code me = B.code := at_
      exact (r.code me (by rw [code]; exact h.solid)).trans code
  solid := fun {j s} at_ => by
    have code : j.ledger.code me = B.code := by
      cases s with
      | first => exact at_.1
      | left => exact at_
    rw [code]; exact h.solid
  frame := fun {j f a s} own sane known ran at_ => by
    cases s with
    | first s => exact h.first own sane known safe ran at_
    | left x c => exact ⟨.left x c,(congrFun (run_code ran) me).trans at_,.left x c,.left x c⟩

end Hence.Core.Sound
