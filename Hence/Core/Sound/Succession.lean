import Hence.Core.Sound.Takeover

/-! Every call into a contract with two versions, in every stage. -/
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

theorem seated_shift {n x : Nat} (small : x < 2^160) : Spec.seated n x >>> 160 = n := by
  unfold Spec.seated
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm,Nat.mul_add_div (Nat.two_pow_pos 160),Nat.div_eq_of_lt small,Nat.add_zero]

theorem seated_address {n : Nat} (x : Address) : (Fin.ofNat (2^160) (Spec.seated n x.val) : Address) = x := by
  apply Fin.ext
  change Spec.seated n x.val % 2^160 = x.val
  unfold Spec.seated
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.isLt]

variable [H : Hash] {C : Succession} {asked : List Bytes} {me x : Address} {j k : State} {f : Frame} {a : Outcome}
  {s : Spec.State}

omit H in
theorem _root_.Hence.Core.Succession.Checked.solid (h : C.Checked) : C.code ≠ [] := by
  intro e
  have := h.fronts.real.head.dests 56 List.mem_cons_self
  rw [e] at this
  cases this

omit H in
theorem _root_.Hence.Core.Succession.Checked.solid' (h : C.Checked) : C.new.runtime ≠ [] := by
  intro e
  have := h.alone
  simp [Package.alone,e] at this

theorem _root_.Hence.Core.Succession.Checked.rests (h : C.Checked) {s : Succession.Stage} (at_ : C.At asked me j s)
    (r : Rests me j k) : C.At asked me k s := by
  have time : blockTime k = blockTime j := by
    obtain ⟨v,e⟩ := r.account
    exact congrArg Account.time e
  cases s with
  | first s =>
    obtain ⟨code,tick,at_⟩ := at_
    exact ⟨(r.code me (by rw [code]; exact h.solid)).trans code,by rw [time]; exact tick,at_rests at_ (account_rests r)⟩
  | second x s =>
    obtain ⟨code,tick,there,native,seat,at_⟩ := at_
    exact ⟨(r.code me (by rw [code]; exact h.solid)).trans code,by rw [time]; exact tick,
      (r.code x (by rw [there]; exact h.solid')).trans there,native,seat,at_rests at_ (account_rests r)⟩
  | astray x =>
    obtain ⟨code,some_,other⟩ := at_
    have same := r.code x some_
    exact ⟨(r.code me (by rw [code]; exact h.solid)).trans code,by rw [same]; exact some_,by rw [same]; exact other⟩

/-- A call while the second version runs. -/
theorem _root_.Hence.Core.Succession.Checked.second (h : C.Checked) (own : Own me f) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (ran : run j f = some a) (at_ : C.At asked me j (.second x s)) :
    ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.second x s) t ∧ C.Does asked j f a (.second x s) t := by
  obtain ⟨code,tick,there,native',seat,at_⟩ := at_
  have native : precompile me = false := own.2 ▸ run_native ran
  have word : seatOf j me = Spec.seated (C.upgrade.number+1) x.val := by
    rw [← seat,← seats_word h.seatAfter at_.phase.2.1]; rfl
  have later : C.upgrade.number < seatOf j me >>> 160 := by rw [word,seated_shift x.isLt]; exact Nat.lt_succ_self _
  have here : seated j me = x := by unfold seated; rw [word]; exact seated_address x
  have stay (p : C.new.Passes asked j f s a s) (back : a.pending = j) :
      ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.second x s) t ∧ C.Does asked j f a (.second x s) t :=
    ⟨.second x s,by rw [back]; exact ⟨code,tick,there,native',seat,at_⟩,.second (.refl _ _),.second p⟩
  have bits : ¬ Collides H C.new.layout.fieldBits asked := by
    rw [placed_bits h.after,placed_bits h.before]; exact safe
  have full := forwarded h.fronts.real own native code later
  rw [here] at full
  obtain ⟨a',ran',relay⟩ := full.resolve_right fun lost => by have := lost.run; rw [ran] at this; cases this
  obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
  -- The second version has answered.
  have answered {G : Nat} {b : Outcome} (paid : f.gas ≤ G + (moving f.data.length + 2156) + 2600)
      (child : run (lentWorld (glance j me seatSlot) x) (relayed f x f.data G) = some b)
      (asks : ∀ h ∈ hashed (lentWorld (glance j me seatSlot) x) (start (lentWorld (glance j me seatSlot) x)
        (relayed f x f.data G)),h ∈ hashed j (start j f))
      (fine : Sane j f → Sane (lentWorld (glance j me seatSlot) x) (relayed f x f.data G))
      (ends : (a'.exit = passed b.exit.success (returned (glance j me seatSlot) x b) (World.Calls.data b.exit) ∧
          a'.pending = if a'.exit.success then returned (glance j me seatSlot) x b else j) ∨
        (G/64 + b.gasLeft < moving (World.Calls.data b.exit).length + 32 ∧ a'.exit = .exception ∧ a'.pending = j)) :
      ∃ t, C.At asked me a'.pending t ∧ C.Later me (blockTime j) (.second x s) t ∧ C.Does asked j f a' (.second x s) t := by
    have mine : (lentWorld (glance j me seatSlot) x).ledger = j.ledger := rfl
    obtain ⟨b',t,ran₂,_,_,meets,ready⟩ := guest (me := me) (j := lentWorld (glance j me seatSlot) x)
      (f := relayed f x f.data G) (sel := fun _ => True) h.alone (serves_all h.next) trivial own.1 rfl native native' (fine sane) (by rw [mine]; exact there) tick.2.1
      (by rw [account_ledger mine]; exact at_) (fun b m => known b (asks b m)) bits
    obtain rfl : b' = b := Option.some.inj (ran₂.symm.trans child)
    have codes := run_code child
    have meets := meets_real (f := {relayed f x f.data G with codeAt := me}) own.1 (j := lentWorld (glance j me seatSlot) x)
      (R := C.code) code ((congrFun codes me).trans code) meets
    rcases passes (j := j) (K := glance j me seatSlot) own.1 rfl meets paid ends with ⟨p,back⟩ | ⟨p,back,ok⟩
    · exact stay p back
    · have world : a'.pending.ledger = b'.pending.ledger := by rw [back]; unfold returned; rw [ok]; rfl
      have time : blockTime a'.pending = blockTime j := ran_time ran
      refine ⟨.second x t,⟨?_,by rw [time]; exact tick,?_,native',?_,?_⟩,.second (passes_moves own.1 sane p),.second p⟩
      · rw [run_code ran]; exact code
      · rw [run_code ran]; exact there
      · rw [passes_still h.still p]; exact seat
      · rw [account_ledger world]; exact at_of_ready h.free ready
  cases relay with
  | short low out =>
    refine stay (.short ?_ (by rw [out]; rfl) (by rw [out])) (by rw [out])
    unfold passNeed
    omega
  | deep full fail back => exact stay (.deep full fail back) back
  | called G b paid child asks fine _ exit left => exact answered paid child asks fine (.inl ⟨exit,left⟩)
  | late G b paid child asks fine _ low exit back => exact answered paid child asks fine (.inr ⟨low,exit,back⟩)

omit H in
theorem leaving_seat : C.leaving s x Spec.seat [] = Spec.seated C.upgrade.number x.val := by
  unfold Succession.leaving Spec.State.update
  simp [Spec.deltas,Spec.result,Spec.assigned]

omit H in
private theorem next_number {b n x : Nat} {s : Spec.State} (pos : 0 < b) (small : x < b) (at_ : s Spec.seat [] = n*b + x) :
    ((Spec.Expr.op .add (.lit ((n+1)*b)) (.op .mod Spec.held (.lit b))).eval s Spec.nobody []).getD 0 = (n+1)*b + x := by
  simp only [Spec.held,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,Option.bind_eq_bind,Option.bind_some,Option.pure_def,at_]
  rw [ite_eq_right (Nat.ne_of_gt pos)]
  simp only [Option.bind_some,Option.getD_some]
  rw [Nat.mul_comm n,Nat.mul_add_mod,Nat.mod_eq_of_lt small]

omit H in
/-- The second version finds its own number at the seat. -/
theorem heritage_seat (h : C.Checked) : C.heritage s x Spec.seat [] = Spec.seated (C.upgrade.number+1) x.val := by
  have seated := h.seated
  have at_ := leaving_seat (C := C) (s := s) (x := x)
  have all (e : Spec.Expr) (at_ : C.upgrade.fields.lookup Spec.seat = some (.value e)) :
      C.heritage s x Spec.seat [] = (e.eval (C.leaving s x) Spec.nobody []).getD 0 := by
    unfold Succession.heritage Spec.Upgrade.state
    rw [at_]
    exact ite_eq_left rfl
  rw [all _ seated]
  exact next_number (Nat.two_pow_pos 160) x.isLt at_

omit H in
private theorem need_short {gas c m k : Nat} (low : gas < c + 39 + 2600) : gas < c + 2639 + max (m + m/63 + 1) k := by omega

omit H in
private theorem need_late {gas c m k G l : Nat} (paid : gas ≤ G + (c + 39) + 2600) (low : G/64 + l < k) :
    gas < c + 2639 + max (m + m/63 + 1) (64*k) := by omega

omit H in
private theorem need_child {gas c m k G : Nat} (paid : gas ≤ G + (c + 39) + 2600) (low : G - G/64 < m) :
    gas < c + 2639 + max (m + m/63 + 1) k := by omega

/-- The first version answers by itself, or it arrives at the place where it hands over. -/
theorem _root_.Hence.Core.Succession.Checked.opening (h : C.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (at_ : C.At asked me j (.first s)) :
    (∃ a t, run j f = some a ∧ C.old.Meets asked j f s a t ∧ (Selects f.data C.sig → a.exit.success = false) ∧
      C.old.At asked (account me (install me C.old.runtime a.pending)) (.idle t)) ∨
    ∃ q x, Steps (start j f) q ∧ q.cpu.pc = 59 ∧ q.cpu.stack.length ≤ 1000 ∧ f.gas ≤ q.env.gas + C.cost ∧
      Selects f.data C.sig ∧ Abi.input C.old.spec f.data = .method C.sig [x.val] ∧ nextWord f.data = x.val ∧
      36 ≤ f.data.length ∧ C.upgrade.gate.Allows s (ctx j f) ∧ q.journal.ledger.state.logs = j.ledger.state.logs ∧
      _root_.Hence.Core.Kept f.owner (install me C.old.runtime j) (install me C.old.runtime q.journal) ∧
      C.old.At asked (account me (install me C.old.runtime q.journal)) (.idle (C.leaving s x)) := by
  obtain ⟨code,tick,at_⟩ := at_
  obtain ⟨steps,arrive⟩ := h.arrives
  have start_ : C.old.Ready asked me (install me C.old.runtime j) s :=
    ⟨at_.code,at_.phase.2.1,at_.phase.2.2,at_.words,at_.brief,tick.1⟩
  have entry : Seen C.old.runtime (headPlaces ++ bodyPlaces C.old.runtime) (start j f).cpu.pc :=
    .inl (List.mem_append_left _ List.mem_cons_self)
  have image_ : image (start j f) = C.code := by
    change j.ledger.code f.codeAt = _; rw [own.2]; exact code
  have hashes : ∀ b ∈ hashed (install me C.old.runtime j) (start (install me C.old.runtime j) f), b ∈ asked := by
    have := twin_hashed (me := me) h.fronts.whole (fun i m => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact .inr h.fronts.wards.1
      · exact .inl h.fronts.wards.2) (p := start j f) image_ entry j (install me C.old.runtime j)
    have same : host me C.old.runtime (start j f) = start (install me C.old.runtime j) f := by
      unfold host Execution.start
      rw [← own.2]
    rw [same] at this
    exact fun b m => known b (this b m)
  have phys : Physical me f := ⟨own.1,own.2,native,sane.gas,sane.value,sane.data⟩
  have arrived {q : Process} {d : Bytes} {left : Nat} (go : Steps (start (install me C.old.runtime j) f) (host me C.old.runtime q))
      (stop : step (host me C.old.runtime q) = .halt (.returned d) left) :=
    arrives_sound arrive h.runtime.size start_ phys hashes go stop
  obtain ⟨o,t,meets,ready,ends⟩ := h.fronts.call h.runtime own native sane code tick.1 at_ known safe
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
  have chosen : Selects f.data C.sig := by
    by_cases c : Selects f.data C.sig
    · exact c
    · rw [ite_eq_right c] at there; exact absurd pc there
  rw [ite_eq_left chosen] at there
  obtain ⟨_,stack,paid⟩ := there
  subst out
  obtain ⟨r,flow,rfl,logs,kept⟩ : ∃ r, (C.old.spec.enter s (ctx j f) (Abi.input C.old.spec f.data)).Permits [] (.success r) ∧
      t = r.state ∧ q.journal.ledger.state.logs = j.ledger.state.logs ++ r.logs.map (Abi.log C.old.spec f.owner.val) ∧
      _root_.Hence.Core.Kept f.owner (install me C.old.runtime j) (install me C.old.runtime q.journal) := by
    cases meets with
    | short _ out => cases congrArg Attempt.exit out
    | static _ _ out => cases congrArg Attempt.exit out
    | failed _ _ exit => cases exit
    | done r flow _ logs _ kept => exact ⟨r,flow,rfl,logs,kept⟩
  obtain ⟨x,input,word,long,allowed,rfl⟩ := upgrade_called arrive h.entry h.who chosen flow
  exact .inr ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,logs.trans (by simp),kept,at_of_ready h.fronts.free ready⟩

/-- The second version always answers when the first one hands over to it. -/
private theorem taken (h : C.Checked) (own : Own me f) (native : precompile me = false) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (code : j.ledger.code me = C.code) (tick : C.Ticks (blockTime j)) {q : Process} (go : Steps (start j f) q)
    (chosen : Selects f.data C.sig) (word : nextWord f.data = x.val) (long : 36 ≤ f.data.length)
    (allowed : C.upgrade.gate.Allows s (ctx j f))
    (kept : _root_.Hence.Core.Kept f.owner (install me C.old.runtime j) (install me C.old.runtime q.journal))
    (mine : C.old.At asked (account me (install me C.old.runtime (lentWorld q.journal x))) (.idle (C.leaving s x)))
    {G : Nat} (good : j.ledger.code x = C.new.runtime) (native' : precompile x = false)
    (asks : ∀ h ∈ hashed (lentWorld q.journal x) (start (lentWorld q.journal x) (relayed f x (handed f.data) G)),
      h ∈ hashed j (start j f))
    (fine : Sane j f → Sane (lentWorld q.journal x) (relayed f x (handed f.data) G)) :
    ∃ b, run (lentWorld q.journal x) (relayed f x (handed f.data) G) = some b ∧ World.Calls.data b.exit = [] ∧
      ((b.exit.success = false ∧ (G - G/64 < (C.mover.gas.lookup C.sig).getD 0 ∨ f.readOnly = true)) ∨
        b.exit.success = true ∧ C.new.At asked (account me (install me C.new.runtime b.pending)) (.idle (C.heritage s x)) ∧
          b.pending.ledger.state.logs = q.journal.ledger.state.logs ∧
          _root_.Hence.Core.Kept me (lentWorld q.journal x) b.pending) := by
  have codeK : q.journal.ledger.code = j.ledger.code := go.code
  have clock : blockTime (lentWorld q.journal x) = blockTime j := congrArg Fin.val kept.time
  have inputs : (C.upgrade.mover C.keep).inputs = [{name := "next", ty := .address, wire := .address}] := rfl
  have ⟨sel,read_,target⟩ := handed_input (p := C.mover.spec) (by rw [h.move]; rfl) h.name inputs chosen long
  rw [word] at read_
  have price : C.mover.claim (handed f.data) = (C.mover.gas.lookup C.sig).getD 0 := by
    unfold Package.claim; rw [target]; dsimp only; rw [h.name]
  have := h.takes (f := relayed f x (handed f.data) G) own.1 rfl native native' (fine sane)
    ((congrFun codeK me).trans code) ((congrFun codeK x).trans good) (by rw [clock]; exact tick) mine leaving_seat read_ sel
    allowed.2 (fun b m => known b (asks b m)) safe
  rw [show (relayed f x (handed f.data) G).data = handed f.data from rfl,price] at this
  exact this

/-- A call while the first version runs. -/
theorem _root_.Hence.Core.Succession.Checked.first (h : C.Checked) (own : Own me f) (sane : Sane j f)
    (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (ran : run j f = some a) (at_ : C.At asked me j (.first s)) :
    ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.first s) t ∧ C.Does asked j f a (.first s) t := by
  have native : precompile me = false := own.2 ▸ run_native ran
  have time : blockTime a.pending = blockTime j := ran_time ran
  have codes : a.pending.ledger.code = j.ledger.code := run_code ran
  have ⟨code,tick,_⟩ := at_
  rcases h.opening own native sane known safe at_ with ⟨a',t,ran',meets,honest,after⟩ |
    ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,logs,kept,mine⟩
  · obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
    exact ⟨.first t,⟨(congrFun codes me).trans code,by rw [time]; exact tick,after⟩,
      .first (meets_moves own.1 sane meets),.first meets honest⟩
  have undone (fail : a.exit.success = false) (back : a.pending = j)
      (why : f.gas < C.need ∨ 1024 ≤ j.depth ∨ f.readOnly = true ∨ j.ledger.code x ≠ C.new.runtime) :
      ∃ t, C.At asked me a.pending t ∧ C.Later me (blockTime j) (.first s) t ∧ C.Does asked j f a (.first s) t :=
    ⟨.first s,by rw [back]; exact at_,.first (.refl _ _),.undone x input allowed fail back why⟩
  have depth : q.journal.depth = j.depth := go.depth
  have codeK : q.journal.ledger.code = j.ledger.code := go.code
  have next : (Fin.ofNat (2^160) (nextWord f.data) : Address) = x := by
    rw [word]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have full := handed_over h.fronts.real own native code go pc stack paid
  rw [next] at full
  obtain ⟨a',ran',relay⟩ := full.resolve_right fun lost => by have := lost.run; rw [ran] at this; cases this
  obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
  rw [← account_ledger (k := lentWorld q.journal x) (j := q.journal) rfl] at mine
  have took {G : Nat} {b : Outcome} (good : j.ledger.code x = C.new.runtime)
      (child : run (lentWorld q.journal x) (relayed f x (handed f.data) G) = some b) asks fine :=
    have ⟨b',ran₂,rest⟩ := taken h own native sane known safe code tick go chosen word long allowed kept mine good
      (run_native child) asks fine
    (Option.some.inj (ran₂.symm.trans child) ▸ rest :
      World.Calls.data b.exit = [] ∧
      ((b.exit.success = false ∧ (G - G/64 < (C.mover.gas.lookup C.sig).getD 0 ∨ f.readOnly = true)) ∨
        b.exit.success = true ∧ C.new.At asked (account me (install me C.new.runtime b.pending)) (.idle (C.heritage s x)) ∧
          b.pending.ledger.state.logs = q.journal.ledger.state.logs ∧
          _root_.Hence.Core.Kept me (lentWorld q.journal x) b.pending))
  cases relay with
  | short low out => exact undone (by rw [out]; rfl) (by rw [out]) (.inl (need_short low))
  | deep full fail back => exact undone fail back (.inr (.inl (depth ▸ full)))
  | late G b paid child asks fine _ low exit back =>
    refine undone (by rw [exit]; rfl) back ?_
    by_cases good : j.ledger.code x = C.new.runtime
    · have := (took good child asks fine).1
      rw [this] at low
      exact .inl (need_late paid low)
    · exact .inr (.inr (.inr good))
  | called G b paid child asks fine _ exit left =>
    have failed (no : a'.exit.success = false) : a'.pending = j := by rw [left,no]; rfl
    by_cases good : j.ledger.code x = C.new.runtime
    · obtain ⟨none_,⟨bad,why⟩ | ⟨ok,now,logs',kept'⟩⟩ := took good child asks fine
      · have no : a'.exit.success = false := by rw [exit,bad]; rfl
        refine undone no (failed no) ?_
        rcases why with low | ro
        · exact .inl (need_child paid low)
        · exact .inr (.inr (.inl ro))
      · have back : (returned q.journal x b).ledger = b.pending.ledger := by unfold returned; rw [ok]; rfl
        have seat : seatOf (returned q.journal x b) me = Spec.seated (C.upgrade.number+1) x.val := by
          have := seats_word h.seatAfter now.phase.2.1
          rw [← heritage_seat (s := s) h]
          refine Eq.trans ?_ this
          change (returned q.journal x b).ledger.state.current me seatSlot = _
          rw [back]; rfl
        have exit : a'.exit = .returned [] := by
          rw [exit,ok]
          exact ite_eq_left ⟨rfl,by rw [seat,seated_shift x.isLt]; exact Nat.lt_succ_self _⟩
        have world : a'.pending.ledger = b.pending.ledger := by rw [left,exit]; exact back
        have codeB := run_code child
        refine ⟨.second x (C.heritage s x),⟨(congrFun codes me).trans code,by rw [time]; exact tick,
          (congrFun codes x).trans good,run_native child,heritage_seat h,by rw [account_ledger world]; exact now⟩,
          .upgrade (.refl _ _) (genuine own.1 sane) allowed (.refl _ _),.upgrade x input allowed exit ?_ ?_⟩
        · refine ⟨codes,?_,?_,?_,?_,?_⟩ <;> rw [world]
          · exact kept'.balance.trans kept.balance
          · exact kept'.nonce.trans kept.nonce
          · exact kept'.time.trans kept.time
          · intro y ne
            have one := kept'.others y (own.1 ▸ ne)
            have two := kept.others y ne
            exact ⟨one.1.trans two.1,one.2.trans two.2⟩
          · rw [own.1]
            exact kept'.transient.trans (own.1 ▸ kept.transient)
        · rw [world]
          exact logs'.trans logs
    · cases ok : a'.exit.success with
      | false => exact undone ok (failed ok) (.inr (.inr (.inr good)))
      | true =>
        refine ⟨.astray x,⟨(congrFun codes me).trans code,?_,by rw [codes]; exact good⟩,
          .leave (.refl _ _) (genuine own.1 sane) allowed,.leave x input allowed good⟩
        rw [codes]
        intro empty
        have stop := step_empty (p := start (lentWorld q.journal x) (relayed f x (handed f.data) G))
          ((congrFun codeK x).trans empty)
        have := (run_eval child).symm.trans (halt stop _)
        cases this
        have seat : seatOf (returned q.journal x (close (lentWorld q.journal x)
            (start (lentWorld q.journal x) (relayed f x (handed f.data) G)) (.returned [])
            (start (lentWorld q.journal x) (relayed f x (handed f.data) G)).env.gas)) me =
            Spec.seated C.upgrade.number x.val := by
          rw [← leaving_seat (C := C) (s := s)]
          exact h.fronts.word mine
        rw [exit] at ok
        unfold settled at ok
        rw [ite_eq_right (fun ⟨_,more⟩ => by
          have more : C.upgrade.number < _ := more
          rw [seat,seated_shift x.isLt] at more
          exact Nat.lt_irrefl _ more)] at ok
        cases ok

/-- An own call without an end has named code that is not the second version. Nothing else can keep it waiting. -/
theorem _root_.Hence.Core.Succession.Checked.waits (h : C.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (at_ : C.At asked me j (.first s)) (none_ : run j f = none) :
    LocalCreate.run j f = none ∧ ∃ x : Address, Abi.input C.old.spec f.data = .method C.sig [x.val] ∧
      C.upgrade.gate.Allows s (ctx j f) ∧ (j.ledger.code x = C.new.runtime → precompile x = true) := by
  have ⟨code,tick,_⟩ := at_
  rcases h.opening own native sane known safe at_ with ⟨a,_,ran,_⟩ |
    ⟨q,x,go,pc,stack,paid,chosen,input,word,long,allowed,_,kept,mine⟩
  · rw [ran] at none_; cases none_
  have next : (Fin.ofNat (2^160) (nextWord f.data) : Address) = x := by
    rw [word]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have full := handed_over h.fronts.real own native code go pc stack paid
  rw [next] at full
  have lost := full.resolve_left fun ⟨_,ran,_⟩ => by rw [ran] at none_; cases none_
  refine ⟨lost.top,x,input,allowed,fun good => ?_⟩
  cases native' : precompile x with
  | true => rfl
  | false =>
    obtain ⟨G,child,fine,asks⟩ := lost.child
    rw [← account_ledger (k := lentWorld q.journal x) (j := q.journal) rfl] at mine
    obtain ⟨_,ran,_⟩ := taken h own native sane known safe code tick go chosen word long allowed kept mine good native'
      (asks native') fine
    rw [child] at ran; cases ran

/-- The second version always answers. -/
theorem _root_.Hence.Core.Succession.Checked.replies (h : C.Checked) (own : Own me f) (native : precompile me = false)
    (sane : Sane j f) (known : ∀ b ∈ hashed j (start j f), b ∈ asked) (safe : ¬ Collides H C.old.layout.fieldBits asked)
    (at_ : C.At asked me j (.second x s)) : ∃ a, run j f = some a := by
  obtain ⟨code,tick,there,native',seat,at_⟩ := at_
  have word : seatOf j me = Spec.seated (C.upgrade.number+1) x.val := by
    rw [← seat,← seats_word h.seatAfter at_.phase.2.1]; rfl
  have later : C.upgrade.number < seatOf j me >>> 160 := by rw [word,seated_shift x.isLt]; exact Nat.lt_succ_self _
  have here : seated j me = x := by unfold seated; rw [word]; exact seated_address x
  have full := forwarded h.fronts.real own native code later
  rw [here] at full
  rcases full with ⟨a,ran,_⟩ | lost
  · exact ⟨a,ran⟩
  obtain ⟨G,child,fine,asks⟩ := lost.child
  have mine : (lentWorld (glance j me seatSlot) x).ledger = j.ledger := rfl
  obtain ⟨_,_,ran,_⟩ := guest (me := me) (j := lentWorld (glance j me seatSlot) x)
    (f := relayed f x f.data G) (sel := fun _ => True) h.alone (serves_all h.next) trivial own.1 rfl native native'
    (fine sane) (by rw [mine]; exact there) tick.2.1 (by rw [account_ledger mine]; exact at_)
    (fun b m => known b (asks native' b m)) (by rw [placed_bits h.after,placed_bits h.before]; exact safe)
  rw [child] at ran; cases ran

/-- All that has to be shown about the frames of the contract. -/
theorem _root_.Hence.Core.Succession.Checked.staged (h : C.Checked) (safe : ¬ Collides H C.old.layout.fieldBits asked) :
    Staged me asked (C.At asked me) (C.Later me) (C.Does asked) where
  refl := fun _ s => by
    cases s with
    | first => exact .first (.refl _ _)
    | second => exact .second (.refl _ _)
    | astray => exact .astray _
  trans := fun a b => by
    cases a with
    | first m => cases b with
      | first n => exact .first (m.trans n)
      | upgrade n r w t => exact .upgrade (m.trans n) r w t
      | leave n r w => exact .leave (m.trans n) r w
    | upgrade m r w t => cases b with | second n => exact .upgrade m r w (t.trans n)
    | second m => cases b with | second n => exact .second (m.trans n)
    | leave m r w => cases b with | astray => exact .leave m r w
    | astray => exact b
  rests := h.rests
  solid := fun {j s} at_ => by
    have code : j.ledger.code me = C.code := by
      cases s with
      | first | second | astray => exact at_.1
    rw [code]; exact h.solid
  frame := fun {j f a s} own sane known ran at_ => by
    cases s with
    | first s => exact h.first own sane known safe ran at_
    | second x s => exact h.second own sane known safe ran at_
    | astray x =>
      refine ⟨.astray x,?_,.astray x,.astray x⟩
      have codes := run_code ran
      unfold Succession.At at at_ ⊢
      rw [codes]
      exact at_

end Hence.Core.Sound
