import Hence.Core.Exec.Alike
import Hence.Core.Exec.Latch
import Hence.Core.Exec.Blame
import Hence.Core.Exec.Chosen
import Hence.Core.Exec.Line
import Hence.Core.Exec.Offer
import Hence.Core.Exec.Recheck
import Hence.Core.Exec.Commit
import Hence.Core.Exec.Meet
import Hence.Core.Tactic
import Hence.Core.Tactic.Parts
import Hence.Core.Tactic.Names

/-! The condition prover `core_path`.

A condition about one path of the code is first written over natural numbers:
the arguments, the environment and the tables at entry. Then the flow of the
specification is followed case by case. Cases that contradict the path vanish by
arithmetic. Where both sides succeed, return data, logs and final tables are
compared. No step looks at a contract, method or table name. -/
namespace Hence.Core.Exec
open EVM Spec

/-! ### Normal shapes of a condition -/

/-- The flow returns what the code did. `W` says what the final tables are. -/
def Returns (P : Package) (outs : List Slot) (self : Nat) (data : Bytes) (logs : List Storage.Log)
    (W : State → Prop) (f : Flow) : Prop :=
  ∃ r, f = .done r ∧ data = Abi.encode outs r.values ∧ logs = r.logs.map (Abi.log P.spec self) ∧
    W r.state

/-- The flow fails for the reason of the code. Further calls do not matter if every
answer leads to the same failure. `gone` says of which addresses the code knows that nobody is there. -/
def Reverts (gone : Nat → Prop) (P : Package) (e : World.Exit) (f : Flow) : Prop :=
  ∃ why, (f.Fails why ∨ f.Deserts gone why) ∧ e = Abi.exit P.spec why

/-- The code returned. The flow `w` stands where a fact about an answer would be false, see
`heeding`. Nothing is to be shown there, and `w` is arbitrary. -/
def Ended (w : Flow) (P : Package) (outs : List Slot) (self : Nat) (data : Bytes) (logs : List Storage.Log)
    (W : State → Prop) (f : Flow) : Prop := f = w ∨ Returns P outs self data logs W f

/-- The code failed and ended like this. -/
def Failed (w : Flow) (gone : Nat → Prop) (P : Package) (e : World.Exit) (f : Flow) : Prop := f = w ∨ Reverts gone P e f

/-- A call fails if it fails with every number that the specification can pick. -/
theorem Failed.greatest {w : Flow} {gone : Nat → Prop} {P : Package} {e : World.Exit} {Q : Nat → Prop} {next : Nat → Flow}
    (none_ : (¬ ∃ n, Math.IsMax Q n) → Failed w gone P e (.fail .empty)) (all : ∀ n, Math.IsMax Q n → Failed w gone P e (next n)) :
    Failed w gone P e (Spec.choice .greatest Q next) := by
  by_cases h : ∃ n, Math.IsMax Q n
  · obtain ⟨n,h⟩ := h
    rw [Spec.choice_max h]; exact all n h
  · rw [Spec.choice_none (k := .greatest) (P := Q) (fun n hn => h ⟨n,hn⟩) (by decide)]; exact none_ h
theorem Failed.least {w : Flow} {gone : Nat → Prop} {P : Package} {e : World.Exit} {Q : Nat → Prop} {next : Nat → Flow}
    (none_ : (¬ ∃ n, Math.IsMin Q n) → Failed w gone P e (.fail .empty)) (all : ∀ n, Math.IsMin Q n → Failed w gone P e (next n)) :
    Failed w gone P e (Spec.choice .least Q next) := by
  by_cases h : ∃ n, Math.IsMin Q n
  · obtain ⟨n,h⟩ := h
    rw [Spec.choice_min h]; exact all n h
  · rw [Spec.choice_none (k := .least) (P := Q) (fun n hn => h ⟨n,hn⟩) (by decide)]; exact none_ h

section
variable {w : Flow} {gone : Nat → Prop} {P : Package} {outs : List Slot} {self : Nat} {data : Bytes} {e : World.Exit} {logs : List Storage.Log}
  {W : State → Prop} {t : State}

theorem Ended.ite {q : Prop} [Decidable q] {a b : Flow} (yes : q → Ended w P outs self data logs W a)
    (no : ¬ q → Ended w P outs self data logs W b) :
    Ended w P outs self data logs W (if q then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Failed.ite {q : Prop} [Decidable q] {a b : Flow} (yes : q → Failed w gone P e a)
    (no : ¬ q → Failed w gone P e b) : Failed w gone P e (if q then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Ended.named {v : Nat} {k : Nat → Flow} (all : ∀ x, x = v → Ended w P outs self data logs W (k x)) :
    Ended w P outs self data logs W (Spec.named v k) := all v rfl
theorem Failed.named {v : Nat} {k : Nat → Flow} (all : ∀ x, x = v → Failed w gone P e (k x)) :
    Failed w gone P e (Spec.named v k) := all v rfl

theorem Ended.settle {vs : List Nat} {ls : List Log} {c : Commit} (state : c = .ok t)
    (values : data = Abi.encode outs vs) (events : logs = ls.map (Abi.log P.spec self)) (is : W t) :
    Ended w P outs self data logs W (settle vs ls c) :=
  .inr ⟨⟨t,vs,ls⟩,by rw [state]; rfl,values,events,is⟩

theorem Failed.settle {vs : List Nat} {ls : List Log} {c : Commit} (state : c = .fail)
    (empty : e = .reverted []) : Failed w gone P e (settle vs ls c) :=
  .inr ⟨.empty,.inl (by rw [state]; exact .now),empty⟩

theorem Failed.opened {ms : List String} {q : Request} {k : State → Reply → Flow} {c : Commit} (state : c = .fail)
    (empty : e = .reverted []) : Failed w gone P e (Spec.opened ms q k c) := .inr ⟨.empty,.inl (by rw [state]; exact .now),empty⟩

theorem Failed.fail {why : Failure} (same : e = Abi.exit P.spec why) :
    Failed w gone P e (.fail why) := .inr ⟨why,.inl .now,same⟩

open Classical in
/-- Both sides made the same call. -/
theorem Ended.agreed {a b : World.Kind × Nat × Bytes} {f g : Flow} (same : a = b)
    (rest : Ended w P outs self data logs W f) : Ended w P outs self data logs W (if Agreed a b then f else g) := by
  rw [ite_eq_left (show Agreed a b from same)]; exact rest

open Classical in
theorem Failed.agreed {a b : World.Kind × Nat × Bytes} {f g : Flow} (same : a = b)
    (rest : Failed w gone P e f) : Failed w gone P e (if Agreed a b then f else g) := by
  rw [ite_eq_left (show Agreed a b from same)]; exact rest

/-- A fact about an answer. -/
theorem Ended.heeding {fact : Prop} {f : Flow} (rest : fact → Ended w P outs self data logs W f) :
    Ended w P outs self data logs W (heeding fact f w) := by
  unfold Exec.heeding; split
  · exact rest ‹_›
  · exact .inl rfl
theorem Failed.heeding {fact : Prop} {f : Flow} (rest : fact → Failed w gone P e f) :
    Failed w gone P e (heeding fact f w) := by
  unfold Exec.heeding; split
  · exact rest ‹_›
  · exact .inl rfl

/-- The flow fails with this reason, whatever is answered to the calls ahead. -/
def Fated (why : Failure) (f : Flow) : Prop := f.Fails why

theorem Failed.later {q : Request} {o : Option Window} {k : State → Reply → Flow} (why : Failure)
    (same : e = Abi.exit P.spec why) (all : ∀ s r, Fated why (k s r)) :
    Failed w gone P e (.call q o k) := .inr ⟨why,.inl (.later all),same⟩

/-- The code has looked for the contract that the flow calls next, and nobody is there. So it fails as if the call had
failed without data. -/
theorem Failed.deserted {t v : Nat} {sig : Signature} {args : List Nat} {trust : Trust} {o : Option Window}
    {k : State → Reply → Flow} (why : Failure) (same : e = Abi.exit P.spec why) (at_ : gone t)
    (all : ∀ s, Fated why (k s (.failed []))) : Failed w gone P e (.call (.call t v sig args trust) o k) :=
  .inr ⟨why,.inr ⟨at_,all⟩,same⟩

/-- The same before a call that leaves methods open. -/
theorem Failed.deserted_open {ms : List String} {t v : Nat} {sig : Signature} {args : List Nat} {trust : Trust}
    {k : State → Reply → Flow} {c : Commit} (u : State) (why : Failure) (state : c = .ok u) (same : e = Abi.exit P.spec why)
    (at_ : gone t) (all : ∀ s, Fated why (k s (.failed []))) :
    Failed w gone P e (Spec.opened ms (.call t v sig args trust) k c) := by
  rw [state]; exact .deserted why same at_ all

section
variable {why : Failure}
theorem Fated.ite {q : Prop} [Decidable q] {a b : Flow} (yes : q → Fated why a)
    (no : ¬ q → Fated why b) : Fated why (if q then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›
theorem Fated.named {v : Nat} {k : Nat → Flow} (all : ∀ x, x = v → Fated why (k x)) :
    Fated why (Spec.named v k) := all v rfl
theorem Fated.settle {vs : List Nat} {ls : List Log} {c : Commit} (state : c = .fail)
    (empty : Failure.empty = why) : Fated why (settle vs ls c) := by rw [state,← empty]; exact .now
theorem Fated.opened {ms : List String} {q : Request} {k : State → Reply → Flow} {c : Commit} (state : c = .fail)
    (empty : Failure.empty = why) : Fated why (Spec.opened ms q k c) := by rw [state,← empty]; exact .now
theorem Fated.fail {why' : Failure} (same : why' = why) : Fated why (.fail why') := same ▸ .now
theorem Fated.later {q : Request} {w : Option Window} {k : State → Reply → Flow}
    (all : ∀ s r, Fated why (k s r)) : Fated why (.call q w k) := Flow.Fails.later all

theorem error_eq {name : String} {xs ys : List Nat} (same : xs = ys) :
    Failure.error name xs = Failure.error name ys := by rw [same]
end

end

section
variable [H : Hash] {P : Package} {m : Method} {l : Leaf} {rows : List Row} {σ : Val} {s : State}

theorem post_puts (rows : List Row) (s : State) :
    s.puts (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = post σ rows s := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    funext t ks
    change (if t = r.table ∧ ks = _ then _ else s.puts _ t ks) =
      if t = r.table ∧ ks = _ then _ else post σ rows s t ks
    rw [ih]

theorem asks_fault (kind : l.kind = .fault) (long : ¬ lacks m low σ) (ro : σ.frame.readOnly = true)
    (view : m.view = false) : l.Heeds P m low σ s → l.Asks P m low rows σ s := by
  intro _; unfold Leaf.Asks; rw [kind]; exact ⟨long,.inl ⟨ro,view⟩⟩

/-- The code has looked at this address, and nobody is there. -/
def Leaf.Absent (l : Leaf) (σ : Val) (t : Nat) : Prop := l.looks = true ∧ σ.codeSize l.state.outer t = 0

/-- An address has 160 bits. -/
theorem absent_same {a t e e' : Nat} (none_ : σ.Nobody e a) (here : e' = e) (same : a % 2^160 = t % 2^160) :
    σ.codeSize e' t = 0 := by
  rw [here,← show σ.codeSize e a = 0 from none_]; unfold Val.codeSize
  rw [show (Fin.ofNat (2^160) t) = Fin.ofNat (2^160) a from Fin.ext same.symm]

theorem Leaf.deserts {why : Failure} {f : Flow} (h : f.Deserts (l.Absent σ) why) : l.Deserts σ why f :=
  ⟨by unfold Flow.Deserts at h; split at h; exact h.1.1; exact h.elim,h.mono fun _ h => h.2⟩

/-- `os` are the calls up to the last one that left methods open, `cs` those after it. -/
theorem asks_reverted {data : Bytes} {os cs : List Heard} (kind : l.kind = .reverted) (is : l.data.den σ = data)
    (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs)
    (short : lacks m low σ → data = [])
    (fails : ¬ lacks m low σ → ∀ w, passed P.spec (fun f => Failed w (l.Absent σ) P (.reverted data) (play P.says w cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Heeds P m low σ s → l.Asks P m low rows σ s := by
  intro told
  subst is old hs
  unfold Leaf.Asks; rw [kind]
  by_cases h : lacks m low σ
  · exact .inl ⟨h,short h⟩
  · refine .inr ⟨h,fun e to stays => ?_⟩
    have told := (told h).after to
    obtain ⟨why,f,same⟩ := play_spared told fun w => passed_sound (fails h w) e to stays
    obtain ⟨n,g,to,f⟩ := play_to (Q := fun f => f.Fails why ∨ f.Deserts (l.Absent σ) why) (by rintro (h | h); cases h; exact h) told f
    exact ⟨why,n,g,to,f.imp_right Leaf.deserts,same⟩

/-- The code ends with INVALID, and the source has this reason. -/
theorem asks_invalid {os cs : List Heard} (kind : l.kind = .fault)
    (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs) (size : ¬ lacks m low σ)
    (fails : ¬ lacks m low σ → ∀ w, passed P.spec (fun f => Failed w (fun _ => False) P .exception (play P.says w cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Heeds P m low σ s → l.Asks P m low rows σ s := by
  intro told
  subst old hs
  unfold Leaf.Asks; rw [kind]
  refine ⟨size,.inr fun e to stays => ?_⟩
  have told := (told size).after to
  obtain ⟨why,f,same⟩ := play_spared told fun w => passed_sound (fails size w) e to stays
  obtain ⟨n,g,to,f⟩ := play_fails told (f.resolve_right Flow.Deserts.nowhere)
  exact ⟨n,g,to,Abi.exit_exception.mp same ▸ f⟩

theorem asks_returned {data : Bytes} {logs : List Storage.Log} {ps : List (String × List Nat × Nat)}
    {os cs : List Heard} {u : State} {F : State → Prop} (kind : l.kind = .returned)
    (is : l.data.den σ = data) (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs)
    (tables : l.tables σ s = u)
    (ls : logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = logs)
    (rs : (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = ps) (single : plain P rows = true)
    (into : ∀ t, F t → t = u.puts ps ∧ P.spec.Backs t (σ.balance (newest l.state.sent))) (long : ¬ lacks m low σ)
    (agree : ∀ w, passed P.spec (fun f => Ended w P m.outputs σ.frame.owner.val data logs F (play P.says w cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Heeds P m low σ s → l.Asks P m low rows σ s := by
  intro told
  subst is old hs tables ls rs
  unfold Leaf.Asks; rw [kind]
  refine ⟨long,fun g to stays => ?_⟩
  have told := (told long).after to
  obtain ⟨r,flow,data,logs,state⟩ := play_spared told fun w => passed_sound (agree w) g to stays
  have ⟨state,backs⟩ := into _ state
  exact ⟨r,play_done told flow,data,logs,state.trans (post_puts rows _) ▸ wrote_plain single,backs⟩

/-- The state also has values for tables without a place. The storage shows nothing of them. -/
theorem wrote_computed {gs : List (String × List Nat × Nat)} (single : plain P rows = true)
    (apart : (P.parts.all fun x => gs.all fun g => x.1 != g.1) = true) : Wrote P σ rows s ((post σ rows s).puts gs) := by
  intro x m ks shows
  rw [← wrote_plain single x m ks shows]
  unfold spread
  rw [State.puts_else fun g m' e => by simpa [e.1] using List.all_eq_true.mp (List.all_eq_true.mp apart x m) g m']

omit H in
theorem puts_append (gs ps : List (String × List Nat × Nat)) (s : State) : s.puts (gs ++ ps) = (s.puts ps).puts gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => funext t ks; simp only [List.cons_append,State.puts,ih]

/-- `asks_returned` with values `gs` for the tables that no storage cell holds. -/
theorem asks_computed {data : Bytes} {logs : List Storage.Log} {ps gs : List (String × List Nat × Nat)}
    {os cs : List Heard} {u : State} {F : State → Prop} (kind : l.kind = .returned)
    (is : l.data.den σ = data) (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs)
    (tables : l.tables σ s = u)
    (ls : logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = logs)
    (rs : (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = ps) (single : plain P rows = true)
    (apart : (P.parts.all fun x => gs.all fun g => x.1 != g.1) = true)
    (into : ∀ t, F t → t = u.puts (gs ++ ps) ∧ P.spec.Backs t (σ.balance (newest l.state.sent))) (long : ¬ lacks m low σ)
    (agree : ∀ w, passed P.spec (fun f => Ended w P m.outputs σ.frame.owner.val data logs F (play P.says w cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Heeds P m low σ s → l.Asks P m low rows σ s := by
  intro told
  subst is old hs tables ls rs
  unfold Leaf.Asks; rw [kind]
  refine ⟨long,fun g to stays => ?_⟩
  have told := (told long).after to
  obtain ⟨r,flow,data,logs,state⟩ := play_spared told fun w => passed_sound (agree w) g to stays
  have ⟨state,backs⟩ := into _ state
  exact ⟨r,play_done told flow,data,logs,(state.trans (puts_append ..)).trans (congrArg (State.puts · gs) (post_puts rows _)) ▸
    wrote_computed single apart,backs⟩

theorem asks_offered {x : Sent} {xs : List Sent} {a : World.Kind × Nat × Bytes} {n : Option Nat} {ms : List String} {u : State}
    {ps : List (String × List Nat × Nat)} {os cs : List Heard} {F : State → Prop} (sent : l.state.sent = x :: xs)
    (is : x.asks σ = a) (gas : x.gas = n) (open_ : x.during = ms) (old : l.before.map (·.heard σ) = os)
    (hs : l.since.map (·.heard σ) = cs) (tables : l.tables σ s = u)
    (rs : (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = ps) (single : plain P rows = true)
    (into : ∀ t, F t → t = u.puts ps ∧ P.spec.Backs t (unspent (σ.balance (newest xs)) (x.value.den σ))) (long : ¬ lacks m low σ)
    (agree : passed P.spec (fun f => Offered P a n ms F (play nothing .stuck cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Offers P m low rows σ s :=
  offers_open sent is gas open_ old hs tables (fun t h => ⟨by
    rw [show t = post σ rows u from Eq.trans (into t h).1 (by rw [← post_puts,rs])]; exact wrote_plain single,(into t h).2⟩) long agree

theorem offered_computed {x : Sent} {xs : List Sent} {a : World.Kind × Nat × Bytes} {n : Option Nat} {ms : List String} {u : State}
    {ps gs : List (String × List Nat × Nat)} {os cs : List Heard} {F : State → Prop} (sent : l.state.sent = x :: xs)
    (is : x.asks σ = a) (gas : x.gas = n) (open_ : x.during = ms) (old : l.before.map (·.heard σ) = os)
    (hs : l.since.map (·.heard σ) = cs) (tables : l.tables σ s = u)
    (rs : (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = ps) (single : plain P rows = true)
    (apart : (P.parts.all fun x => gs.all fun g => x.1 != g.1) = true)
    (into : ∀ t, F t → t = u.puts (gs ++ ps) ∧ P.spec.Backs t (unspent (σ.balance (newest xs)) (x.value.den σ))) (long : ¬ lacks m low σ)
    (agree : passed P.spec (fun f => Offered P a n ms F (play nothing .stuck cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Offers P m low rows σ s :=
  offers_open sent is gas open_ old hs tables (fun t h => ⟨by
    rw [show t = (post σ rows u).puts gs from Eq.trans (into t h).1 (by rw [puts_append,← post_puts,rs])]
    exact wrote_computed single apart,(into t h).2⟩) long agree

theorem founds_reverted {data : Bytes} {n : Nat} (kind : l.kind = .reverted)
    (is : l.data.den σ = data) (short : Scant P n σ → data = [])
    (fails : ¬ Scant P n σ → ∀ (w : Flow) (s : State), s.Blank →
      Failed w (fun _ => False) P (.reverted data) (P.spec.creation.flow P.spec true s (ctx σ.base σ.frame) (supplied P n σ))) :
    l.Founds P n rows σ := by
  subst is
  unfold Leaf.Founds; rw [kind]
  by_cases h : Scant P n σ
  · exact .inl ⟨h,short h⟩
  · obtain ⟨why,f,same⟩ := flow_spared fun w => fails h w _ fun _ _ => rfl
    exact .inr ⟨h,why,f.resolve_right Flow.Deserts.nowhere,same⟩

theorem founds_returned {logs : List Storage.Log} {ps : List (String × List Nat × Nat)}
    {n : Nat} {F : State → State → Prop} (kind : l.kind = .returned)
    (ls : l.state.logs.reverse.map (SLog.den σ) = logs)
    (rs : (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = ps) (single : plain P rows = true)
    (into : ∀ s t, F s t → t = s.puts ps ∧ P.spec.Backs t (σ.balance 0)) (long : ¬ Scant P n σ)
    (agree : ∀ (w : Flow) (s : State), s.Blank → Ended w P [] σ.frame.owner.val [] logs (F s)
      (P.spec.creation.flow P.spec true s (ctx σ.base σ.frame) (supplied P n σ))) :
    l.Founds P n rows σ := by
  subst ls rs
  unfold Leaf.Founds; rw [kind]
  obtain ⟨r,flow,_,logs,state⟩ := flow_spared fun w => agree w _ fun _ _ => rfl
  have ⟨state,backs⟩ := into _ _ state
  exact ⟨long,r,flow,logs,state.trans (post_puts rows _) ▸ wrote_plain single,backs⟩

theorem founds_computed {logs : List Storage.Log} {ps gs : List (String × List Nat × Nat)}
    {n : Nat} {F : State → State → Prop} (kind : l.kind = .returned)
    (ls : l.state.logs.reverse.map (SLog.den σ) = logs)
    (rs : (rows.map fun r => (r.table,r.keys.map (W.den σ),r.value.den σ)) = ps) (single : plain P rows = true)
    (apart : (P.parts.all fun x => gs.all fun g => x.1 != g.1) = true)
    (into : ∀ s t, F s t → t = s.puts (gs ++ ps) ∧ P.spec.Backs t (σ.balance 0)) (long : ¬ Scant P n σ)
    (agree : ∀ (w : Flow) (s : State), s.Blank → Ended w P [] σ.frame.owner.val [] logs (F s)
      (P.spec.creation.flow P.spec true s (ctx σ.base σ.frame) (supplied P n σ))) :
    l.Founds P n rows σ := by
  subst ls rs
  unfold Leaf.Founds; rw [kind]
  obtain ⟨r,flow,_,logs,state⟩ := flow_spared fun w => agree w _ fun _ _ => rfl
  have ⟨state,backs⟩ := into _ _ state
  exact ⟨long,r,flow,logs,(state.trans (puts_append ..)).trans (congrArg (State.puts · gs) (post_puts rows _)) ▸
    wrote_computed single apart,backs⟩

/-! With strings the code writes the words of a value and the specification names the value itself. -/

/-- Writes to the words of tables, newest first. -/
def putWords (w : Words) : List ((String × Piece) × List Nat × Nat) → Words
  | [] => w
  | (at_,ks,v) :: r => fun t p ks' => if (t = at_.1 ∧ p = at_.2) ∧ ks' = ks then v else putWords w r t p ks'

theorem written_put (rows : List Row) (w : Words) :
    putWords w (rows.map fun r => ((r.table,r.part),r.keys.map (W.den σ),r.value.den σ)) = written σ rows w := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    funext t p ks
    change (if (t = r.table ∧ p = r.part) ∧ ks = _ then _ else putWords w _ t p ks) =
      if (t = r.table ∧ p = r.part) ∧ ks = _ then _ else written σ rows w t p ks
    rw [ih]

omit H in
theorem putWords_else {ps : List ((String × Piece) × List Nat × Nat)} {w : Words} {t : String} {p : Piece} {ks : List Nat}
    (h : ∀ q ∈ ps, ¬ (t = q.1.1 ∧ ks = q.2.1)) : putWords w ps t p ks = w t p ks := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change (if (t = q.1.1 ∧ p = q.1.2) ∧ ks = q.2.1 then _ else putWords w ps t p ks) = _
    rw [ite_eq_right fun e => h q List.mem_cons_self ⟨e.1.1,e.2⟩]
    exact ih fun x m => h x (List.mem_cons_of_mem _ m)

/-- The tables `t` are those that these words, written to the storage of `u`, stand for. -/
def Fills (P : Package) (u : State) (ps : List ((String × Piece) × List Nat × Nat)) (t : State) : Prop :=
  ∀ x ∈ P.parts, ∀ ks, P.Sees x ks → spread t x.1 x.2 ks = putWords (spread u) ps x.1 x.2 ks

omit H in
theorem putWords_part {ps : List ((String × Piece) × List Nat × Nat)} {w : Words} {t : String} {p : Piece} {ks : List Nat}
    (h : ∀ q ∈ ps, ¬ ((t = q.1.1 ∧ p = q.1.2) ∧ ks = q.2.1)) : putWords w ps t p ks = w t p ks := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change (if (t = q.1.1 ∧ p = q.1.2) ∧ ks = q.2.1 then _ else putWords w ps t p ks) = _
    rw [ite_eq_right fun e => h q List.mem_cons_self e]
    exact ih fun x m => h x (List.mem_cons_of_mem _ m)

omit H in
/-- It suffices to compare the touched places. `ys` are the parts that storage and code hold, `zs` the places of the package.
The words of a long string are compared in the cells `ls`: for every string that the specification assigns, one cell for
each word that its place has room for. No field of the code is a long string. -/
theorem fills_of {u : State} {ps : List ((String × Piece) × List Nat × Nat)} (qs : List (String × List Nat × Nat))
    (xs ls : List (String × List Nat)) (ys : List (String × Piece)) (parts : P.parts = ys)
    (zs : List (String × Place)) (places : P.places = zs)
    (cover : (∀ q ∈ qs, (q.1,q.2.1) ∈ xs) ∧ (∀ p ∈ ps, p.1.2.plain = true → (p.1.1,p.2.1) ∈ xs) ∧
      ∀ p ∈ ps, p.1.2 = .long → (p.1.1,p.2.1) ∈ ls)
    (longs : P.longs = true) (short : (P.holes.all fun h => h.part.plain) = true) (fixed : P.fixedLanes = true)
    (words : ∀ z ∈ zs, z.2.part = .long → ∀ q ∈ qs, q.1 = z.1 → ∀ j, j < P.behind z.2 → (z.1,q.2.1 ++ [j]) ∈ ls)
    (each : ∀ x ∈ xs, ∀ y ∈ ys, y.1 = x.1 → y.2.plain = true →
      y.2.of (u.puts qs x.1 x.2) = putWords (spread u) ps x.1 y.2 x.2)
    (lanes : ∀ y ∈ ys, y.2.isLane = true →
      spread (u.puts qs) y.1 y.2 [] = putWords (spread u) ps y.1 y.2 [])
    (each_long : ∀ x ∈ ls, ∀ y ∈ ys, y.1 = x.1 → y.2 = .long →
      Piece.long.at x.2 (u.puts qs x.1 x.2.dropLast) = putWords (spread u) ps x.1 .long x.2) :
    Fills P u ps (u.puts qs) := by
  have plain : ∀ y ∈ ys, y.2.plain = true → ∀ ks, spread (u.puts qs) y.1 y.2 ks = putWords (spread u) ps y.1 y.2 ks := by
    intro y m long ks
    by_cases mem : (y.1,ks) ∈ xs
    · rw [spread_of _ _ long]; exact each _ mem y m rfl long
    · have same := (Piece.at_plain long ks 0).1
      unfold spread
      rw [putWords_part fun p mp e => mem (by rw [e.1.1,e.2]; exact cover.2.1 p mp (e.1.2 ▸ long))]
      rw [same,State.puts_outside cover.1 _ _ mem]
  intro x m ks shows
  rw [parts] at m
  rcases shows with ⟨y,my,e1,e2,valid⟩ | ⟨h,mh,e1,e2⟩
  rotate_left
  · have long : x.2.plain = true := by
      have := List.all_eq_true.mp short h mh
      rw [← e2]; simpa using this
    exact plain x m long ks
  obtain ⟨t,p⟩ := x
  dsimp only at e1 e2 m ⊢
  subst e1 e2
  by_cases lane : y.2.part.isLane = true
  · rw [(P.lane_cell fixed my lane ks).mp valid]
    exact lanes _ m lane
  by_cases long : y.2.part = .long
  rotate_left
  · exact plain _ m (by simp [Piece.plain,lane,long]) ks
  have mz : y ∈ zs := places ▸ my
  by_cases mem : (y.1,ks) ∈ ls
  · unfold spread; rw [long]; exact each_long _ mem _ m rfl long
  obtain ⟨split,lt⟩ := P.long_cell longs my long valid
  have unwritten : ∀ q ∈ qs, ¬ (y.1 = q.1 ∧ ks.dropLast = q.2.1) := fun q mq e =>
    mem (by rw [split,e.2]; exact words y mz long q mq e.1.symm _ lt)
  unfold spread
  rw [putWords_part fun p mp e => mem (by rw [e.1.1,e.2]; exact cover.2.2 p mp (e.1.2.symm.trans long))]
  rw [long,Piece.keys_long,State.puts_else unwritten]

theorem asks_written {data : Bytes} {logs : List Storage.Log} {ps : List ((String × Piece) × List Nat × Nat)}
    {os cs : List Heard} {u : State} {F : State → Prop} (kind : l.kind = .returned)
    (is : l.data.den σ = data) (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs)
    (tables : l.tables σ s = u)
    (ls : logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = logs)
    (rs : (rows.map fun r => ((r.table,r.part),r.keys.map (W.den σ),r.value.den σ)) = ps)
    (into : ∀ t, F t → Fills P u ps t ∧ P.spec.Backs t (σ.balance (newest l.state.sent))) (long : ¬ lacks m low σ)
    (agree : ¬ lacks m low σ → ∀ w, passed P.spec (fun f => Ended w P m.outputs σ.frame.owner.val data logs F (play P.says w cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Heeds P m low σ s → l.Asks P m low rows σ s := by
  intro told
  subst is old hs tables ls rs
  unfold Leaf.Asks; rw [kind]
  refine ⟨long,fun g to stays => ?_⟩
  have told := (told long).after to
  obtain ⟨r,flow,data,logs,state⟩ := play_spared told fun w => passed_sound (agree long w) g to stays
  have ⟨state,backs⟩ := into _ state
  refine ⟨r,play_done told flow,data,logs,?_,backs⟩
  unfold Fills at state; rwa [written_put] at state

theorem offers_written {x : Sent} {xs : List Sent} {a : World.Kind × Nat × Bytes} {n : Option Nat} {ms : List String} {u : State}
    {ps : List ((String × Piece) × List Nat × Nat)} {os cs : List Heard} {F : State → Prop} (sent : l.state.sent = x :: xs)
    (is : x.asks σ = a) (gas : x.gas = n) (open_ : x.during = ms) (old : l.before.map (·.heard σ) = os)
    (hs : l.since.map (·.heard σ) = cs) (tables : l.tables σ s = u)
    (rs : (rows.map fun r => ((r.table,r.part),r.keys.map (W.den σ),r.value.den σ)) = ps)
    (into : ∀ t, F t → Fills P u ps t ∧ P.spec.Backs t (unspent (σ.balance (newest xs)) (x.value.den σ))) (long : ¬ lacks m low σ)
    (agree : ¬ lacks m low σ → passed P.spec (fun f => Offered P a n ms F (play nothing .stuck cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Offers P m low rows σ s :=
  offers_open sent is gas open_ old hs tables (fun t h => ⟨by
    have h := (into t h).1
    unfold Fills at h; rw [← rs,written_put] at h; exact h,(into t h).2⟩) long (agree long)

theorem founds_written {logs : List Storage.Log} {ps : List ((String × Piece) × List Nat × Nat)}
    {n : Nat} {F : State → State → Prop} (kind : l.kind = .returned)
    (ls : l.state.logs.reverse.map (SLog.den σ) = logs)
    (rs : (rows.map fun r => ((r.table,r.part),r.keys.map (W.den σ),r.value.den σ)) = ps)
    (into : ∀ s t, F s t → Fills P s ps t ∧ P.spec.Backs t (σ.balance 0)) (long : ¬ Scant P n σ)
    (agree : ¬ Scant P n σ → ∀ (w : Flow) (s : State), s.Blank → Ended w P [] σ.frame.owner.val [] logs (F s)
      (P.spec.creation.flow P.spec true s (ctx σ.base σ.frame) (supplied P n σ))) :
    l.Founds P n rows σ := by
  subst ls rs
  unfold Leaf.Founds; rw [kind]
  obtain ⟨r,flow,_,logs,state⟩ := flow_spared fun w => agree long w _ fun _ _ => rfl
  have ⟨state,backs⟩ := into _ _ state
  refine ⟨long,r,flow,logs,?_,backs⟩
  unfold Fills at state; rwa [written_put] at state

omit H in
theorem slice_word (x : Nat) : EVM.slice (write 32 x) 0 32 = write 32 x := by
  have := slice_all (write 32 x)
  rwa [write_length] at this

omit H in
/-- Memory that the code never wrote, against one word of zeros and what follows it. -/
theorem blank_eq {off n k m x : Nat} {r r' : Bytes} (size : n = k+m) (zero : x = 0)
    (rest : EVM.slice [] 0 m ++ r = r') : EVM.slice [] off n ++ r = write k x ++ r' := by
  have zeros : write k 0 = List.replicate k 0 := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [write,ih rfl,Nat.zero_div]; rfl
  subst size zero rest
  rw [slice_nil,slice_nil,zeros,← List.append_assoc,List.replicate_append_replicate]

omit H in
theorem blank_end {off : Nat} {r r' : Bytes} (rest : r = r') : EVM.slice [] off 0 ++ r = r' := by
  rw [slice_nil]; exact rest

omit H in
/-- Fewer than four bytes cannot spell a selector that ends in a nonzero byte. -/
theorem selector_short (d : Bytes) : d.length < 4 → (read 32 d >>> 224) % 256 = 0 := by
  intro h
  rw [EVM.selector,EVM.read_split 3 1,List.drop_eq_nil_of_le (by omega)]
  have : read 1 ([] : Bytes) = 0 := read_zeros 1 0
  rw [this]; omega

omit H in
theorem shr_zero (x n : Nat) : x >>> n = 0 ↔ x < 2^n := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos n
  omega

end

/-- What the types of the tables say about one entry. -/
theorem entry_has {p : Core.Spec} {s : State} (valid : Valid p s) (i : Nat) (h : i < p.tables.length)
    (ks : List Nat) : p.tables[i].value.has (s p.tables[i].name ks) = true :=
  valid.1 _ (List.getElem_mem h) ks

end Hence.Core.Exec

/- Every `simp` here runs with `-implicitDefEqProofs`. Otherwise the kernel has to
find the unfolding itself and expands numbers of 256 bits. -/
namespace Hence.Core.Verify
open Lean Meta Elab Tactic

/-- Runs `x` on a copy of the goal and assigns the finished proof. Otherwise the parts
of a long proof are put together only at the end, once for every goal around them. -/
def closed {α : Type} (g : MVarId) (x : MVarId → TacticM α) : TacticM α := g.withContext do
  let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  let a ← x m.mvarId!
  g.assign (ShareCommon.shareCommon' (← instantiateMVars m))
  return a

/-- What the prover knows about the package. -/
structure Known where
  package : Expr
  spec : Core.Spec
  /-- The term that stands for `spec`, unless it is the specification of the package. -/
  theory : Option Expr := none
  leaf : Name
  low : Name
  method : Name
  flow : Name
  kind : Exec.Kind
  inputs : List Spec.Slot
  /-- The constructor starts from empty tables. Nothing else is known there. -/
  first : Bool := false
  /-- Where the tables live: entry, field and the entry itself. -/
  homes : List (String × Place × Nat × Storage.Entry) := []
  /-- The tables whose entries stand in the code. -/
  graves : List Spec.Table := []
  /-- The transient slot of the lock, if the method runs only while it is zero. -/
  guard : Option Nat := none
  /-- Block times are below this power of two. -/
  clock : Option Nat := none
  /-- The path ends at a call that leaves methods open. -/
  offers : Bool := false
  /-- The path gives up without data after it has asked a library. The case that a library did not answer needs no
  proof, see `Leaf.Answered`. -/
  quits : Bool := false
  /-- The last call that left methods open. The tables at the end are read after it. -/
  epoch : Nat := 0
  /-- Tables of single words. -/
  words : List String := []
  /-- The tables without cells, with the value that an invariant gives them, see `Package.recipes`. -/
  computed : List (String × Spec.Expr × Option (String × Spec.Expr)) := []
  /-- The places of the tables, if strings are stored or received. -/
  texts : Option (List (String × Place)) := none
  /-- The parts of the tables that storage and code hold. -/
  parts : List (String × Piece) := []
  /-- The places of long strings with the number of words behind the hash of each. -/
  behind : List (String × Place × Nat) := []
  /-- Bounds of tables that every history keeps. -/
  limits : List Spec.Limit := []
  /-- Where the theorems about every valid state are, see `onceForAll`. -/
  facts : Name := .anonymous
  /-- Offset of the first argument in its buffer. -/
  start : Nat := 4
  /-- The numbers that have answered a choice of the specification on this path. -/
  picked : Array Expr := #[]
  /-- Turns what a certified callee guarantees about an answer into facts about numbers, in one or
  more cases. -/
  learn : MVarId → FVarId → TacticM (List MVarId) := fun g h => return [← g.clear h]

def Known.source (k : Known) : MetaM Expr := match k.theory with
  | some e => return e
  | none => mkAppM ``Package.spec #[k.package]

/-- One goal through a tactic script. -/
def script (g : MVarId) (t : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
  let old ← getGoals
  setGoals [g]
  try
    evalTactic (← t)
    let new ← getUnsolvedGoals
    setGoals old
    return new
  catch e => setGoals old; throw e

/-! ### Simplification

The simplifier never relies on definitional unfolding in the kernel: with
implicit steps the kernel expands numbers of 256 bits. -/

/-- Definitions that turn lists of updates, values and wire data into numbers. -/
def lists : List Name := [``Spec.touched,``Spec.deltas,``Spec.clash,``Spec.assigned,``Spec.debits,
  ``Spec.credits,``Spec.solved,``Spec.result_assigned,``Spec.Sound,``Spec.Reaches,``Spec.Settles,``Spec.besides,``Spec.State.puts,
  ``Spec.Ty.has,``Spec.Ty.bound,``Spec.Rule.Keeps,``Spec.Expr.True,``Spec.Expr.eval,``Spec.evalAll,
  ``Spec.Op.apply,``Spec.nobody,``Spec.Ctx.get]

/- Between a value and its word the simplifier needs these equations as theorems. If it unfolds the two functions, no proof
says so, and the kernel finds out itself whether `Wire.word (.uint 256) (w % 256)` is `w % 256`. It unfolds the remainder of a
word of the calldata for that and does not come to an end. -/
theorem word_bytes {n v : Nat} : Abi.Wire.word (.bytes n) v = v * 2^(8*(32-n)) := rfl
theorem word_plain {w : Spec.Wire} {v : Nat} (h : ∀ n, w = .bytes n → False) : Abi.Wire.word w v = v := by
  cases w <;> first | rfl | exact (h _ rfl).elim
theorem value_bytes {n w : Nat} :
    Abi.Wire.value (.bytes n) w = if w % 2^(8*(32-n)) = 0 then w / 2^(8*(32-n)) else EVM.modulus := rfl
theorem value_plain {x : Spec.Wire} {w : Nat} (h : ∀ n, x = .bytes n → False) : Abi.Wire.value x w = w := by
  cases x <;> first | rfl | exact (h _ rfl).elim

/-- Which arguments a call has. -/
def inputs_ : List Name := [``Exec.lacks,``Abi.lies,``Abi.received,``Abi.head,``Abi.split,``Abi.values,``value_bytes,``value_plain,
  ``List.range,``List.range.loop]

def wire : List Name := [``Spec.flat,``Abi.Wire.words,``word_bytes,``word_plain,``Abi.encode,``Abi.layout,``Abi.heads,``Abi.tail]

/-- Conjunctions, membership and bit tests of a path. -/
def facts_ : List Name := [``List.forall_mem_cons,``List.not_mem_nil,``false_implies,
  ``implies_true,``and_true,``List.map_cons,``List.map_nil,``Spec.bool_num,``Spec.both_num,
  ``Spec.num_both_not,``Spec.num_both_yes,``Spec.num_either_yes,``Spec.num_either_not,``ne_eq,
  ``Classical.not_not,``Nat.or_eq_zero_iff,``Exec.shr_zero,``Nat.not_lt,``Nat.not_le,
  ``List.drop_zero,``Piece.keys_compact,``Piece.keys_limbLow,``Piece.keys_limbHigh,``Piece.keys_spill,``Piece.at_compact,``Piece.at_limbLow,``Piece.at_limbHigh,``Piece.at_spill,
  ``Piece.keys_lane,``Piece.at_lane,``Piece.keys_whole,``Piece.keys_length,``Piece.keys_word,``Piece.keys_head,``Piece.at_whole,
  ``Piece.at_length,``Piece.at_word,``Piece.at_head,``Piece.at_long,``Piece.keys_long,``List.getLast?_singleton,
  ``List.getLast?_cons_cons,``List.dropLast_singleton,``List.dropLast_cons_cons,``Option.getD_some]

/-- The invariant of a loop as a statement about numbers. -/
def laws_ : List Name := [``Exec.Owed.holds,``Exec.Law.holds,``Exec.Rank.den,``Exec.Num.den,``Exec.NumOp.eval,
  ``Exec.Rel.holds,``Exec.curve,``List.getElem?_cons_zero,``List.getElem?_cons_succ,``Option.getD_some,``true_and]

private theorem num_known {v : List Nat} {n : Nat} {o : Exec.NumOp} {a b c : Nat} (h : Nat.beq (o.eval a b) c = true) :
    Exec.Num.den v n (.op o (.lit a) (.lit b)) = c := Nat.eq_of_beq_eq_true h

/-- A number that a hint writes as `2^100`, computed before the term around it is unfolded. In `w / 2^100` the kernel would
otherwise have to see both at once, and it counts then. This cannot be a rule about every power: the type of an address
contains one, and in a type only a step without a proof can compute it. -/
simproc_decl numKnown (Exec.Num.den _ _ (Exec.Num.op _ (Exec.Num.lit _) (Exec.Num.lit _))) := fun e => do
  let_expr Exec.Num.den _ _ t ← e | return .continue
  let_expr Exec.Num.op o x y ← t | return .continue
  let (some a,some b) := (x.appArg!.nat? <|> x.appArg!.rawNatLit?,y.appArg!.nat? <|> y.appArg!.rawNatLit?) | return .continue
  let .const name _ := o | return .continue
  if name == ``Exec.NumOp.pow && (a > 2 || b > 512) then return .continue
  let some c := (match name with
    | ``Exec.NumOp.add => some (a+b) | ``Exec.NumOp.sub => some (a-b) | ``Exec.NumOp.mul => some (a*b)
    | ``Exec.NumOp.div => some (a/b) | ``Exec.NumOp.mod => some (a%b) | ``Exec.NumOp.pow => some (a^b) | _ => none) | return .continue
  -- the kernel computes both sides of the comparison
  let proof := mkAppN (.const ``num_known []) #[e.getArg! 0,e.getArg! 1,o,x.appArg!,y.appArg!,mkNatLit c,← mkEqRefl (.const ``true [])]
  return .done {expr := mkNatLit c, proof? := some proof}

/-- A simplifier over the rules of this library, the given names and proofs. -/
def rules (full : Bool) (decls : List Name) (proofs : Array Expr := #[]) :
    MetaM (Simp.Context × Simp.SimprocsArray) := do
  let mut thms ← if full then getSimpTheorems else pure {}
  -- lengths of answers and atoms of the environment are natural numbers and stay so,
  -- and `Spec.none_some` puts the defined case first
  for d in [``ite_not,``Classical.ite_not,``Fin.val_eq_zero_iff,``Fin.val_inj,``List.length_eq_zero_iff,``List.length_pos_iff] do
    if thms.isLemma (.decl d) then thms := thms.eraseCore (.decl d)
  for d in decls do
    if ← isProp (← getConstInfo d).type then thms ← thms.addConst d
    else thms ← thms.addDeclToUnfold d
  for h in proofs, i in [0:proofs.size] do
    thms ← thms.add (.other (.num `fact i)) #[] h
  let mut sets := #[thms]
  for a in [`core_word,`core_flow,`core_trace] do
    let some ext ← getSimpExtension? a | throwError "no rules {a}"
    sets := sets.push (← ext.getTheorems)
  -- the heartbeats limit the work, not the number of steps
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false, maxSteps := 5000000}) (simpTheorems := sets)
    (congrTheorems := ← getSimpCongrTheorems)
  let mut own ← ({} : Simprocs).add ``Spec.named_brief true
  own ← own.add ``Spec.piece_known true
  for d in [``Spec.text_known,``Spec.line_choice,``Spec.line_picks,``Spec.avoids_first,``Spec.spread_first] do
    own ← own.add d false
  own ← own.add ``numKnown false
  return (ctx,#[← Core.Tactic.simprocs,own])

/-- Simplifies the goal. `none` when it is closed. -/
def simpGoal (g : MVarId) (full : Bool) (decls : List Name) (proofs : Array Expr := #[]) :
    MetaM (Option MVarId) := g.withContext do
  let (ctx,procs) ← rules full decls proofs
  return (← simpTarget g ctx procs).1

/-- Simplifies one fact. `none` when it is false. -/
def simpFact (g : MVarId) (h : FVarId) (full : Bool) (decls : List Name)
    (proofs : Array Expr := #[]) : MetaM (Option (FVarId × MVarId)) := g.withContext do
  let (ctx,procs) ← rules full decls proofs
  let (r,_) ← simp (← instantiateMVars (← h.getType)) ctx procs
  if r.expr.isConstOf ``False then
    g.assign (← mkFalseElim (← g.getType) (← r.mkCast (.fvar h)))
    return none
  if r.proof?.isNone && r.expr == (← instantiateMVars (← h.getType)) then return some (h,g)
  let (h',g') ← Core.Tactic.haveFact g (← h.getUserName) r.expr (← r.mkCast (.fvar h))
  return some (h',← g'.tryClear h)

/-- `e` in normal form with a proof. -/
def simpTerm (e : Expr) (full : Bool) (decls : List Name) (proofs : Array Expr := #[]) :
    MetaM (Expr × Expr) := do
  let (ctx,procs) ← rules full decls proofs
  let (r,_) ← simp e ctx procs
  return (r.expr,← r.getProof)

theorem not_imp_iff (p q : Prop) : ¬(p → q) ↔ p ∧ ¬q := Classical.not_imp
theorem or_not_iff (p q : Prop) : ¬(p ∨ q) ↔ ¬p ∧ ¬q := not_or

/-- Conjunctions become separate facts. Closed when one of them is false. -/
partial def scatter (g : MVarId) (h : FVarId) (name : Name := `h) : MetaM (Option (MVarId)) := g.withContext do
  let t ← whnfR (← instantiateMVars (← h.getType))
  if t.isConstOf ``False then
    g.assign (← mkFalseElim (← g.getType) (.fvar h)); return none
  if t.isConstOf ``True then return some (← g.clear h)
  if t.isAppOfArity ``And 2 then
    let g ← g.assert name t.appArg! (← mkAppM ``And.right #[.fvar h])
    let (b,g) ← g.intro1
    let g ← g.assert name t.appFn!.appArg! (← g.withContext <| mkAppM ``And.left #[.fvar h])
    let (a,g) ← g.intro1
    let g ← g.tryClear h
    let some g ← scatter g a name | return none
    return ← scatter g b name
  if let some p := t.not? then
    -- `¬(p → q)` and `¬(p ∨ q)` are two facts, `¬¬p` is one
    let p ← whnfR p
    let mut two : Option Expr := none
    if p.isAppOfArity ``Or 2 then two := some (← mkAppM ``or_not_iff #[p.appFn!.appArg!,p.appArg!])
    else if p.isAppOfArity ``Not 1 then two := some (mkApp (.const ``Classical.not_not []) p.appArg!)
    else if let .forallE _ a b _ := p then
      if !b.hasLooseBVars && !b.isConstOf ``False && (← isProp a) then two := some (← mkAppM ``not_imp_iff #[a,b])
    if let some same := two then
      let (h',g) ← Core.Tactic.haveFact g name (← whnfR (← inferType same)).appArg! (← mkAppM ``Iff.mp #[same,.fvar h])
      return ← scatter (← g.tryClear h) h' name
  -- a fact that is already there
  for d in ← getLCtx do
    if d.fvarId != h && !d.isImplementationDetail && d.type == t then return some (← g.tryClear h)
  -- who looks for a fact sees its type, not a metavariable that stands for it
  if (← h.getType).hasExprMVar then return some (← g.replaceLocalDeclDefEq h t)
  return some g

theorem other_number {x m n : Nat} (is : x = n) (no : Nat.beq m n = false) : ¬ x = m :=
  fun h => Nat.ne_of_beq_eq_false no (h.symm.trans is)

/-- Drops an alternative of a fact `a ∨ b` that another fact excludes. A call of a library failed, or nobody was
there, or its answer is right, and the code has tested whether it failed and how long the answer is. -/
partial def alternatives (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if d.isImplementationDetail then return out else return out.push (d.fvarId,← instantiateMVars d.type)
  for (h,t) in facts do
    let_expr Or a b := t | continue
    -- the opposite is known, or the same term is another number
    let excluded := fun (p : Expr) => do
      if let some (no,_) := facts.find? fun (_,u) => u.not? == some p then return some (.fvar no)
      let some (_,x,m) := p.eq? | return none
      let some m' := m.nat? | return none
      for (is,u) in facts do
        let some (_,y,n) := u.eq? | continue
        let (is,n) ← if x == y then pure (.fvar is,n) else if x == n then pure (← mkEqSymm (.fvar is),y) else continue
        let some n' := n.nat? | continue
        if m' ≠ n' then
          return some (← mkAppOptM ``other_number #[none,some m,none,some is,some (← mkEqRefl (.const ``Bool.false []))])
      return none
    let proof ← match ← excluded a with
      | some no => mkAppM ``Or.resolve_left #[.fvar h,no]
      | none => match ← excluded b with
        | some no => mkAppM ``Or.resolve_right #[.fvar h,no]
        | none => continue
    let (rest,g) ← Core.Tactic.haveFact g `h (← inferType proof) proof
    let some g ← scatter (← g.tryClear h) rest | return none
    return ← alternatives g
  return some g

/-- Introduces a proof as a fact. -/
def note (g : MVarId) (proof : Expr) (name : Name := `fact) : MetaM (FVarId × MVarId) :=
  g.withContext do
    Core.Tactic.haveFact g name (← instantiateMVars (← inferType proof)) proof

/-- The unknowns of a term: variables and entries of tables. -/
private partial def unknowns (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  match e with
  | .fvar _ => if out.contains e then out else out.push e
  | .app .. =>
    if e.getAppFn.isFVar && !e.hasLooseBVars then (if out.contains e then out else out.push e)
    else e.getAppArgs.foldl (fun out a => unknowns a out) out
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => unknowns b out
  | _ => out

/-- Propositions of the context. -/
private def factsOf : MetaM (Array (FVarId × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← Core.Tactic.isFact d.type then out := out.push (d.fvarId,← instantiateMVars d.type)
  return out

/-- Names that the context gives to terms. -/
private def namesOf (facts : Array (FVarId × Expr)) : Array (Expr × Expr × FVarId) :=
  let numbers := Core.Tactic.definitions (facts.map (·.2))
  facts.zipIdx.foldl (init := #[]) fun out ((h,t),i) => match t.eq? with
    | some (_,a,b) =>
      let own := match a with
        | .fvar v => (numbers[v]?).elim (!a.occurs b && !out.any (·.1 == a)) (· == i)
        | _ => false
      if own then out.push (a,b,h) else out
    | none => out

/-- Leaves of a term. A name counts as what it stands for. -/
private partial def leaves (weight : FVarId → Nat) (e : Expr) : Nat :=
  match e with
  | .fvar x => weight x
  | .app .. =>
    if e.getAppFn.isFVar || e.isAppOf ``OfNat.ofNat then 1
    else e.getAppArgs.foldl (fun n a => n + leaves weight a) 0
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => leaves weight b
  | .lit _ | .bvar _ => 1
  | _ => 0

/-- Facts for linear arithmetic. A wide computation says nothing linear, and its
divisions and remainders would only slow the search down. -/
private def facts (g : MVarId) : MetaM (List Expr) := g.withContext do
  let all ← factsOf
  let names := namesOf all
  let mut weights : Core.Tactic.VarMap Nat := {}
  for d in ← getLCtx do
    if let some (_,t,_) := names.find? (·.1 == d.toExpr) then
      weights := weights.insert d.fvarId (leaves (weights.getD · 1) t)
  let small := all.filter fun (_,t) => leaves (weights.getD · 1) t ≤ 40
  return (small.map fun (h,_) => Expr.fvar h).toList

/-- A fact on which the linear solver need not split. -/
private def plain (fact : Expr) : MetaM Bool := do
  let t ← instantiateMVars (← inferType fact)
  return (t.find? fun e => e.isAppOf ``ite || e.isAppOf ``Or || e.isAppOf ``HMod.hMod || e.isAppOf ``HDiv.hDiv ||
    e.isForall || (e.isAppOfArity ``Not 1 && !e.appArg!.isAppOf ``Eq)).isNone

/-- The facts that speak of the unknowns of `t`, and those that speak of the unknowns in these, at most 64. -/
private def connected (t : Expr) (fs : List Expr) : MetaM (List Expr) := do
  let mut rest ← fs.toArray.mapM fun f => return (f,unknowns (← instantiateMVars (← inferType f)))
  let mut known := unknowns t
  let mut out := []
  for _ in [0:2] do
    let (near,far) := rest.partition fun (_,us) => us.any known.contains
    out := out ++ near.toList.map (·.1)
    rest := far
    for (_,us) in near do for u in us do unless known.contains u do known := known.push u
  return out.take 64

/-- Linear arithmetic without cases, first on the plain facts. This only tests
whether a branch is worth following, so it must stay quick. With `about` it takes the facts around this statement:
the solver works through all that it gets, and a path has hundreds of facts. -/
private def omega (g : MVarId) (about : Option Expr := none) : MetaM Bool := do
  let all ← facts g
  let all ← g.withContext <| match about with
    | some t => connected t all
    | none => pure all
  -- Most branches are alive, and `omega` needs a hundred times the work of a solver to find nothing.
  let numbers ← g.withContext <| all.filterM fun h => return Core.Tactic.numeric (← instantiateMVars (← inferType h))
  match ← g.withContext <| Core.Tactic.z3? numbers (mkConst ``False) with
  | (.proved,some pf) => g.assign pf; return true
  | (.refuted,_) => return false
  | _ => pure ()
  let all ← g.withContext <| all.mapM fun h => do
    -- `x ≠ 0` would be two cases
    let some p := (← instantiateMVars (← inferType h)).not? | return h
    let some (ty,a,b) := p.eq? | return h
    unless ty.isConstOf ``Nat do return h
    if b.nat? == some 0 then mkAppM ``Nat.pos_of_ne_zero #[h]
    else if a.nat? == some 0 then mkAppM ``Nat.pos_of_ne_zero #[← mkAppM ``Ne.symm #[h]]
    else return h
  -- the solver cannot stop once it eliminates a product under a remainder
  let all ← g.withContext <| all.filterM fun h => do
    let t ← instantiateMVars (← inferType h)
    return !((t.find? (·.isAppOf ``HMod.hMod)).isSome && (t.find? (·.isAppOf ``HMul.hMul)).isSome)
  let all ← g.withContext <| Tactic.unchained all
  let some_ ← g.withContext <| all.filterM fun f => plain f
  for fs in if some_.length == all.length then [all] else [some_,all] do
    let s ← saveState
    let run : MetaM Unit := Omega.omega fs g {splitDisjunctions := false}
    if (← try Tactic.limited 30000 run catch _ => pure none).isSome then return true
    s.restore
  return false

theorem masked_right {a m b : Nat} (h : m < b) : a &&& m < b := Nat.lt_of_le_of_lt Nat.and_le_right h
theorem masked_left {a m b : Nat} (h : m < b) : m &&& a < b := Nat.lt_of_le_of_lt Nat.and_le_left h

/-- A masked word is at most its mask. Linear arithmetic does not see this. -/
private def masked? (g : MVarId) : MetaM Bool := g.withContext do
  let (``LT.lt,#[_,_,e,b]) := (← instantiateMVars (← g.getType)).getAppFnArgs | return false
  let (``HAnd.hAnd,#[_,_,_,_,x,y]) := e.getAppFnArgs | return false
  let some most := b.nat? | return false
  for (m,rule) in [(y,``masked_right),(x,``masked_left)] do
    if let some n := m.nat? then
      if n < most then
        let [h] ← g.applyConst rule | return false
        h.assign (← mkDecideProof (← h.getType))
        return true
  return false

/-- Linear arithmetic over the local facts, with `near` over those around the goal. The goal stays open on failure. -/
partial def linear (g : MVarId) (near := false) : MetaM Bool := do
  let s ← saveState
  if ← masked? g then return true
  if let some (ty,_,_) := (← instantiateMVars (← g.getType)).eq? then
    if ty.isConstOf ``Nat then
      for g in ← g.applyConst ``Nat.le_antisymm do
        unless ← linear g near do s.restore; return false
      return true
  let about ← if near then some <$> (do instantiateMVars (← g.getType)) else pure none
  match ← g.falseOrByContra with
  | none => return true
  | some g =>
    if ← omega g about then return true
    s.restore; return false

/-- Splits conjunctions of a goal. -/
partial def pieces (g : MVarId) : MetaM (List MVarId) := do
  if (← g.getType').isAppOfArity ``And 2 then
    let gs ← g.applyConst ``And.intro
    return (← gs.mapM pieces).flatten
  return [g]

/-- Closes a goal whose assumptions contradict each other as they stand, without the cases of any of them. -/
private def denied? (g : MVarId) : MetaM Bool := do
  let s ← saveState
  if ← omega (← g.exfalso) then return true
  s.restore
  return false

/-- Closes a goal if a test of several conditions at once has failed although each of them holds. This tries every such
fact of the context, so on a long path it costs much more than `denied?`. With a condition `about` it tries those that
have an unknown in common with it: the others were tried without it. -/
private def refuted? (g : MVarId) (about : Option Expr := none) : MetaM Bool := do
  let near ← about.mapM fun t => g.withContext do
    -- what a name stands for belongs to the condition
    let mut found := unknowns t
    let facts ← factsOf
    let mut i := 0
    while i < found.size do
      let x := found[i]!
      for (_,p) in facts do
        if let some (_,a,b) := p.eq? then if a == x && a.isFVar then found := unknowns b found
      i := i+1
    return found
  let s ← saveState
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let some p := (← g.withContext <| instantiateMVars d.type).not? | continue
    unless p.isAppOfArity ``And 2 do continue
    if let some near := near then unless (unknowns p).any near.contains do continue
    let g ← g.exfalso
    let all ← g.withContext <| mkFreshExprSyntheticOpaqueMVar p
    g.assign (.app d.toExpr all)
    let mut holds := true
    for g in ← pieces all.mvarId! do
      if holds then
        unless ← linear g (near := true) do holds := false
    if holds then return true
    s.restore
  return false

/-- Closes a goal whose assumptions contradict each other linearly. -/
def dead? (g : MVarId) : MetaM Bool := do
  if ← denied? g then return true
  refuted? g

/-- The branches of a condition that the path does not contradict. `tested` says that the facts before the condition have
passed this test. Then a branch that contradicts them leaves nothing to ask about the other one, which they imply.
The path has decided most conditions of the specification, and the full test of the branch that lives costs more than
all other work on them. -/
private def alive (gs : Array MVarId) (condition : Expr) (tested : Bool) : MetaM (Array MVarId) := do
  if tested then
    if gs.size < 2 then return gs
    for g in gs, i in [0:gs.size] do
      if ← denied? g then return gs.eraseIdx! i
    return ← gs.filterM fun g => return !(← refuted? g condition)
  gs.filterM fun g => return !(← dead? g)

/-- A fact that arithmetic cannot use. Terms of the machine must not become atoms:
the kernel would unfold them to compare two sums. -/
private def foreign (t : Expr) : Bool :=
  let heads := [``Exec.Val.WF,``Spec.Valid,``Exec.Lowered.Holds,``Spec.Total,``Spec.State.Blank]
  t.isAppOf ``Exec.W.den || (t.find? (·.isConstOf ``Exec.W.den)).isSome ||
    heads.any t.isAppOf || (t.find? (·.isConstOf ``Spec.Expr.True)).isSome

/-- Once reads have been substituted, their rewrite rules must not be unfolded into new
arithmetic facts about the raw machine variables when naming or splitting words. -/
private def clearRewrites (g : MVarId) : MetaM MVarId := do
  let mut used := #[]
  for d in (← g.getDecl).lctx do
    if !d.isImplementationDetail && d.userName.eraseMacroScopes == `rewrites then
      used := used.push d.fvarId
  Core.Tactic.clearAll g used

/-- Drops what arithmetic cannot use. A fact called `rewrites` has rewritten the other ones and says no more than they do now.
A case distinction can have unfolded its left side, and there a word still has the name of the code: next to the other facts
the arithmetic would take it for another number. -/
def tidy (g : MVarId) : MetaM MVarId := do
  let mut far := #[]
  for d in (← g.getDecl).lctx do
    unless d.isImplementationDetail do
      if d.userName.eraseMacroScopes == `rewrites || foreign (← instantiateMVars d.type) then far := far.push d.fvarId
  Core.Tactic.clearAll g far

/-- Keeps the facts of at most `limit` leaves that are connected with the goal.
A path carries wide computations, and most goals need none of them. The second
result is the number of facts left out. -/
private def light (g : MVarId) (limit : Nat) : MetaM (MVarId × Nat) := g.withContext do
  let facts ← factsOf
  let names := namesOf facts
  let mut weights : Core.Tactic.VarMap Nat := {}
  let mut behind : Core.Tactic.VarMap (Array Expr) := {}
  -- a name speaks about earlier ones
  for d in ← getLCtx do
    if let some (_,t,_) := names.find? (·.1 == d.toExpr) then
      weights := weights.insert d.fvarId (leaves (weights.getD · 1) t)
      let base := (unknowns t).foldl (init := #[]) fun out e =>
        (if e.isFVar then behind.getD e.fvarId! #[e] else #[e]).foldl (fun out a => if out.contains a then out else out.push a) out
      behind := behind.insert d.fvarId base
  let base := fun (t : Expr) => (unknowns t).flatMap fun e => if e.isFVar then behind.getD e.fvarId! #[e] else #[e]
  let goal ← instantiateMVars (← g.getType)
  let mut known := base goal
  let mut used := unknowns goal
  let mut kept : Array FVarId := #[]
  let mut rest := facts.filter fun (h,t) => !names.any (·.2.2 == h) && leaves (weights.getD · 1) t ≤ limit
  for _ in List.range 16 do
    let (near,far) := rest.partition fun (_,t) => goal.isConstOf ``False || (base t).any known.contains
    if near.isEmpty then break
    for (h,t) in near do
      kept := kept.push h
      known := known ++ base t
      used := used ++ unknowns t
    rest := far
  -- names in use, with those behind them
  for (a,t,h) in names.reverse do
    if used.contains a then
      kept := kept.push h
      used := used ++ unknowns t
  let far := facts.filterMap fun (h,_) => if kept.contains h then none else some h
  return (← Core.Tactic.clearAll g far,far.size)

/-- The numbers and the entries of tables in a term, without other variables. -/
private def numbers (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let hits ← IO.mkRef acc
  e.forEach' fun e => do
    let entry ← if !e.hasLooseBVars && e.getAppNumArgs == 2 && e.getAppFn.isFVar then
        pure ((← inferType e.getAppFn).isConstOf ``Spec.State) else pure false
    let number ← if e.isFVar then pure ((← inferType e).isConstOf ``Nat) else pure false
    if (entry || number) && !(← hits.get).contains e then hits.modify (·.push e)
    return !entry
  hits.get

/-- The same goal with those facts only that speak about its numbers and about
what these are computed from. With `forward` also what is computed from them. A round of a loop comes
with the tests of what the code has computed from the state of the loop, such as its own condition.
The result is `none` if that leaves nothing out. -/
private def nearby (g : MVarId) (forward : Bool) : MetaM (Option MVarId) := g.withContext do
  let mut near ← numbers (← instantiateMVars (← g.getType))
  if near.isEmpty then return none
  let own := near
  let mut state : Array Expr := #[]
  let mut all : Array (FVarId × Array Expr × Option (Expr × Array Expr)) := #[]
  let mut found : Array (Array Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← Core.Tactic.isFact d.type) then continue
    let t ← instantiateMVars d.type
    let equation ← match t.eq? with
      | some (_,a,b) => if a.isFVar then pure (some (a,← numbers b)) else if b.isFVar then pure (some (b,← numbers a)) else pure none
      | none => pure none
    let xs ← numbers t
    all := all.push (d.fvarId,xs,equation)
    if (`Hence.Core.Math).isPrefixOf (t.getAppFn.constName?.getD .anonymous) then
      found := found.push xs
      for v in Core.Tactic.loopVariables t do
        if own.contains (.fvar v) then state := state.push (.fvar v)
  -- the words that the code computes from the state, and the tests of them
  unless forward || state.isEmpty do
    for (_,_,equation) in all do
      if let some (x,xs) := equation then
        if !state.contains x && xs.any state.contains then state := state.push x
    for (_,xs,equation) in all do
      if equation.all (·.2.isEmpty) && xs.any fun x => state.contains x && !near.contains x then
        near := xs.foldl (fun near x => if near.contains x then near else near.push x) near
  for _ in [0:all.size] do
    let before := near.size
    for (_,_,equation) in all do
      let some (x,xs) := equation | continue
      if near.contains x then near := xs.foldl (fun near x => if near.contains x then near else near.push x) near
      else if forward && !xs.isEmpty && xs.all near.contains then near := near.push x
    -- what a loop has found comes with everything that it is about
    for xs in found do
      if xs.any near.contains then near := xs.foldl (fun near x => if near.contains x then near else near.push x) near
    if near.size == before then break
  -- one more unknown may come in, such as the other part of a bounded sum, with its own bounds
  let outside (xs : Array Expr) := xs.filter fun x => !near.contains x
  -- A solver has nothing to do with one that a product contains, such as the rate of a fee that is taken from
  -- the number it has found.
  let goal ← instantiateMVars (← g.getType)
  let optimum := goal.isAppOf ``Math.IsMin || goal.isAppOf ``Math.IsMax
  let mut deep : Array FVarId := #[]
  if optimum then
    for (h,xs,_) in all do
      if let #[x] := outside xs then
        if 1 < xs.size && !(Core.Tactic.linearAtoms (← instantiateMVars (← h.getType))).contains x then deep := deep.push h
  let more := all.flatMap fun (h,xs,_) => let out := outside xs
    if out.size = 1 && 1 < xs.size && !deep.contains h then out else #[]
  let far := all.filterMap fun (h,xs,equation) =>
    let out := outside xs
    let other := !forward && equation.any fun (x,_) => !near.contains x
    if deep.contains h then some h
    else if out.size < xs.size && out.size ≤ 1 && !other || xs.size = 1 && xs.all more.contains then none else some h
  if far.isEmpty then return none
  return some (← Core.Tactic.clearAll g far)

/-- A number that is one of several, such as the balance after a deposit of the coin with the index `i`. What it is
used for would be proved for every case, and a product of three such numbers has all combinations of their cases. -/
private def choice (e : Expr) : MetaM Bool := do
  unless e.isAppOfArity ``ite 5 do return false
  return !(← numbers (e.getArg! 3)).isEmpty || !(← numbers (e.getArg! 4)).isEmpty

/-- Whether a fact bounds a number by less than the size of a word. -/
private def bounds (t x : Expr) : Bool := [``LT.lt,``LE.le].any fun r =>
  (Core.Tactic.rel? t r).any fun (a,b) => a == x && (Core.Tactic.lit? b).any (· < 2^255)

/-- Whether a fact says that a number is not zero. With `wide` also of a number of two words, which is not zero if not
both words are, and by a lower bound. -/
private def notZero (t : Expr) (wide : Bool) : Bool :=
  let zero (t : Expr) := t.eq?.any fun (_,a,b) =>
    (Core.Tactic.lit? a == some 0 && (wide || b.isFVar)) || (Core.Tactic.lit? b == some 0 && (wide || a.isFVar))
  t.not?.any (fun t => let parts := Core.Tactic.members t; parts.all zero && (wide || parts.length = 1)) ||
    wide && (((Core.Tactic.rel? t ``LT.lt).any fun (a,_) => (Core.Tactic.lit? a).isSome) ||
      ((Core.Tactic.rel? t ``LE.le).any fun (a,_) => (Core.Tactic.lit? a).any (0 < ·)))

/-- The same goal with what its numbers are computed from, and with those numbers that the code computes from these
alone and that are not zero: then no factor of them is. An input without a bound comes with the tests of what is
computed from it, and a bound of these numbers with the few others that it speaks about. What a search has found
stays out, because it speaks about the coefficients of that search. For `wide` see `notZero`. The result is `none`
if that leaves nothing out. -/
private def tested (g : MVarId) (wide : Bool) : MetaM (Option MVarId) := g.withContext do
  let mut near ← numbers (← instantiateMVars (← g.getType))
  if near.isEmpty then return none
  let add (xs ys : Array Expr) := ys.foldl (fun xs y => if xs.contains y then xs else xs.push y) xs
  let mut all : Array (FVarId × Array Expr × Option (Expr × Array Expr)) := #[]
  let mut far : Array FVarId := #[]
  for (h,t) in ← factsOf do
    if (`Hence.Core.Math).isPrefixOf (t.getAppFn.constName?.getD .anonymous) then far := far.push h; continue
    let equation ← match t.eq? with
      | some (_,a,b) => if a.isFVar then pure (some (a,← numbers b)) else if b.isFVar then pure (some (b,← numbers a)) else pure none
      | none => pure none
    all := all.push (h,← numbers t,equation)
  -- a choice with a bound takes part by its bounds, without its cases
  unless wide do
    let facts ← factsOf
    let mut rest := #[]
    for (h,xs,equation) in all do
      let known ← match equation with
        | some (x,_) => do
          let some (_,a,b) := (← h.getType).eq? | pure false
          pure ((← choice (if a == x then b else a)) && facts.any fun (_,t) => bounds t x)
        | none => pure false
      if known then far := far.push h else rest := rest.push (h,xs,equation)
    all := rest
  let equations := all.filterMap (·.2.2)
  -- the definitions do not all stand in the order of the code
  for _ in equations do
    let before := near.size
    for (x,xs) in equations.reverse do if near.contains x then near := add near xs
    if near.size = before then break
  let mut after : Array Expr := #[]
  for _ in equations do
    let before := after.size
    for (x,xs) in equations do
      if !near.contains x && !after.contains x && !xs.isEmpty && xs.all (fun x => near.contains x || after.contains x) then
        after := after.push x
    if after.size = before then break
  let mut used : Array Expr := #[]
  for (_,t) in ← factsOf do
    if notZero t wide then
      let xs ← numbers t
      if xs.any after.contains && xs.all (fun x => near.contains x || after.contains x) then used := add used (xs.filter after.contains)
  for _ in equations do
    let before := used.size
    for (x,xs) in equations.reverse do if used.contains x then used := add used (xs.filter after.contains)
    if used.size = before then break
  near := near ++ used
  -- The numbers outside that these ones need, if they are not more than `most`.
  let outside (near xs : Array Expr) (most : Nat) : Option (Array Expr) := Id.run do
    let mut new := xs.filter (!near.contains ·)
    let mut i := 0
    while i < new.size && new.size ≤ most do
      for (x,ys) in equations do
        if x == new[i]! then new := add new (ys.filter (!near.contains ·))
      i := i+1
    return if new.size ≤ most then some new else none
  -- An input without a bound of its own, such as a deposit, has one from the tests of what is computed from it.
  let facts ← factsOf
  let bounded (x : Expr) := facts.any fun (_,t) => bounds t x
  let mut open_ := near.filter fun x => x.isFVar && !bounded x && !equations.any (·.1 == x)
  let mut more : Array Expr := #[]
  unless open_.isEmpty do
    for _ in equations do
      let before := open_.size
      for (x,xs) in equations do
        if !near.contains x && !open_.contains x && xs.any open_.contains then open_ := open_.push x
      if open_.size = before then break
    for (h,xs,equation) in all do
      if equation.isNone && xs.any (fun x => open_.contains x && !near.contains x) then
        -- its size as a word is no test
        if facts.any fun (h',t) => h == h' && (Core.Tactic.rel? t ``LT.lt).any fun (a,b) => a.isFVar && (Core.Tactic.lit? b).any (2^255 ≤ ·) then continue
        if let some new := outside near xs 10 then more := add more new
  near := near ++ more
  -- A bound may bring in a few more numbers, such as the limit of a deposit and what the contract holds already, with
  -- what these are.
  more := #[]
  for (_,xs,equation) in all do
    if equation.isNone && xs.any near.contains then
      if let some new := outside near xs 4 then more := add more new
  near := near ++ more
  for (h,xs,_) in all do
    if xs.isEmpty || !xs.all near.contains then far := far.push h
  if far.isEmpty then return none
  return some (← Core.Tactic.clearAll g far)

/-- The same goal with the facts about its numbers only, and those that these are defined by in so many steps.
An optimum is defined by its property. What is computed from a number does not count. Without `optima` neither
does that property, and a number that a fact calls positive needs no definition. -/
private def defined (g : MVarId) (steps : Nat) (optima := true) : MetaM (MVarId × Nat) := g.withContext do
  let mut near ← numbers (← instantiateMVars (← g.getType))
  let mut all : Array (FVarId × Array Expr) := #[]
  let mut definitions : Array (Expr × Array Expr) := #[]
  let mut out := #[]
  let mut signs : Array Expr := #[]
  unless optima do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if let some (_,x,b) := t.not?.bind (·.eq?) then if Core.Tactic.lit? b == some 0 then signs := signs.push x
      if let some (a,x) := Core.Tactic.rel? t ``LT.lt then if Core.Tactic.lit? a == some 0 then signs := signs.push x
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let t ← instantiateMVars d.type
    let own ← numbers t
    match t with
    | .app (.app (.const ``Math.IsMin _) P) x | .app (.app (.const ``Math.IsMax _) P) x =>
      unless optima do
        out := out.push d.fvarId
        continue
      if x.isFVar then definitions := definitions.push (x,← numbers P)
    | _ => if let some (_,a,b) := t.eq? then
        if signs.contains a || signs.contains b then
          out := out.push d.fvarId
          continue
        if a.isFVar then definitions := definitions.push (a,← numbers b)
        else if b.isFVar then definitions := definitions.push (b,← numbers a)
    all := all.push (d.fvarId,own)
  for _ in [0:steps] do
    let before := near
    for (x,xs) in definitions do
      if before.contains x then near := xs.foldl (fun near x => if near.contains x then near else near.push x) near
  let far := all.filterMap fun (h,xs) => if xs.all near.contains then none else some h
  return (← Core.Tactic.clearAll g (far ++ out),all.size - far.size)

/-- Proves a goal about one number or two with a small part of the effort. -/
private partial def single (g : MVarId) : MetaM Bool := g.withContext do
  if ← linear g then return true
  if ← Core.Tactic.Optima.levels g single <||> Core.Tactic.Optima.vanish g linear then return true
  let effort := (← readThe Core.Context).maxHeartbeats / 1000
  let attempt (g : MVarId) : MetaM Bool :=
    return (← Core.Tactic.limited (effort/50) (Core.Tactic.closes g 2)).getD false
  let mut before := 0
  for (steps,optima) in [(0,true),(1,true),(8,false),(2,true),(8,true)] do
    let saved ← saveState
    let (small,size) ← defined g steps optima
    if size > before || !optima then
      before := max before size
      if ← attempt small then return true
    saved.restore
  let saved ← saveState
  if let some small ← nearby g false then if ← attempt small then return true
  saved.restore
  return false

/-- The same goal with those facts only whose numbers all occur in it. Many parts of a law need no more, such
as `n = 0 ∨ 0 < d+1`, and what is behind the numbers can be a whole loop. -/
private def direct (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let own ← numbers (← instantiateMVars (← g.getType))
  if own.isEmpty then return none
  -- Most facts are out with their first number, so not all numbers of all facts are collected.
  let ctx ← getLCtx
  let isOf (x : Expr) (type : Name) := x.isFVar && ((ctx.find? x.fvarId!).any (·.type.isConstOf type))
  let number (e : Expr) := isOf e ``Nat || !e.hasLooseBVars && e.getAppNumArgs == 2 && isOf e.getAppFn ``Spec.State
  let mut far := #[]
  for d in ctx do
    if d.isImplementationDetail || !(← Core.Tactic.isFact d.type) then continue
    let t ← instantiateMVars d.type
    if (t.find? fun e => number e && !own.contains e).isSome || (t.find? number).isNone then far := far.push d.fvarId
  if far.isEmpty then return none
  return some (← Core.Tactic.clearAll g far)

/-- The same goal without the definitions of the numbers that the specification and the code share (`twin`). Both
sides call such a number by one name, so it can mostly be any number that has passed the tests. -/
private def cut (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let facts ← factsOf
  let mut shared := #[]
  for (h,p) in facts do
    if (← h.getUserName).eraseMacroScopes == `twin then
      if let some (_,x,_) := p.eq? then shared := shared.push x
  if shared.isEmpty then return none
  let known := facts.filter fun (_,p) => p.eq?.any fun (_,x,_) => shared.contains x
  return some (← g.tryClearMany (known.map (·.1)))

/-- Whether a condition is a list of literal bounds for one number, such as `1 ≤ x ∧ x < 2^72`. The facts behind it are
the same for all of them, and to read these costs more than a bound. -/
private partial def oneNumber (t : Expr) : MetaM Bool := do
  let parts := Core.Tactic.members t
  let sets ← parts.mapM fun p => do
    let some (a,b) := Core.Tactic.rel? p ``LE.le <|> Core.Tactic.rel? p ``LT.lt | return none
    if (Core.Tactic.lit? a).isNone && (Core.Tactic.lit? b).isNone then return none
    some <$> numbers p
  let some (some first) := sets.head? | return false
  return parts.length > 1 && !first.isEmpty && sets.all fun s => s.any fun s => s.size == first.size && s.all first.contains

/-- `p` holds for all numbers below `n`, as one statement for each of them. -/
def Below (p : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => Below p n ∧ p n

theorem Below.at {p : Nat → Prop} : ∀ {n : Nat}, Below p n → ∀ {k : Nat}, k < n → p k
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | n+1, ⟨rest,last⟩, k, lt => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact Below.at rest lt
    · exact last

/-- An index with a small limit, such as the rank of a member, and entries that the facts name with it and with plain
numbers: `cap[rank]` and `cap[2]`. A rule about the entries `cap[0]`, `cap[1]` and `cap[2]` says something about the first
one only for each value of the index. Returns the index, its limit and the proof that it is below. -/
private def smallIndex (g : MVarId) : MetaM (Option (Expr × Nat × Expr)) := g.withContext do
  let facts ← factsOf
  let names ← IO.mkRef (#[] : Array (Expr × Expr))
  for t in facts.map (·.2) |>.push (← instantiateMVars (← g.getType)) do t.forEach fun e => do
    if let .app (.app s (.lit (.strVal _))) ks := e then
      if s.isFVar && !e.hasLooseBVars then
        unless (← names.get).contains (e.appFn!,ks) do names.modify (·.push (e.appFn!,ks))
  let names := (← names.get).filterMap fun (t,ks) => ks.listLit?.map fun (_,ks) => (t,ks)
  for (t,ks) in names do for (k,i) in ks.zipIdx do
    if k.nat?.isSome || k.hasLooseBVars then continue
    unless names.any fun (t',ks') => t' == t && ((ks'[i]?).bind (·.nat?)).isSome do continue
    for (h,is) in facts do
      unless is.isAppOfArity ``LT.lt 4 && is.getArg! 2 == k do continue
      if let some n := (is.getArg! 3).nat? then if n ≤ 8 then return some (k,n,.fvar h)
  return none

/-- The last try for an open goal: each value of a small index on its own. All facts about it speak of the number then. -/
private partial def eachIndex (g : MVarId) (depth : Nat := 2) : TacticM Bool := do
  if depth = 0 then return false
  let some (k,limit,below) ← smallIndex g | return false
  let saved ← saveState
  let done ← tryCatchRuntimeEx (do
    let (about,cases) ← g.withContext do
      let about := (← factsOf).filterMap fun (h,t) => if (t.find? (· == k)).isSome then some h else none
      let about := (← collectForwardDeps (about.map .fvar) false).map (·.fvarId!)
      let whole ← mkForallFVars (about.map .fvar) (← instantiateMVars (← g.getType))
      let motive := mkLambda `i .default (.const ``Nat []) (← kabstract whole k)
      check motive
      let cases ← (List.range limit).mapM fun v => mkFreshExprSyntheticOpaqueMVar ((mkApp motive (mkNatLit v)).headBeta)
      let mut all := mkConst ``True.intro
      for c in cases do all ← mkAppM ``And.intro #[all,c]
      let known ← mkExpectedTypeHint all (← mkAppM ``Below #[motive,mkNatLit limit])
      g.assign (mkAppN (← mkAppM ``Below.at #[known,below]) (about.map .fvar))
      return (about,cases.map (·.mvarId!))
    for c in cases do
      let c ← c.tryClearMany about
      let (_,c) ← c.introNP about.size
      if ← Core.Tactic.closes c then continue
      unless ← eachIndex c (depth-1) do return false
    return true) fun e => do if e.isInterrupt then throw e else return false
  unless done do saved.restore
  return done

/-- `last?` is what proved the part before this one: the share of the effort, whether it asked all questions again,
and the selection of facts. The parts of a law are alike. With `own` nothing is tried but what the numbers of the goal
are computed from. -/
private partial def search (g : MVarId) (last? : Option (IO.Ref (Option (Nat × Bool × Nat))) := none) (behind := false)
    (sizes := false) (once := false) (brief := false) (own := false) (short := false) : TacticM Unit := do
  let g ← tidy g
  let t ← instantiateMVars (← g.getType)
  -- as it is written: a comparison up to unfolding does not come to an end on long numbers
  if let some (h,_) := (← g.withContext factsOf).find? (·.2 == t) then
    g.assign (.fvar h)
    return
  -- the invariant of a solver and its measure are one statement
  if t.isAppOfArity ``And 2 && !Core.Tactic.aboutLoop t && !(← g.withContext <| oneNumber t) then
    -- what proves one part comes first for the next one
    let last ← match last? with | some r => pure r | none => IO.mkRef none
    for g in ← g.applyConst ``And.intro do
      search g last (sizes := sizes) (once := once) (brief := brief) (own := own) (short := short)
    return
  g.withContext do
  trace[Hence.core.goal] "goal, open {t.hasFVar} {t.hasMVar} {t.hasLooseBVars}{indentExpr t}"
  if !t.hasFVar && !t.isConstOf ``False then
    if ← (try let gs ← script g `(tactic| native_decide); return gs.isEmpty
      catch e => trace[Hence.core.goal] "a closed goal is not decided{indentD e.toMessageData}"; return false) then
      return
  if ← stage "linear" <| linear g then return
  let quick (g : MVarId) : MetaM Bool := return (← Core.Tactic.limited 10000 (Core.Tactic.plainly g)).getD false
  if (Core.Tactic.rel? t ``LE.le <|> Core.Tactic.rel? t ``LT.lt).isSome then
    if ← Core.Verify.stage "plainly" (quick g) then return
  if ← Core.Verify.stage "optima" (Core.Tactic.Optima.direct g single) then return
  -- a width: how large the optima are, and then nothing else of what is known about them
  if Core.Tactic.Optima.width? t then
    let saved ← saveState
    let done ← Core.Verify.stage "sizes" do
      let (sized,any_) ← Core.Tactic.Optima.sizes g quick
      if any_ then quick sized <||> single sized else return false
    if done then return
    saved.restore
  -- The effort for a loop is large, and none is enough if some numbers satisfy the facts and not the condition.
  if Core.Tactic.aboutLoop t then
    if let some r ← Core.Tactic.refuted? g then throwError r
  -- the facts about the goal's own numbers (5), those behind it (2), those around it (0), the light ones, then all of them (1);
  -- for a size also what its number is computed from with the tests of that (6, and more of them 7);
  -- for an optimum also those around it without the definitions of what the specification and the code share (8);
  -- every selection with a small part of the effort before a larger one
  let effort := (← readThe Core.Context).maxHeartbeats
  let mut ended : Array Nat := #[]
  -- the result of a solver needs the whole description of that solver, which a small part only begins
  let optimum := t.isAppOf ``Math.IsMin || t.isAppOf ``Math.IsMax
  -- the first rounds pass over what the path could not decide
  let rounds : List (Nat × Bool × List Nat) := if own then [(1,false,[6])]
    else if brief && short then [(96,false,[40,200,2])]
    -- what another number of the path says about this one stands around it
    else if brief && once then [(100,false,[5]),(96,false,[0,40])]
    else if short then [(48,false,[8]),(24,false,[0])]
    -- A loop can finish before a later revert. Its invariant may be the only
    -- evidence for the chosen value. Try the full local context briefly before
    -- testing whether the entire path is impossible and repeating the search.
    else if once then [(4,false,[0]),(8,false,[8]),(24,true,[1])]
    else if brief then [(96,false,[40,2]),(24,false,[40,200,2])]
    else if behind then [(24,true,[2]),(30,true,[200]),(1,true,[2])]
    else if optimum then [(4,false,[0]),(8,false,[8]),(4,true,[0,1,200])]
    -- that an optimum exists is mostly decided by now
    else if (Core.Tactic.Optima.exists? t).isSome then [(16,false,[2]),(4,true,[2,40,200,0])]
    -- A round needs almost everything that is known, so all facts come early and with a large part. A start
    -- often needs only the light ones. A round has its law and its rank in one goal and more effort (`owing`).
    else if Core.Tactic.aboutLoop t then
      let round := t.isAppOfArity ``And 2
      [(24,true,[2]),(if round then 30 else 10,true,[200]),(2,true,[1]),(4,true,[2]),
        (10,true,if round then [0,40,200] else [0,40]),(4,true,[40,200,0])]
    -- A size follows from the bounds that the path has checked, which are light facts, or from what its number is
    -- computed from. There are many facts, and with a small part of the effort the search only begins to read them.
    else if sizes then [(100,false,[5]),(4,false,[6]),(10,false,[200]),(4,false,[7]),(10,false,[2,0,40,1]),(4,true,[2,40,200,0])]
    -- The light facts come first in the first round: they decide most goals behind a solver, and where they do not, the
    -- search with them soon ends. The two selections around the goal's numbers have its large facts and use up their part.
    else [(100,false,[5]),(96,false,[40,2,0]),(24,false,[2,0,40,200,1]),(10,false,[2,40,200,1,0]),(4,true,[2,40,200,0])]
  let complete := (← Core.Tactic.Undecided.known).goals.isEmpty
  let last ← match last? with | some r => r.get | none => pure none
  -- a goal of an ordinary kind begins with what helped on this path before
  let plain := !behind && !sizes && !own && !(brief && once) && !optimum && (Core.Tactic.Optima.exists? t).isNone && !Core.Tactic.aboutLoop t
  let path ← Core.Tactic.Undecided.store
  let before ← path.get
  let last := last <|> (if plain then before.chosen else none)
  let rounds := match last with
    -- the facts about the goal's own numbers cost next to nothing
    | some (part,again,selection) => (100,false,[5]) :: (part,again,[selection]) :: rounds
    | none => rounds
  -- attempts that found nothing with their effort: the same facts with no more effort would do so again
  let mut spentOn : Array (Nat × Bool × Nat) := #[]
  for (part,again,selections) in rounds do
    let mut before := 0
    for selection in selections do
      if ended.contains selection then continue
      if spentOn.any fun (p,a,s) => s = selection && a == again && p ≤ part then continue
      let saved ← saveState
      let mut small := g
      if selection = 0 || selection = 2 then
        let some g' ← stage "nearby" <| nearby g (selection = 0) | ended := ended.push selection; continue
        small := g'
      else if selection = 8 then
        let some g' ← cut g | ended := ended.push selection; continue
        small := (← nearby g' true).getD g'
      else if selection = 5 then
        let some g' ← stage "direct" <| direct g | ended := ended.push selection; continue
        small := g'
      else if selection = 6 || selection = 7 then
        let some g' ← stage "tested" <| tested g (selection = 7) | ended := ended.push selection; continue
        small := g'
      else if selection > 1 then
        let (g',dropped) ← stage "light" <| light g selection
        if dropped < 4 || dropped = before then saved.restore; continue
        before := dropped
        small := g'
      let wrong ← IO.mkRef (none : Option MessageData)
      let run := withTheReader Core.Context ({· with maxHeartbeats := effort/part}) <| withCurrHeartbeats do
        unless selection = 1 && (again || complete) do return ← Core.Tactic.closes small (again := again)
        match ← Core.Tactic.attempt small with
        | .proved => return true
        | .refuted e r =>
          -- no other selection of the facts proves what is false
          unless e.sampled do wrong.set (some r)
          return false
        | .stuck _ => return false
      let out ← IO.mkRef false
      let start ← IO.monoMsNow
      let spent ← IO.getNumHeartbeats
      let done ← tryCatchRuntimeEx run fun e => do
        if e.isInterrupt then throw e
        out.set e.isRuntime
        return false
      let beats := ((← IO.getNumHeartbeats) - spent) / 1000
      -- The large early attempt must not take away what the later ones need.
      if !done && selection = 1 && part = 2 then setBack spent
      if hence.core.steps.get (← getOptions) then
        let stopped ← out.get
        let how := if done then "found" else if stopped then "stopped" else "ended"
        let count := (← small.withContext factsOf).size
        say m!"    facts {selection}, effort 1/{part}: {count} facts, {how} after {(← IO.monoMsNow) - start} ms, {beats} beats"
      if done then
        unless selection = 5 do
          if let some r := last? then r.set (some (part,again,selection))
          if plain then path.modify ({· with chosen := some (part,again,selection)})
        return
      saved.restore
      if let some r := ← wrong.get then throwError r
      -- a complete search finds nothing new the second time, and another one not with the same effort or less
      if !(← out.get) && (again || complete) then ended := ended.push selection
      else spentOn := spentOn.push (part,again,selection)
  if once || brief || short then throwError "a few attempts do not decide it"
  if own then throwError "not from what its numbers are computed from"
  match ← Core.Tactic.attempt g with
  | .proved => return
  | .refuted _ r => throwError r
  | .stuck r =>
    if ← stage "each index" <| eachIndex g then return
    throwError r

/-- What a name stands for says what its length and its words are. For a choice between texts this is a choice between
numbers, and for a known text a number. The names in it come next, so a choice can contain names of other choices.
An entry of a table is a name too: an invariant can say which text it is.
`found` are the lengths and words in question. -/
private def parted (g : MVarId) (found : Array Expr) : MetaM (MVarId × Array Expr) := do
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false}) (congrTheorems := ← getSimpCongrTheorems)
    (simpTheorems := #[← ({} : SimpTheorems).addConst ``Spec.piece_ite])
  let known ← ({} : Simprocs).add ``Spec.piece_known true
  let mut g := g
  let mut all := found.toList
  let mut found := found
  let mut used : Array (Expr × FVarId) := #[]
  while true do
    let e :: rest := all | break
    all := rest
    let (part,x) := (e.getArg! 0,e.getArg! 1)
    unless x.isFVar || x.isApp && x.getAppFn.isFVar do continue
    for (h,t) in ← g.withContext factsOf do
      let some (_,a,b) := t.eq? | continue
      let v := if a == x then b else a
      unless (a == x || b == x) && v != x && !used.contains (part,h) do continue
      unless v.isAppOfArity ``ite 5 || v.isFVar || v.nat?.isSome || v.isRawNatLit do continue
      used := used.push (part,h)
      let (proof,all') ← g.withContext do
        let is ← mkCongrArg (e.appFn!) (← if a == x then pure (.fvar h) else mkEqSymm (.fvar h))
        let (r,_) ← Lean.Meta.simp (mkApp2 (.const ``Piece.of []) part v) ctx (simprocs := #[known])
        let more ← IO.mkRef (#[] : Array Expr)
        r.expr.forEach fun p => do
          if p.isAppOfArity ``Piece.of 2 && !p.hasLooseBVars && !found.contains p then
            unless (← more.get).contains p do more.modify (·.push p)
        return (← mkExpectedTypeHint (← mkEqTrans is (← r.getProof)) (← mkEq e r.expr),(← more.get))
      g := (← note g proof `part).2
      all := all ++ all'.toList
      found := found ++ all'
  return (g,found)

/-- A word whose last bytes are cleared is still a word. -/
private def trims (g : MVarId) : MetaM MVarId := g.withContext do
  let hits ← IO.mkRef (#[] : Array Expr)
  let facts ← factsOf
  for t in #[← instantiateMVars (← g.getType)] ++ facts.map (·.2) do t.forEach fun e => do
    if !e.hasLooseBVars && e.isAppOfArity ``Piece.trimmed 2 then
      unless (← hits.get).contains e do hits.modify (·.push e)
  let mut g := g
  for e in ← hits.get do
    let (n,x) := (e.getArg! 0,e.getArg! 1)
    let some (h,_) := facts.find? fun (_,t) => t.isAppOfArity ``LT.lt 4 && t.getArg! 2 == x && (t.getArg! 3).nat? == some (2^256) | continue
    g := (← note g (← g.withContext <| mkAppM ``Piece.trimmed_lt #[n,.fvar h]) `bound).2
  return g

/-- The slot of a string of Solidity holds its first word and twice its length if it is short, see `Piece.head_eq`. -/
private def heads (g : MVarId) : MetaM MVarId := do
  let vs ← g.withContext do
    let hits ← IO.mkRef (#[] : Array Expr)
    let visit := fun (e : Expr) => e.forEach fun e => do
      if !e.hasLooseBVars && e.isAppOfArity ``Piece.of 2 && (e.getArg! 0).isConstOf ``Piece.head then
        unless (← hits.get).contains e.appArg! do hits.modify (·.push e.appArg!)
    visit (← instantiateMVars (← g.getType))
    for (_,t) in ← factsOf do visit t
    hits.get
  let mut g := g
  for v in vs do
    g := (← note g (← g.withContext <| mkAppM ``Piece.head_eq #[v])).2
    g := (← note g (← g.withContext <| mkAppM ``Piece.head_low #[v]) `bound).2
  return g

/-- The lengths and the words of strings become plain numbers. -/
private def pieced (g : MVarId) : MetaM MVarId := do
  let g ← heads g
  let found ← g.withContext do
    let hits ← IO.mkRef (#[] : Array Expr)
    let visit := fun (e : Expr) => e.forEach fun e => do
      if !e.hasLooseBVars && e.isAppOfArity ``Piece.of 2 then
        unless (← hits.get).contains e do hits.modify (·.push e)
    visit (← instantiateMVars (← g.getType))
    for (_,t) in ← factsOf do visit t
    hits.get
  let (g,found) ← parted g found
  let mut g ← trims g
  for e in found do
    let word := (e.getArg! 0).isAppOfArity ``Piece.word 1
    if word then g := (← note g (← g.withContext <| mkAppM ``Piece.word_lt #[(e.getArg! 0).appArg!,e.getArg! 1]) `bound).2
    let hyps ← g.withContext do
      return (← factsOf).filterMap fun (h,t) => if e.occurs t then some h else none
    let (_,_,g') ← g.withContext <| g.generalizeHyp #[{expr := e, xName? := if word then `bytes else `length}] hyps
    g := g'
  return g

/-- Closes a goal over numbers with a theorem of its own, or fails with a report. `behind`, `sizes` and `own` choose
the order of its attempts, see `search`. With `once` it makes only three for an optimum, with `short` a small one, and with `brief` a few small ones; both
`brief` and `once` begin with the facts around the numbers of the goal. -/
def arith (goal : MVarId) (behind := false) (sizes := false) (once := false) (brief := false) (own := false) (short := false) :
    TacticM Unit :=
  Core.Tactic.Seal.part goal fun g => do
  let g ← pieced g
  unless hence.core.steps.get (← getOptions) do return ← search g none behind sizes once brief own short
  let start ← IO.monoMsNow
  -- a failed search may assign the goal
  let shown ← aside do addMessageContextFull m!"{← ppGoal g}"
  let slow (what : MessageData) : TacticM Unit := do
    let time := (← IO.monoMsNow) - start
    if time > 500 then say m!"{what} after {time} ms{indentD shown}"
  let run := do
    search g none behind sizes once brief own short
    slow "found"
  tryCatchRuntimeEx run fun e => do slow m!"not found: {e.toMessageData}"; throw e
  g.withContext do
    let find := do
      let some r ← culprit (← instantiateMVars (.mvar g)) | return
      say m!"slow for the kernel:\n{r}"
    -- the report is not part of the proof and must not cost the path its effort
    let spent ← IO.getNumHeartbeats
    tryCatchRuntimeEx (withTheReader Core.Context ({· with maxHeartbeats := 20000*1000}) <| withCurrHeartbeats find) fun e =>
      say m!"slow for the kernel, but the search for the reason fails: {e.toMessageData}"
    IO.setNumHeartbeats spent

/-- Keeps the facts whose unknowns, all or all but one, occur in the goal, in the condition
of the loop that found `x`, or in the definitions behind them. Without a solver behind `x` the one that is left comes with its own bounds. -/
private partial def near (g : MVarId) (x : Expr) : MetaM MVarId := g.withContext do
  let facts ← factsOf
  let defs := (namesOf facts).map fun (a,t,_) => (a,t)
  -- each number once, however many ways lead to it
  let rec visit (es : Array Expr) (acc : Core.Tactic.ExprSet × Array Expr) : Core.Tactic.ExprSet × Array Expr :=
    es.foldl (init := acc) fun (seen,out) e =>
      if seen.contains e then (seen,out) else match defs.find? (·.1 == e) with
      | some (_,t) => visit (unknowns t) (seen.insert e,out)
      | none => (seen.insert e,out.push e)
  let behind := fun (es : Array Expr) => (visit es ({},#[])).2
  let mut start := unknowns (← instantiateMVars (← g.getType))
  -- the least number is one above the number of which the loop speaks
  let found := (collectFVars {} x).fvarIds
  let mut solved := false
  for (_,t) in facts do
    if (t.isAppOfArity ``Math.Top 2 || t.isAppOfArity ``Math.Halving.Inv 4) && found.any t.containsFVar then
      start := unknowns t start
      solved := true
  let known := behind start
  let mut g := g
  -- one more unknown may come in, such as the other part of a bounded sum
  -- a counter that has reached its end is a number and no unknown
  let ended := if solved then #[] else facts.foldl (init := #[]) fun out (_,t) =>
    let own := behind (unknowns t)
    if own.size = 1 && t.isAppOfArity ``Eq 3 then out ++ own else out
  let known := known ++ ended
  let outside := facts.map fun (h,t) =>
    let own := behind (unknowns t)
    (h,own.size,own.filter (!known.contains ·))
  let guests := if solved then #[] else outside.foldl (init := #[]) fun out (_,all,far) => if far.size = 1 && 1 < all then out ++ far else out
  for (h,_,far) in outside.reverse do
    unless far.isEmpty || far.size = 1 && far.all guests.contains do g ← g.tryClear h
  return g

/-- Whether `rules`, which replace the first term of a pair by the second, lead from `r` to a term that contains `l`.
Then the simplifier would never end with `l` replaced by `r` as well. -/
private def turnsRound (rules : Array (Expr × Expr)) (l r : Expr) : Bool := Id.run do
  let mut e := r
  for _ in [0:rules.size+1] do
    if l.occurs e then return true
    let before := e
    for (a,b) in rules do
      if a.occurs e then
        e := e.replace fun x => if x == a then some b else none
        if l.occurs e then return true
    if e == before then return false
  return true

/-- Facts `a = b` and `a ≠ b` between keys, in both directions. An equation that leads back to its own first side, such as
`z = x + y` after `x + y = z`, is no rule for the simplifier. It is left out here and stays a fact of the path. -/
private def keyFacts (g : MVarId) (except_ : Option FVarId := none) : MetaM (Array Expr) := g.withContext do
  let mut out := #[]
  let mut rules : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail || except_ == some d.fvarId do
      let t := d.type
      if t.isAppOfArity ``Not 1 && t.appArg!.isAppOfArity ``Eq 3 then
        out := out ++ #[d.toExpr,← mkAppM ``Ne.symm #[d.toExpr]]
      else if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Nat then
        -- a number is a normal form and never rewritten
        let (a,b) := ((t.getArg! 1).nat?.isSome,(t.getArg! 2).nat?.isSome)
        -- `x = x ^^^ y`, from a test whether the smaller of two numbers is the first, would be rewritten for ever
        let grows := !a && !b && (t.getArg! 1).occurs (t.getArg! 2)
        if a && !b || grows then
          if grows then rules := rules.push (t.getArg! 2,t.getArg! 1)
          out := out.push (← mkAppM ``Eq.symm #[d.toExpr])
        else if !a && b then out := out.push d.toExpr
        else if !a && !(t.getArg! 1).isFVar then
          unless turnsRound rules (t.getArg! 1) (t.getArg! 2) do
            rules := rules.push (t.getArg! 1,t.getArg! 2)
            out := out.push d.toExpr
      else if t.isAppOfArity ``Spec.State.Blank 1 then
        out := out.push <| ← withLocalDeclD `t (.const ``String []) fun x => do
          withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks =>
            mkLambdaFVars #[x,ks] (mkApp2 d.toExpr x ks)
  return out

/-- Computes finite lists of updates and leaves arithmetic. -/
def compute (g : MVarId) (more : List Name := []) (proofs : Array Expr := #[]) :
    MetaM (List MVarId) := do
  return (← simpGoal g true (lists ++ more) ((← keyFacts g) ++ proofs)).toList

/-- Applies a theorem whose explicit argument `name` is known. -/
private def applyWith (g : MVarId) (rule : Name) (args : List (Name × Expr)) : MetaM (List MVarId) :=
  g.withContext do
    let e ← mkConstWithFreshMVarLevels rule
    let (ms,bis,type) ← forallMetaTelescope (← inferType e)
    for m in ms do
      let d ← m.mvarId!.getDecl
      if let some (_,v) := args.find? (·.1 == d.userName) then
        unless ← isDefEq m v do throwError "{rule}: {d.userName} does not fit"
    unless ← isDefEq type (← g.getType) do throwError "{rule} does not apply to{indentExpr (← g.getType)}"
    g.assign (← instantiateMVars (mkAppN e ms))
    let mut out := []
    for (m,bi) in ms.zip bis do
      let id := m.mvarId!
      if ← id.isAssigned then continue
      if bi.isInstImplicit then id.assign (← synthInstance (← id.getType))
      else out := out ++ [id]
    return out

/-- Computes and closes a side condition. -/
def discharge (g : MVarId) : TacticM Unit := do
  for g in ← compute g do for g in ← pieces g do arith g

/-- `h` decides a flag: it is zero, or it is not and so it is one. The flag becomes this number, and the facts about
it are computed. A word that the code selects with the flag becomes the one that it selects, also in the facts about
this word. `none` if one of the facts is false then. -/
private def flagged (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := do
  let t ← g.withContext do instantiateMVars (← h.getType)
  let some (_,x,zero) := (t.not?.getD t).eq? | return g
  unless x.isFVar && zero.nat? == some 0 do return g
  let facts ← g.withContext factsOf
  let small ← g.withContext <| mkLt x (mkNatLit 2)
  let some (d,_) := facts.find? (·.2 == small) | return g
  let (h,g) ← if t.not?.isNone then pure (h,g)
    else g.withContext do Core.Tactic.haveFact g `one (← mkEq x (mkNatLit 1)) (← mkAppM ``Spec.flag_one #[.fvar d,.fvar h])
  let rules := [``Nat.one_mul,``Nat.mul_one,``Core.Tactic.xor_back,``Core.Tactic.xor_back',``Core.Tactic.xor_forth,``Core.Tactic.xor_forth',
    ``Spec.select_small,``Spec.select_word,``Spec.select_trimmed,``Spec.select_same,``Spec.select_same']
  let words := fun (g : MVarId) (but : Option FVarId) => g.withContext do
    return (← factsOf).filterMap fun (h,t) =>
      if but != some h && t.isAppOfArity ``LT.lt 4 && (t.getArg! 3).nat? == some (2^256) then some (.fvar h) else none
  let mut g := g
  let mut names := #[(h,x)]
  while true do
    let some (h,x) := names.back? | break
    names := names.pop
    let about := (← g.withContext factsOf).filterMap fun (h',t) => if h' != h && x.occurs t then some h' else none
    let symm := (← g.withContext do instantiateMVars (← h.getType)).eq?.any (·.2.2 == x)
    let some (new,g') ← observing? (substCore g h (symm := symm) (clearH := true)) | continue
    g := g'
    let move := fun (h : FVarId) => match new.get h with | .fvar h => h | _ => h
    names := names.map fun (h,x) => (move h,new.apply x)
    for h in about.map move do
      unless (← g.getDecl).lctx.contains h do continue
      let some (h,g') ← simpFact g h true rules (← words g (some h)) | return none
      g := g'
      -- the word that is selected, by its name
      if let some (_,a,b) := (← g.withContext do instantiateMVars (← h.getType)).eq? then
        let (a,b) := if a.isFVar then (a,b) else (b,a)
        if a.isFVar && !a.occurs b then names := names.push (h,a)
  simpGoal g true rules (← words g none)

/-- If `a` begins with memory that the code never wrote, takes the first word of `b` from it. That word has to
be zero. -/
private def blank? (g : MVarId) (a b : Expr) : TacticM (Option MVarId) := do
  let nil := mkApp (.const ``List.nil [0]) (.const ``UInt8 [])
  let split := fun (e : Expr) => if e.isAppOfArity ``HAppend.hAppend 6 then (e.getArg! 4,e.getArg! 5) else (e,nil)
  let (first,r) := split a
  unless first.isAppOfArity ``EVM.slice 3 && first.getArg! 0 == nil do return none
  let some n := first.appArg!.nat? | return none
  let whole ← mkAppM ``HAppend.hAppend #[first,r]
  if n = 0 then
    let rest ← mkFreshExprSyntheticOpaqueMVar (← mkEq r b)
    g.assign (← mkExpectedTypeHint (mkAppN (.const ``Exec.blank_end []) #[first.getArg! 1,r,b,rest]) (← mkEq a b))
    return some rest.mvarId!
  let (word,r') := split b
  unless word.isAppOfArity ``EVM.write 2 do return none
  let some k := (word.getArg! 0).nat? | return none
  unless k ≤ n && 0 < k do return none
  let zero ← mkFreshExprSyntheticOpaqueMVar (← mkEq word.appArg! (mkNatLit 0))
  let left ← mkAppM ``HAppend.hAppend #[← mkAppM ``EVM.slice #[nil,mkNatLit 0,mkNatLit (n-k)],r]
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkEq left r')
  let size ← mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) (← mkEq (mkNatLit n) (mkNatAdd (mkNatLit k) (mkNatLit (n-k))))
  let h := mkAppN (.const ``Exec.blank_eq []) #[first.getArg! 1,mkNatLit n,mkNatLit k,mkNatLit (n-k),word.appArg!,r,r',size,zero,rest]
  -- without a further piece the end of a side is an empty list
  let ends := fun (e : Expr) => if e.isAppOfArity ``HAppend.hAppend 6 then mkEqRefl e else do
    mkEqSymm (← mkAppM ``List.append_nil #[e])
  let h ← mkEqTrans (← ends a) (← mkEqTrans (← mkExpectedTypeHint h (← mkEq whole (← mkAppM ``HAppend.hAppend #[word,r'])))
    (← mkEqSymm (← ends b)))
  g.assign h
  arith zero.mvarId!
  return some rest.mvarId!

/-- Both sides of an equation of bytes, logs or numbers, piece by piece. -/
partial def same (g : MVarId) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``And 2 then
    for g in ← pieces g do same g
    return
  let some (_,a,b) := t.eq? | arith g
  if a == b then
    g.assign (← mkEqRefl a)
    return
  if b.isAppOfArity ``ite 5 then
    for g in ← g.applyConst ``Spec.eq_ite do
      let (h,g) ← g.intro1
      unless ← dead? g do
        if let some g ← flagged g h then for g in ← compute g do same g
    return
  -- the code selects with the same flag, but without a condition
  if a.isAppOfArity ``ite 5 then if let some (_,x,zero) := (a.getArg! 1).eq? then
    if x.isFVar && zero.nat? == some 0 && (b.find? (·.isAppOf ``ite)).isNone then return ← same (← g.applySymm)
  -- a text that has a name
  if b.isAppOfArity ``Abi.text 1 && b.appArg!.isAppOfArity ``Abi.unpack 1 then
    let v := b.appArg!.appArg!
    if v.isFVar then for d in ← getLCtx do
      if (← instantiateMVars d.type).eq?.any (·.2.1 == v) then
        let r ← g.rewrite t d.toExpr
        for g in ← compute (← g.replaceTargetEq r.eNew r.eqProof) do same g
        return
  if let some g ← blank? g a b then return ← same g
  if a.isAppOfArity ``Piece.trimmed 2 && b.isAppOfArity ``Piece.trimmed 2 then
    for g in ← g.applyConst ``Piece.trimmed_eq do same g
    return
  -- a word that is trimmed by no bits, as the first word of a long string
  -- a word trimmed by all its bits, as a word behind the end of a string
  for (x,y,turn) in [(a,b,false),(b,a,true)] do
    if x.isAppOfArity ``Piece.trimmed 2 && y.nat? == some 0 then
      let bits ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[mkNatLit 256,x.getArg! 0])
      if ← linear bits.mvarId! then
        let g ← if turn then g.applySymm else pure g
        let small ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LT.lt #[x.getArg! 1,← mkAppM ``HPow.hPow #[mkNatLit 2,mkNatLit 256]])
        let proof ← mkAppM ``Piece.trimmed_out #[← instantiateMVars bits,small]
        unless ← isDefEq (← inferType proof) (← g.getType) do throwError "trimmed{indentExpr (← g.getType)}"
        g.assign proof
        return ← same small.mvarId!
  let flip := a.isAppOfArity ``Piece.trimmed 2 && !b.isAppOfArity ``Piece.trimmed 2
  let (x,y) := if flip then (b,a) else (a,b)
  if y.isAppOfArity ``Piece.trimmed 2 && !x.isAppOfArity ``Piece.trimmed 2 then
    let zero ← mkFreshExprSyntheticOpaqueMVar (← mkEq (y.getArg! 0) (mkNatLit 0))
    if ← linear zero.mvarId! then
      let g ← if flip then g.applySymm else pure g
      let eq ← mkFreshExprSyntheticOpaqueMVar (← mkEq x (y.getArg! 1))
      g.assign (← mkAppM ``Piece.eq_trimmed #[eq,← instantiateMVars zero])
      return ← same eq.mvarId!
  -- a string of the specification against the words that the code sends
  if let some v := (b.find? fun e => e.isAppOfArity ``Abi.text 1 && e.appArg!.isAppOfArity ``Abi.unpack 1).map (·.appArg!.appArg!) then
    let rec parts (e : Expr) : Array Expr := if e.isAppOfArity ``HAppend.hAppend 6 then parts e.appFn!.appArg! ++ parts e.appArg! else #[e]
    let (sent,due) := (parts a,parts b)
    -- one string has all words that nothing else accounts for
    let counts := if (due.filter (·.isAppOf ``Abi.text)).size = 1 then [sent.size - due.size] else List.range (sent.size+1)
    let long ← mkAppM ``HDiv.hDiv #[← mkAppM ``HAdd.hAdd #[mkApp2 (.const ``Piece.of []) (.const ``Piece.length []) v,mkNatLit 31],mkNatLit 32]
    for (n,again) in counts.map (·,false) ++ counts.map (·,true) do
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq long (mkNatLit n))
      let found ← if again then Option.isSome <$> observing? (arith h.mvarId!) else linear h.mvarId!
      if found then
        let r ← g.rewrite t (← mkAppM ``Piece.text_laid #[← instantiateMVars h])
        for g in ← compute (← g.replaceTargetEq r.eNew r.eqProof) [``Piece.laid,``List.append_assoc,``List.append_nil,``List.nil_append] do same g
        return
  let heads := [(``List.cons,``Spec.cons_eq),(``Spec.Failure.error,``Exec.error_eq),(``HAppend.hAppend,``Spec.append_eq),
    (``EVM.Storage.Log.mk,``Spec.log_eq),(``EVM.write,``Spec.write_eq)]
  if let (.const f _,.const f' _) := (a.getAppFn,b.getAppFn) then
    if let (true,some rule) := (f == f',heads.lookup f) then
      for g in ← g.applyConst rule do same g
      return
  arith g

/-! ### Following the specification -/

def listLit? (e : Expr) : MetaM (Option (List Expr)) := do
  let some (_,xs) := (← instantiateMVars e).listLit? | return none
  return xs

/-- Places a commit talks about: table and keys. -/
private def placesOf (us ps : Expr) : MetaM (Array (Expr × List Expr)) := do
  let some us ← listLit? us | throwError "the updates are not a finite list{indentExpr us}"
  let some ps ← listLit? ps | throwError "the writes are not a finite list{indentExpr ps}"
  let mut out := #[]
  for (t,k) in us.map (fun u => (u.getArg! 0,u.getArg! 1)) ++
      ps.map (fun p => (p.getArg! 2,(p.getArg! 3).getArg! 2)) do
    let some ks ← listLit? k | throwError "the keys are not a finite list{indentExpr k}"
    unless out.any fun (t',ks') => t == t' && ks == ks' do out := out.push (t,ks)
  return out

/-- Two keys whose equality decides whether two places are one. -/
private def undecided (g : MVarId) (xs : Array (Expr × List Expr)) : MetaM (Option (Expr × Expr)) :=
  g.withContext do
    let mut eqs : Array (Expr × Expr × Bool) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let (t,yes) := if d.type.isAppOfArity ``Not 1 then (d.type.appArg!,false) else (d.type,true)
      if let some (_,a,b) := t.eq? then eqs := eqs.push (a,b,yes)
    for (t,ks) in xs, i in [0:xs.size] do
      for (t',ks') in xs[:i] do
        unless t == t' && ks.length == ks'.length do continue
        let known := (ks.zip ks').map fun (a,b) =>
          if a == b then some true else
            (eqs.find? fun (x,y,_) => (x == a && y == b) || (x == b && y == a)).map (·.2.2)
        if known.contains (some false) then continue
        for ((a,b),k) in (ks.zip ks').zip known do
          if k.isNone then return some (a,b)
    return none

/-- Which keys are known to be different. -/
def unequal (g : MVarId) : MetaM (Expr → Expr → Bool) := g.withContext do
  let mut no : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.type.isAppOfArity ``Not 1 then
      if let some (_,a,b) := d.type.appArg!.eq? then no := no.push (a,b)
  return fun a b => no.contains (a,b) || no.contains (b,a) || (a.nat?.isSome && b.nat?.isSome && a != b)

/-! ### Sums over a part of the records -/

/-- A sum over a part of the records at the outer keys `keys`. `inner` has all records whose summand can have changed. -/
structure Share where
  rule : Spec.Rule
  outer : List Spec.Ty
  tys : List Spec.Ty
  part : Spec.Expr
  total : Spec.Expr
  keys : List Expr
  inner : List (List Expr)

partial def readings : Spec.Expr → List (String × List Spec.Expr)
  | .read t ks => (t,ks) :: ks.flatMap readings
  | .op _ x y => readings x ++ readings y
  | .ite c x y => readings c ++ readings x ++ readings y
  | _ => []

/-- What the `n` variables from `i` on are at a place, if the reading has all of them as keys. -/
def keysAt (args : List Spec.Expr) (keys : List Expr) (i n : Nat) : Option (List Expr) :=
  (List.range n).mapM fun j => (args.zip keys).findSome? fun
    | (.var v,k) => if v == i+j then some k else none
    | _ => none

/-- The sums of one rule that these places belong to. A place names the outer keys, as `units(p, a)` does with the pool, or
only the record, as `t.owner` in a sum over all tokens of a person. Then the total names the person. `own` are keys to look at
in any case. -/
def shares (r : Spec.Rule) (places : List (String × List Expr)) (apart : Expr → Expr → Bool) (own : Option (List Expr) := none) :
    List Share := Id.run do
  let .sum outer tys part total := r | return []
  let n := outer.length
  let mut known := own.toList
  for (T,ks) in places do
    for (T',args) in readings part ++ readings total do
      unless T == T' && args.length == ks.length do continue
      let some ks := keysAt args ks 0 n | continue
      unless known.contains ks do known := known ++ [ks]
  known.map fun keys => Id.run do
    let mut inner := []
    for (T,ks) in places do
      for (T',args) in readings part do
        unless T == T' && args.length == ks.length do continue
        let some k := keysAt args ks n tys.length | continue
        let other := (args.zip ks).any fun | (.var v,a) => keys[v]?.any (apart a) | _ => false
        unless other || inner.contains k do inner := inner ++ [k]
    return {rule := r,outer,tys,part,total,keys,inner}

/-- The entries that the total and the summands read. -/
def Share.places (y : Share) : List (String × List Expr) :=
  let read := fun (env : List Expr) (e : Spec.Expr) => (readings e).filterMap fun (T,args) => do
    let ks ← args.mapM fun | .var v => env[v]? | _ => none
    return (T,ks)
  read y.keys y.total ++ y.inner.flatMap fun k => read (y.keys ++ k) y.part

/-- Outer keys at which no summand can count, as the owner zero in `if t.owner == o && t.owner != zero then 1 else 0`: the
same number is compared with the key and with a literal. -/
def Share.voids (y : Share) : List (Nat × Nat) :=
  let rec equations : Spec.Expr → List (Spec.Expr × Spec.Expr)
    | .op .eq x z => (x,z) :: (z,x) :: equations x ++ equations z
    | .op _ x z => equations x ++ equations z
    | .ite c x z => equations c ++ equations x ++ equations z
    | _ => []
  let all := equations y.part
  List.eraseDups <| all.flatMap fun (x,key) => all.filterMap fun (x',n) => match key, n with
    | .var i, .lit n => if i < y.keys.length && x == x' then some (i,n) else none
    | _, _ => none

def natList (ks : List Expr) : MetaM Expr := mkListLit (.const ``Nat []) ks

private def placeLists (kss : List (List Expr)) : MetaM Expr := do
  mkListLit (← mkAppM ``List #[.const ``Nat []]) (← kss.mapM fun ks => natList ks)

private def placeList (xs : Array (Expr × List Expr)) : MetaM Expr := do
  let ty ← mkAppM ``Prod #[.const ``String [],← mkAppM ``List #[.const ``Nat []]]
  mkListLit ty (← xs.toList.mapM fun (t,ks) => do mkAppM ``Prod.mk #[t,← natList ks])

/-- `v` with a proof of `e.eval s nobody [] = some v`. -/
private def evalIn (g : MVarId) (e s : Expr) : TacticM (Expr × Expr) := g.withContext do
  let lhs ← mkAppM ``Spec.Expr.eval #[s,.const ``Spec.nobody [],← mkListLit (.const ``Nat []) [],e]
  let (r,proof) ← simpTerm lhs true lists
  let some v := r.app2? ``Option.some | throwError "the total of an invariant is not defined everywhere{indentExpr r}"
  return (v.2,← mkExpectedTypeHint proof (← mkEq lhs r))

/-- Simplifies a fact in place. The goal may close. -/
private def simplify (g : MVarId) (h : FVarId) (more : List Name := []) (proofs : Array Expr := #[]) :
    MetaM (Option MVarId) := do
  -- a fact that rewrote itself would be lost
  let some (h,g) ← simpFact g h true (lists ++ more) ((← keyFacts g (some h)) ++ proofs) | return none
  scatter g h

/-- Facts about the entries of the tables of one state in the goal and the context, or with `near` only in the goal. -/
def entries (k : Known) (g : MVarId) (valid : Expr) (near := false) : MetaM (Option MVarId) := do
  if k.first then return some g
  let found ← g.withContext do
    let s := (← instantiateMVars (← inferType valid)).appArg!
    let hits ← IO.mkRef (#[] : Array Expr)
    let visit := fun (e : Expr) => e.forEach fun e => do
      if !e.hasLooseBVars && e.isApp && e.getAppNumArgs == 2 && e.getAppFn == s then
        unless (← hits.get).contains e do hits.modify (·.push e)
    visit (← instantiateMVars (← g.getType))
    unless near do
      for d in ← getLCtx do
        unless d.isImplementationDetail do visit (← instantiateMVars d.type)
    hits.get
  let mut g := g
  for e in found do
    let .lit (.strVal t) := e.getArg! 0 | continue
    let some i := k.spec.tables.findIdx? (·.name == t) | continue
    let some ty := k.spec.tables[i]?.map (·.value) | continue
    if ty.bound.isNone then continue
    let (proof,type) ← g.withContext do
      let less ← mkAppM ``LT.lt #[mkNatLit i,← mkAppM ``List.length
        #[← mkAppM ``Core.Spec.tables #[← k.source]]]
      return (← mkAppM ``Exec.entry_has #[valid,mkNatLit i,← mkDecideProof less,e.getArg! 1],
        ← mkEq (← mkAppM ``Spec.Ty.has #[toExpr ty,e]) (.const ``Bool.true []))
    let (h,g') ← Core.Tactic.haveFact g `entry type proof
    let some g' ← simplify g' h | return none
    g := g'
  return some g

/-- The keys of one table among the places. -/
private def keysIn (T : Expr) (xs : Array (Expr × List Expr)) : MetaM (Option Expr) := do
  let ks := xs.toList.filterMap fun (t,ks) => if t == T then some ks else none
  if ks.isEmpty then return none
  return some (← mkListLit (← mkAppM ``List #[.const ``Nat []]) (← ks.mapM fun k => natList k))

/-- A side condition as a term. -/
private def proved (type : Expr) : TacticM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  discharge goal.mvarId!
  instantiateMVars goal

/-- The tables that an expression reads. -/
partial def tablesOf : Spec.Expr → List String
  | .read t ks => t :: ks.flatMap tablesOf
  | .op _ x y => tablesOf x ++ tablesOf y
  | .ite c x y => tablesOf c ++ tablesOf x ++ tablesOf y
  | _ => []

/-- What a rule about each entry says about two sums: each value of `left` is at most that of `right`, or with `zero` it
is zero where that of `right` is. Both sides add entries at the keys of the rule, each with a factor of its own. -/
structure Pairing where
  keys : List Spec.Ty
  left : Spec.Expr
  right : Spec.Expr
  zero : Bool := false
  deriving BEq

/-- All pairs of sums that the rules compare. Those with `zero` are guesses, see `onceForAll`. -/
def pairings (p : Core.Spec) : List Pairing := List.eraseDups <| p.invariants.flatMap fun i => match i.rule with
  | .every keys test =>
    let vars := (List.range keys.length).map Spec.Expr.var
    let summed := p.invariants.filterMap fun i => match i.rule.whole? with | some (t,keys',_) => if keys' == keys then some t else none | none => none
    let rec adds : Spec.Expr → Bool
      | .read t ks => ks == vars && summed.contains t
      | .op .add x y => adds x && adds y
      | .op .mul x y => x.scoped 0 && adds y || y.scoped 0 && adds x
      | _ => false
    let pair (x y : Spec.Expr) : List Pairing := if adds x && adds y then [{keys,left := x,right := y}] else []
    (test.facts true).flatMap fun
      | (.op .le x y,true) | (.op .lt y x,false) => pair x y
      | (.op .eq x y,true) => pair x y ++ pair y x
      | (e@(.ite ..),true) =>
        let ts := ((tablesOf e).eraseDups.filter fun t => adds (.read t vars)).take 4
        ts.flatMap fun t => (ts.filter (· != t)).map fun u => {keys,left := .read t vars,right := .read u vars,zero := true}
      | _ => []
  | _ => []

/-- The rules that speak of the entries of tables. From these follows what a pairing says. -/
def _root_.Hence.Core.Spec.localRules (p : Core.Spec) : List Spec.Invariant := p.invariants.filter fun i =>
  match i.rule with | .sum .. | .every .. => true | _ => false

/-- A pairing at the state `s` of a path: its proof for all places, the types of their keys, its tables, and the fields that
hold the two sums. -/
structure Paired where
  proof : Expr
  keys : Expr
  tables : List String
  fields : List (List String)

private def isBlank (h : Expr) : MetaM Bool := return (← inferType h).isAppOf ``Spec.State.Blank

def ruleName (root : Name) (i : Nat) : Name := root ++ (`rule).appendIndexAfter (i+1)
def memberName (root : Name) (i : Nat) : Name := root ++ (`member).appendIndexAfter (i+1)
def pairName (root : Name) (i : Nat) : Name := root ++ (`pair).appendIndexAfter (i+1)
def wordName (root : Name) (i : Nat) : Name := root ++ (`word).appendIndexAfter (i+1)

/-- A theorem from `onceForAll`. -/
private def Known.fact? (k : Known) (name : Name → Name) : MetaM (Option Expr) := do
  if k.facts.isAnonymous || k.theory.isSome || !(← getEnv).contains (name k.facts) then return none
  return some (mkConst (name k.facts))

/-- That an invariant is one of the package. -/
def member (k : Known) (i : Spec.Invariant) : MetaM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Membership.mem
    #[← mkAppM ``Core.Spec.invariants #[← k.source],toExpr i])
  unless (← simpGoal goal.mvarId! true []).isNone do throwError "an invariant is not found"
  instantiateMVars goal

/-- Adds a fact in normal form. Conditions about numbers are settled here, and the simplifier only sees a fact
in which one of the known equations occurs. -/
private def noted (g : MVarId) (name : Name) (proof : Expr) : MetaM (Option MVarId) := g.withContext do
  let mut proof := proof
  let mut type ← instantiateMVars (← inferType proof)
  repeat
    let .forallE _ a b _ := type | break
    let some (x,y) := rel? a ``LT.lt | break
    let some (m,n) := (do return (← x.nat?,← y.nat?) : Option (Nat × Nat)) | break
    unless m < n && !b.hasLooseBVars do break
    proof := .app proof (← mkDecideProof a)
    type := b
  let (h,g) ← Core.Tactic.haveFact g name type proof
  let known ← keyFacts g (some h)
  let met ← g.withContext <| known.anyM fun e => do
    let p ← instantiateMVars (← inferType e)
    if p.isForall then return true
    let (whole,p) := match p.ne? with
      | some (_,a,b) => (true,(a,b))
      | none => match p.not?.bind (·.eq?) with
        | some (_,a,b) => (true,(a,b))
        | none => match p.eq? with
          | some (_,a,b) => (false,(a,b))
          | none => (false,(p,p))
    return (type.find? fun t => if whole then t.eq?.any fun (_,a,b) => a == p.1 && b == p.2 else t == p.1).isSome
  if met then simplify g h else scatter g h

/-- A rule about every key at one place. The range of the key is a condition of the fact, and that gives a solver two cases more
in each question. A number as a key almost always has a known range, so for a table with such a key the range is proved first.
The key can be a stored number, as the offer that a loan belongs to. If the path does not have the bounds of stored numbers
yet, `bounds` adds them to the question about the key alone. -/
private def instantiate (g : MVarId) (h tys : Expr) (ks : List Expr)
    (bounds : MVarId → MetaM (Option MVarId) := fun g => pure (some g)) : TacticM Expr := g.withContext do
  let list ← natList ks
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Spec.keysFit #[tys,list])
  let number := (tys.find? (·.isAppOf ``Spec.Ty.word)).isSome
  let sure ← observing? do
    let some g ← if number then bounds goal.mvarId! else pure (some goal.mvarId!) | return
    for g in ← compute g (if number then [``Spec.keysFit] else []) do for g in ← pieces g do
      unless ← linear g do throwError "not known"
  if sure.isSome then return mkApp2 h list (← instantiateMVars goal)
  return .app h list

/-- A type that a term writes out. -/
private def typeOf (e : Expr) : MetaM Spec.Ty := match e.getAppFnArgs with
  | (``Spec.Ty.uint,#[]) => pure .uint
  | (``Spec.Ty.address,#[]) => pure .address
  | (``Spec.Ty.bool,#[]) => pure .bool
  | (``Spec.Ty.bytes32,#[]) => pure .bytes32
  | (``Spec.Ty.word,#[n]) => .word <$> number n
  | (``Spec.Ty.index,#[n]) => .index <$> number n
  | (``Spec.Ty.text,#[n]) => .text <$> number n
  | _ => throwError "{e} is not a type"
where number (n : Expr) : MetaM Nat := match n.nat? with
  | some n => pure n
  | none => throwError "{n} is not a number"

/-- That places belong to objects of these types, so that a sum counts them. The proof follows the list. The simplifier
would go through all facts of the path. A path need not know it, for example if it refuses an argument that is no
address. Only a commit has to. `bounds` is that of `instantiate`. -/
private def objects (g : MVarId) (types : Expr) (places : List (List Expr))
    (bounds : MVarId → MetaM (Option MVarId) := fun g => pure (some g)) : TacticM Expr := g.withContext do
  let facts ← factsOf
  let some (_,tys) := types.listLit? | throwError "the types of the keys are not known"
  let tys ← tys.mapM fun t => return (t,← typeOf t)
  let below (ty : Spec.Ty) (key : Expr) : TacticM Expr := do
    let some b := ty.bound | throwError "a key without a bound"
    let lt ← mkLt key (mkNatLit b)
    let lt ← match facts.find? (·.2 == lt) with
      | some (h,_) => pure (.fvar h)
      | none => do
        let goal ← mkFreshExprSyntheticOpaqueMVar lt
        if let some g ← bounds goal.mvarId! then
          for g in ← compute g do for g in ← pieces g do
            unless ← linear g do throwError "{key} is not known to be a value of its type"
        instantiateMVars goal
    mkAppOptM ``Spec.has_below #[toExpr ty,mkNatLit b,key,← mkEqRefl (toExpr ty.bound),lt]
  let object (ks : List Expr) : TacticM Expr := do
    unless ks.length == tys.length do throwError "a wrong number of keys"
    let (_,_,proof) ← (tys.zip ks).foldrM (init := ([],[],mkConst ``Spec.keysFit_nil)) fun ((t,ty),key) (ts,ks,rest) => do
      let more ← mkListLit (.const ``Spec.Ty []) ts
      return (t :: ts,key :: ks,mkAppN (.const ``Spec.keysFit_cons []) #[t,more,key,← natList ks,← below ty key,rest])
    return proof
  let (_,proof) ← places.foldrM (init := ([],mkApp (.const ``Spec.objects_nil []) types)) fun ks (done,rest) => do
    let list ← natList ks
    let more ← mkListLit (← mkAppM ``List #[.const ``Nat []]) done
    return (list :: done,mkAppN (.const ``Spec.objects_cons []) #[types,list,more,← object ks,rest])
  return proof

/-- The keys of these places in the table, as in `keysIn`. -/
private def placesIn (T : Expr) (xs : Array (Expr × List Expr)) : List (List Expr) :=
  xs.toList.filterMap fun (t,ks) => if t == T then some ks else none

/-- These entries of a table are at most their sum `h`. If they are all entries of the table, they are equal to it. -/
private def partOf (g : MVarId) (h : FVarId) (T tys : Expr) (places : List (List Expr))
    (bounds : MVarId → MetaM (Option MVarId) := fun g => pure (some g)) : TacticM Expr := g.withContext do
  let some list ← keysIn T (places.toArray.map ((T,·))) | throwError "no keys"
  let args := #[.fvar h,list,← proved (← mkAppM ``List.Nodup #[list]),← objects g tys places bounds]
  let types ← ((tys.listLit?.map (·.2)).getD []).mapM fun t => typeOf t
  if Spec.howMany types == some places.length then
    mkAppM ``Spec.Total.whole (args.push (← mkEqRefl (toExpr (some places.length))))
  else mkAppM ``Spec.Total.le args

/-- The sums over a part of the records that a method touches, for one rule. -/
private def sharesAt (g : MVarId) (r : Spec.Rule) (xs : Array (Expr × List Expr)) (own : Option (List Expr) := none) : MetaM (List Share) := do
  let places := xs.toList.filterMap fun (T,ks) => match T with | .lit (.strVal T) => some (T,ks) | _ => none
  return shares r places (← unequal g) own

/-- `v` with a proof of `e = some v`, where the path decides which keys are equal. A difference has a value only under a
condition, as `size - paid` of a grant, and another rule has to give it. -/
private def valueIn (g : MVarId) (e : Expr) : TacticM (Expr × Expr) := g.withContext do
  let (r,proof) ← simpTerm e true (lists ++ [``Spec.Expr.adds]) (← keyFacts g)
  let mut (r,proof) := (r,← mkExpectedTypeHint proof (← mkEq e r))
  repeat
    let (``ite,#[_,c,_,yes,no]) := r.getAppFnArgs | break
    let rule ← if no.isAppOf ``Option.none then pure ``if_pos else if yes.isAppOf ``Option.none then pure ``if_neg else break
    let c ← proved (if rule == ``if_pos then c else mkNot c)
    let step := mkAppN (.const rule r.getAppFn.constLevels!) #[r.getArg! 1,r.getArg! 2,c,r.getArg! 0,yes,no]
    proof ← mkEqTrans proof step
    r := if rule == ``if_pos then yes else no
  let some v := r.app2? ``Option.some | throwError "a summand or the total is not defined everywhere{indentExpr r}"
  return (v.2,proof)

/-- What the total is, and what the summands of the places add up to. -/
private def Share.total_ (y : Share) (g : MVarId) (s : Expr) (total : Expr := toExpr y.total) : TacticM (Expr × Expr) := do
  valueIn g (← mkAppM ``Spec.Expr.eval #[s,.const ``Spec.nobody [],← natList y.keys,total])
private def Share.adds_ (y : Share) (g : MVarId) (s : Expr) (inner : List (List Expr)) : TacticM (Expr × Expr) := do
  valueIn g (← mkAppM ``Spec.Expr.adds #[toExpr y.part,s,← natList y.keys,← placeLists inner])

/-- The places of a sum as a list, and that they are different objects. -/
private def Share.listed (y : Share) (g : MVarId) (inner : List (List Expr))
    (bounds : MVarId → MetaM (Option MVarId) := fun g => pure (some g)) : TacticM (Expr × Expr × Expr) := g.withContext do
  let list ← placeLists inner
  return (list,← proved (← mkAppM ``List.Nodup #[list]),← objects g (toExpr y.tys) inner bounds)

/-- What the rule `h` says at the outer keys of the share. -/
private def Share.here (y : Share) (g : MVarId) (h : Expr) (bounds : MVarId → MetaM (Option MVarId) := fun g => pure (some g)) :
    TacticM Expr := g.withContext do
  let keys ← natList y.keys
  let fits ← objects g (toExpr y.outer) [y.keys] bounds
  let one ← mkAppOptM ``List.mem_cons_self #[none,keys,← placeLists []]
  mkAppM ``Spec.sum_at #[h,keys,mkApp2 fits keys one]

/-- Introduces keys of these types. The second list has their ranges. -/
private def introKeys (g : MVarId) (n : Nat) : MetaM (Array FVarId × Array FVarId × MVarId) := do
  let mut h := g
  let mut keys := #[]
  let mut fits := #[]
  for _ in [0:n] do
    let [g] ← h.applyConst ``Spec.every_cons | throwError "the keys of a rule are not a finite list"
    let (xs,g) ← g.introN 2 [`key,`fit]
    (keys,fits,h) := (keys.push xs[0]!,fits.push xs[1]!,g)
  let [g] ← h.applyConst ``Spec.every_nil | throwError "the keys of a rule are not a finite list"
  return (keys,fits,g)

/-- Before a constructor every sum is zero, see `Spec.sum_blank`. -/
private def blankSum (g : MVarId) (s : Expr) (n m : Nat) (outer tys part : Expr) : TacticM Expr := g.withContext do
  let zero ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
    let each ← withLocalDeclD `k (← mkAppM ``List #[.const ``Nat []]) fun x => do
      let value ← mkAppM ``Spec.Expr.eval #[s,.const ``Spec.nobody [],← mkAppM ``HAppend.hAppend #[ks,x],part]
      mkForallFVars #[x] (← mkArrow (← mkAppM ``Spec.keysFit #[tys,x]) (← mkEq value (← mkAppM ``Option.some #[mkNatLit 0])))
    mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[outer,ks]) each))
  let (_,_,g) ← introKeys zero.mvarId! n
  let (_,_,g) ← introKeys g m
  for g in ← compute g do for g in ← pieces g do
    unless ← linear g do throwError "a record that nobody has written to counts"
  mkAppM ``Spec.sum_blank #[← instantiateMVars zero]

/-- Outside of the places each summand is what it was. -/
private def Share.still (y : Share) (g : MVarId) (s t list : Expr) (proofs : Array Expr := #[]) : TacticM Expr := g.withContext do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Spec.Expr.Still #[toExpr y.part,toExpr y.tys,s,t,← natList y.keys,list])
  let some type ← unfoldDefinition? (← goal.mvarId!.getType) | throwError "Still"
  let (_,fits,g) ← introKeys (← goal.mvarId!.replaceTargetDefEq type) y.tys.length
  let (out,g) ← g.intro `out
  let mut left := g
  for h in fits.push out do
    let some g ← simplify left h | return ← instantiateMVars goal
    left := g
  for g in ← compute left [] proofs do for g in ← pieces g do
    unless ← linear g do throwError "a summand changes that no key of the method names{indentExpr (← g.getType)}"
  instantiateMVars goal

/-- At some outer keys nothing counts, see `Share.voids`. There the total is zero. -/
private def Share.nothing (y : Share) (g : MVarId) (sum total : Expr) : TacticM (List Expr) := g.withContext do
  y.voids.filterMapM fun (i,n) => observing? do
    let some key := y.keys[i]? | throwError "no key"
    if key.nat?.any (· != n) then throwError "another key"
    let state := (← inferType sum).getArg! 3
    withLocalDeclD `same (← mkEq key (mkNatLit n)) fun same => do
      let goal ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
        let value ← mkAppM ``Spec.Expr.eval #[state,.const ``Spec.nobody [],← mkAppM ``HAppend.hAppend #[← natList y.keys,ks],toExpr y.part]
        mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[toExpr y.tys,ks]) (← mkEq value (← mkAppM ``Option.some #[mkNatLit 0]))))
      let (_,_,g) ← introKeys goal.mvarId! y.tys.length
      for g in ← compute g do for g in ← pieces g do unless ← linear g do throwError "something counts"
      mkLambdaFVars #[same] (← mkAppM ``Spec.part_void #[sum,← instantiateMVars goal,total])

/-- The sum that the ether has to cover, as a rule. Its total is any number. -/
private def Known.backed? (k : Known) : Option Spec.Rule := match k.spec.owes with
  | some ⟨_,.sum tys part⟩ => some (.sum [] tys part (.lit 0))
  | _ => none

/-- What the invariants say about the state `s` at the touched places. The list
has the fact `Total s T tys v` of every sum. Two sums over the same whole table are equal. -/
def invariants (k : Known) (g : MVarId) (valid s : Expr) (xs : Array (Expr × List Expr)) :
    TacticM (Option (MVarId × List (Option Expr))) := do
  let bounds := (entries k · valid (near := true))
  -- a sum over a part of the records also leads to its total, as from `units(p, a)` to `p.total`
  let mut xs := xs
  for i in k.spec.invariants do
    if i.rule matches .sum .. && i.rule.whole?.isNone then
      for y in ← sharesAt g i.rule xs do
        for (T,ks) in y.places do unless xs.contains (toExpr T,ks) do xs := xs.push (toExpr T,ks)
  let mut g := g
  let mut totals := []
  let mut parts := #[]
  for (i,n) in k.spec.invariants.zipIdx do
    if k.first && s.isFVar && (← g.withContext <| isBlank valid) then
      -- `valid` says here that all tables are empty
      if let some (T,tys,_) := i.rule.whole? then
        let (h,g') ← note g (← g.withContext <| mkAppM ``Spec.State.Blank.total #[valid,toExpr T,toExpr tys]) `total
        g := g'
        totals := totals ++ [some (.fvar h)]
      else if let .sum outer tys part _ := i.rule then
        let some blank ← observing? (blankSum g s outer.length tys.length (toExpr outer) (toExpr tys) (toExpr part)) |
          totals := totals ++ [none]
          continue
        let (h,g') ← note g blank `share
        g := g'
        totals := totals ++ [some (.fvar h)]
      else totals := totals ++ [none]
      continue
    if s.isFVar then
      if let some rule ← k.fact? (ruleName · n) then
        let some g' ← noted g `rule (mkApp2 rule s valid) | return none
        g := g'
        totals := totals ++ [none]
        continue
    let mem ← match ← k.fact? (memberName · n) with
      | some e => pure e
      | none => g.withContext <| member k i
    if let some (T,tys,e) := i.rule.whole? then
      let (_,eval) ← evalIn g (toExpr e) s
      let total ← g.withContext do
        mkAppM ``Spec.total_of #[valid,toExpr i,mem,← mkEqRefl (toExpr i.rule),eval]
      let (h,g') ← note g total `total
      g := g'
      totals := totals ++ [some (.fvar h)]
      let same := (k.spec.invariants.zip totals).findSome? fun (i',h') => match i'.rule.whole?, h' with
        | some (T',tys',e'), some h' => if T' == T && tys' == tys && e' != e then some h' else none
        | _, _ => none
      if let some h' := same then
        let equal ← g.withContext do mkAppM ``Spec.Adds.unique #[← mkAppM ``Spec.Total.adds #[h'],← mkAppM ``Spec.Total.adds #[.fvar h]]
        let (h,g') ← note g equal `rule
        let some g' ← simplify g' h | return none
        g := g'
      let at_ := placesIn (toExpr T) xs
      let part := fun ks => observing? (partOf g h (toExpr T) (toExpr tys) ks bounds)
      -- a table with few keys has no other entries, so the sum is that of all of them
      let all := Spec.few tys
      let whole ← if all.isEmpty then pure [] else pure (← part (all.map (·.map toExpr))).toList
      -- places that may be one are taken one at a time
      let sums ← if !whole.isEmpty && at_.all (·.all (·.nat?.isSome)) then pure []
        else if (← undecided g (xs.filter (·.1 == toExpr T))).isNone then pure (← part at_).toList
        else at_.filterMapM fun ks => part [ks]
      let sums := whole ++ sums
      for proof in sums do
        let (h,g') ← note g proof `sum
        let some g' ← simplify g' h | return none
        g := g'
      continue
    if i.rule matches .sum .. then
      let (h,g') ← note g (← g.withContext do
        mkExpectedTypeHint (mkApp2 (← mkAppM ``And.right #[valid]) (toExpr i) mem) (← mkAppM ``Spec.Rule.Holds #[s,toExpr i.rule])) `share
      g := g'
      totals := totals ++ [some (.fvar h)]
      parts := parts.push (i.rule,h)
      continue
    match i.rule with
    | .holds _ =>
      let (proof,type) ← g.withContext do
        return (mkApp2 (← mkAppM ``And.right #[valid]) (toExpr i) mem,
          ← mkAppM ``Spec.Rule.Holds #[s,toExpr i.rule])
      let (h,g') ← Core.Tactic.haveFact g `rule type proof
      let some g' ← simplify g' h [``Spec.Rule.Holds] | return none
      g := g'
      totals := totals ++ [none]
    | .every tys test =>
      let (proof,type) ← g.withContext do
        let type ← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
          mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[toExpr tys,ks])
            (← mkAppM ``Spec.Expr.True #[s,.const ``Spec.nobody [],ks,toExpr test]))
        return (mkApp2 (← mkAppM ``And.right #[valid]) (toExpr i) mem,type)
      let (h,g') ← Core.Tactic.haveFact g `each type proof
      g := g'
      totals := totals ++ [some (.fvar h)]
      -- what it says about the touched places
      let mut seen : Array (List Expr) := #[]
      for (_,ks) in xs do
        if ks.length != tys.length || seen.contains ks then continue
        seen := seen.push ks
        let (h,g') ← note g (← instantiate g (.fvar h) (toExpr tys) ks bounds) `rule
        let some g' ← simplify g' h [``Spec.keysFit] | return none
        g := g'
    | _ => totals := totals ++ [none]
  -- a summand can have a value only because of another rule, so these come last
  for (rule,h) in parts do
    for y in ← sharesAt g rule xs do
      -- records that may be one are taken one at a time
      let open_ := (← undecided g (y.inner.toArray.map (mkConst ``Unit,·))).isSome
      let some (sum,total) ← observing? (do return (← y.here g (.fvar h) bounds,(← y.total_ g s).2)) | continue
      let mut proofs ← y.nothing g sum total
      for part in if open_ then y.inner.map ([·]) else [y.inner] do
        if let some proof ← observing? (do
          let (list,nd,real) ← y.listed g part bounds
          let (_,adds) ← y.adds_ g s part
          g.withContext <| mkAppM ``Spec.part_le #[sum,list,nd,real,total,adds]) then proofs := proof :: proofs
      for proof in proofs do
        let (h,g') ← note g proof `sum
        let some g' ← simplify g' h | return none
        g := g'
  -- The sum that the ether covers is no invariant, but its records are bounded in the same way. As above, this says something
  -- about two records together as soon as they are known to be different.
  if let some rule := k.backed? then
    if let some (old,t) := (← g.withContext factsOf).find? fun (_,t) => t.isAppOfArity ``Spec.SumAt 5 && t.getArg! 3 == s then
      for y in ← sharesAt g rule xs (some []) do
        let open_ := (← undecided g (y.inner.toArray.map (mkConst ``Unit,·))).isSome
        for part in if open_ then y.inner.map ([·]) else [y.inner] do
          let some proof ← observing? (do
            let (list,nd,real) ← y.listed g part bounds
            let (_,adds) ← y.adds_ g s part
            g.withContext do
              mkAppM ``Spec.part_le #[.fvar old,list,nd,real,← mkEqRefl (← mkAppM ``Option.some #[(t.getArg! 2).appArg!]),adds]) | continue
          let (h,g') ← note g proof `sum
          let some g' ← simplify g' h | return none
          g := g'
  return some (g,totals)

/-- The entries in a term, as state, table and keys. -/
private def entriesIn (e : Expr) : MetaM (Array (Expr × Expr × List Expr)) := do
  let hits ← IO.mkRef #[]
  e.forEach fun e => do
    unless e.getAppNumArgs == 2 && e.getAppFn.isFVar && !e.hasLooseBVars do return
    let (.lit (.strVal _),some (_,ks)) := (e.getArg! 0,(e.getArg! 1).listLit?) | return
    let x := (e.getAppFn,e.getArg! 0,ks)
    unless (← hits.get).contains x do hits.modify (·.push x)
  hits.get

/-- The sums in the context, each with the touched entries of its table and the others that the goal needs, directly or
through the rules about them. Only sums with such others. -/
private def untouched (g : MVarId) (xs : Array (Expr × List Expr)) :
    MetaM (Array (FVarId × Expr × Expr × List (List Expr) × List (List Expr))) := g.withContext do
  let mut totals := #[]
  let mut rules := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    if type.isAppOfArity ``Spec.Total 4 then totals := totals.push (d.fvarId,type.getArg! 0,type.getArg! 1,type.getArg! 2)
    else if d.userName.eraseMacroScopes == `rule then rules := rules.push (← entriesIn type)
  if totals.isEmpty then return #[]
  let mut needed ← entriesIn (← instantiateMVars (← g.getType))
  for _ in [0:rules.size] do
    let before := needed.size
    for es in rules do
      if es.any needed.contains then needed := needed ++ es.filter (!needed.contains ·)
    if needed.size == before then break
  return totals.filterMap fun (h,s,T,tys) => do
    let touched := (xs.filterMap fun (t,ks) => if t == T then some ks else none).toList.eraseDups
    let others := (needed.filterMap fun (s',t,ks) =>
      if s' == s && t == T && !touched.contains ks then some ks else none).toList
    guard !others.isEmpty
    return (h,T,tys,touched,others)

/-- A rule can speak of entries that the method did not touch. Together with the touched ones they are at most the sum of
their table. -/
private def beside (g : MVarId) (xs : Array (Expr × List Expr)) : TacticM (Option MVarId) := g.withContext do
  let mut proofs := #[]
  for (h,T,tys,touched,others) in ← untouched g xs do
    let least (kss : List (List Expr)) : TacticM (Option Expr) := observing? (partOf g h T tys kss)
    if let some proof ← least (touched ++ others) then proofs := proofs.push proof
    else
      -- places that may be one are taken in pairs
      for o in others do
        let pairs ← touched.filterMapM fun ks => least [ks,o]
        let single ← if pairs.isEmpty then least [o] else pure none
        proofs := proofs ++ (if pairs.isEmpty then single.toArray else pairs.toArray)
  let mut g := g
  for proof in proofs do
    let (h,g') ← note g proof `sum
    let some g' ← simplify g' h | return none
    g := g'
  return some g

/-- The rules about every key at keys that the method did not touch: at `keys`, for which a rule is proved, and at those of
the entries that the goal names. Only rules that read a table of such an entry. A cap can fall although it bounds every
entry, because another rule has a lower bound for them. -/
private def ruled (g : MVarId) (xs : Array (Expr × List Expr)) (own : Option Expr) (keys : List Expr) :
    TacticM (Option MVarId) := do
  let every ← g.withContext do (← getLCtx).foldlM (init := #[]) fun out d => do
    if d.isImplementationDetail || d.userName.eraseMacroScopes != `each then return out
    let type ← instantiateMVars d.type
    let .forallE _ _ (.forallE _ fit _ _) _ := type | return out
    unless fit.isAppOfArity ``Spec.keysFit 2 do return out
    let tys := fit.getArg! 0
    let some (_,list) := tys.listLit? | return out
    return out.push (d.toExpr,type,tys,list.length)
  if every.isEmpty then return some g
  let mut g := g
  let mut needed ← g.withContext do entriesIn (← instantiateMVars (← g.getType))
  let mut used : Array (Expr × List Expr) := own.toArray.map (·,keys)
  for _ in [0:every.size] do
    let before := used.size
    for (h,type,tys,n) in every do
      for ks in (keys :: (needed.map (·.2.2)).toList).eraseDups do
        if ks.length != n || used.contains (h,ks) || xs.any (·.2 == ks) then continue
        unless needed.any fun (_,T,ks') => (ks' == ks || ks == keys && ks'.any keys.contains) && T.occurs type do continue
        used := used.push (h,ks)
        let (r,g') ← note g (← instantiate g h tys ks) `rule
        let more ← g'.withContext do entriesIn (← instantiateMVars (← r.getType))
        let some g' ← simplify g' r [``Spec.keysFit,``Spec.Expr.True] | return none
        g := g'
        needed := needed ++ more.filter (!needed.contains ·)
    if used.size == before then break
  return some g

/-- Two keys are one by the fact `h`, and neither is a variable that could disappear, as with a record and the account that
it names. The equation stays, and one key is written as the other. `keyFacts` rewrites in the same direction: a key that
occurs in the other one stays, or it would be rewritten for ever. Returns how to write a key now. -/
private def joinKeys (g : MVarId) (h : FVarId) : TacticM (Option (MVarId × (Expr → Expr))) := do
  let some (_,a,b) := (← g.withContext do instantiateMVars (← h.getType)).eq? | throwError "no equation of two keys"
  let (out,stays) := if a.nat?.isSome && b.nat?.isNone || a.occurs b then (b,a) else (a,b)
  let mut g := g
  for d in (← g.getDecl).lctx do
    if d.fvarId != h && [`rule,`sum,`entry].contains d.userName.eraseMacroScopes then
      let some g' ← simplify g d.fvarId | return none
      g := g'
  return some (g,fun k => k.replace fun e => if e == out then some stays else none)

/-- The pairings of a contract at the state `s`, where `holds` proves its `localRules`. -/
private def Known.pairedBy (k : Known) (s : Expr) (holds : Array Expr) : MetaM (Array Paired) :=
  (pairings k.spec).toArray.zipIdx.filterMapM fun (p,n) => do
    let some proof ← k.fact? (pairName · n) | return none
    let fields := fun e => k.spec.invariants.flatMap fun i => match i.rule.whole? with
      | some (t,_,total) => if (tablesOf e).contains t then tablesOf total else []
      | none => []
    return some {proof := mkAppN (.app proof s) holds,keys := toExpr p.keys,tables := tablesOf p.left ++ tablesOf p.right,fields := [fields p.left,fields p.right]}

/-- The pairings of a contract at the state `s` in which a path begins. -/
private def Known.paired (k : Known) (valid s : Expr) : MetaM (Array Paired) := do
  if k.first || !s.isFVar || (pairings k.spec).isEmpty then return #[]
  let rules ← mkAppM ``And.right #[valid]
  k.pairedBy s (← k.spec.localRules.toArray.mapM fun i => return mkApp2 rules (toExpr i) (← member k i))

/-- The pairings at the state after a commit, from the goals that its `localRules` hold. They speak of the sums as a whole, so
no touched place matters: how an entry was rounded is settled where the rule about each entry is proved. -/
private def Known.after (k : Known) (goals : Array (MVarId × Spec.Invariant)) : MetaM (Array Paired) := do
  let near := goals.filter fun (_,i) => k.spec.localRules.contains i
  let some (g,_) := near[0]? | return #[]
  if k.first || (pairings k.spec).isEmpty || near.size != k.spec.localRules.length then return #[]
  let state := (← instantiateMVars (← g.getType)).appFn!.appArg!
  return (← k.pairedBy state (near.map (.mvar ·.1))).map ({· with tables := []})

/-- The keys at which the method touched one of the tables. -/
private def Paired.places (p : Paired) (xs : Array (Expr × List Expr)) : List (List Expr) :=
  (xs.filterMap fun (t,ks) => if p.tables.any (toExpr · == t) then some ks else none).toList.eraseDups

/-- Adds what the pairings say about the touched places. -/
private def together (g : MVarId) (ps : Array Paired) (xs : Array (Expr × List Expr)) : TacticM (Option MVarId) := do
  let mut g := g
  for p in ps do
    let some proof ← g.withContext <| observing? do
      let list ← mkListLit (← mkAppM ``List #[.const ``Nat []]) (← (p.places xs).mapM fun ks => natList ks)
      return mkApp3 p.proof list (← proved (← mkAppM ``List.Nodup #[list])) (← objects g p.keys (p.places xs)) | continue
    let (h,g') ← note g proof `sum
    let some g' ← simplify g' h | return none
    g := g'
  return some g

/-- Adds that the number after the result of a search is too large. A root that rounds down is known to the arithmetic by what it
does not exceed, but that it is not zero follows only from the other side. -/
private def pastRoots (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut out := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).isAppOfArity ``Math.Top 2 do continue
    let proof ← mkAppM ``Math.Top.next #[d.toExpr]
    let (type,same) ← simpTerm (← inferType proof) true [``Math.Convex.Below,``Math.Poly.eval]
    if type.isConstOf ``True || type.isConstOf ``False then continue
    out := (← Core.Tactic.haveFact out `next type (← mkEqMP same proof)).2
  return if out == g then none else some out

/-- The arithmetic of a condition after a commit, with `pastRoots` once it has failed without. -/
private def finish (g : MVarId) : TacticM Unit := do
  let s ← saveState
  try arith g catch e =>
    s.restore
    let some g ← pastRoots g | throw e
    arith g

/-- Proves a condition after a commit. An entry that it names can be a touched one, such as that of the owner if the owner
calls. The condition asks the same, so these are its cases. `ps` says which sums a rule compares. If the condition names both of
them, this is tried first with the linear solver. If it names one, this comes last, after the condition has failed without it.
Then there are also the cases whether two touched places are one. -/
private partial def settle (g : MVarId) (ps : Array Paired) (xs : Array (Expr × List Expr)) (depth := 8) (last := false) : TacticM Unit := do
  let places := (← untouched g xs).flatMap fun (_,T,_,touched,others) => ((touched ++ others).map ((T,·))).toArray
  let named ← if ps.isEmpty then pure #[] else g.withContext do
    fields (namesOf (← factsOf)) (← instantiateMVars (← g.getType))
  let names := fun (ts : List String) => ts.any (named.contains <| toExpr ·)
  let near := ps.filter (·.fields.any names)
  let places := if last then places ++ near.flatMap fun p => ((p.places xs).map (mkConst ``Unit,·)).toArray else places
  let pair ← if depth == 0 then pure none else undecided g places
  let some (a,b) := pair | do
    let some g ← beside g xs | return
    if near.isEmpty then return ← finish g
    if last then
      if let some g ← together g near xs then finish g
      return
    let s ← saveState
    let both := near.filter (·.fields.all fun ts => ts.isEmpty || names ts)
    unless both.isEmpty do
      let some h ← together g both xs | return
      if ← linear h then return
      s.restore
    try arith g catch _ =>
      s.restore
      settle g near xs depth true
  let (yes,no) ← g.byCases (← g.withContext <| mkEq a b) `same
  let next (g : MVarId) (xs : Array (Expr × List Expr)) : TacticM Unit := do
    for g in ← compute g do for g in ← pieces g do settle g ps xs (depth-1) last
  unless ← dead? no.mvarId do next no.mvarId xs
  unless ← dead? yes.mvarId do
    let gone ← yes.mvarId.withContext do
      for (x,symm) in [(a,false),(b,true)] do
        unless x.isFVar do continue
        if let some r ← observing? (substCore yes.mvarId yes.fvarId (symm := symm) (clearH := true)) then return some r
      return none
    if let some (σ,g) := gone then next g (xs.map fun (t,ks) => (t,ks.map σ.apply))
    else
      let some (g,write) ← joinKeys yes.mvarId yes.fvarId | return
      next g (xs.map fun (t,ks) => (t,ks.map write))
where
  /-- The tables of a condition, also behind the names that the path has for their words. -/
  fields (names : Array (Expr × Expr × FVarId)) (e : Expr) (depth := 4) : MetaM (Array Expr) := do
    let own := (← entriesIn e).map (·.2.1)
    match depth with
    | 0 => return own
    | depth+1 => (collectFVars {} e).fvarIds.foldlM (init := own) fun out x => do
      let some (_,t,_) := names.find? (·.1 == .fvar x) | return out
      return out ++ (← fields names t depth)

/-- Closes a goal that is a fact as it is written. A comparison up to computation would count numbers near 2^256 in unary. -/
private def stated (g : MVarId) : MetaM Bool := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == goal then
      g.assign d.toExpr
      return true
  return false

/-- A sum over a part of the records after the transition. `old` says what it was. Two touched places that may be one are two
cases. The goal is the sum with its new total, or with `owes` that the ether covers it, whatever it is. -/
private partial def shareAt (r : Spec.Rule) (old : Expr) (ps : Array Paired) (g : MVarId) (keys : List Expr)
    (xs : Array (Expr × List Expr)) (owes : Option Expr := none) : TacticM Unit := do
  let some y := (← sharesAt g r xs keys).head? | throwError "no sum"
  let own := y.places.toArray.map fun (T,ks) => (toExpr T,ks)
  let mut pair ← undecided g (y.inner.toArray.map (mkConst ``Unit,·))
  for x in own do
    for x' in xs do
      if pair.isNone then pair ← undecided g #[x,x']
  if let some (a,b) := pair then
    let (yes,no) ← g.byCases (← g.withContext <| mkEq a b)
    unless ← dead? no.mvarId do shareAt r old ps no.mvarId keys xs owes
    unless ← dead? yes.mvarId do
      let gone ← yes.mvarId.withContext do
        for symm in [keys.contains b,!keys.contains b] do
          if let some r ← observing? (substCore yes.mvarId yes.fvarId (symm := symm) (clearH := true)) then return some r
        return none
      if let some (σ,g) := gone then shareAt r (σ.apply old) ps g (keys.map σ.apply) (xs.map fun (t,ks) => (t,ks.map σ.apply)) owes
      else if let some (g,write) ← joinKeys yes.mvarId yes.fvarId then
        shareAt r old ps g (keys.map write) (xs.map fun (t,ks) => (t,ks.map write)) owes
    return
  let next ← g.withContext do
    let known ← instantiateMVars (← inferType old)
    if let some owes := owes then
      let (s,after) := (known.getArg! 3,(← instantiateMVars (← g.getType)).getArg! 1)
      let (list,nd,real) ← y.listed g y.inner
      let still ← y.still g s after list
      let ((_,ha),(_,hb)) := (← y.adds_ g s y.inner,← y.adds_ g after y.inner)
      let [next] ← applyWith g ``Spec.Backs.of_sum [(`owes,owes),(`old,old),(`xs,list),(`nd,nd),(`real,real),(`still,still),
        (`ha,ha),(`hb,hb)] | throwError "the ether for a sum"
      return next
    let (s,after) := (known.getArg! 0,(← instantiateMVars (← g.getType)).getArg! 3)
    let (list,nd,real) ← y.listed g y.inner
    let still ← y.still g s after list
    let sum ← y.here g old
    let ((_,hn),(_,ha)) := (← y.total_ g s (known.getArg! 1 |>.getArg! 3),← y.adds_ g s y.inner)
    let ((_,hm),(_,hb)) := (← y.total_ g after,← y.adds_ g after y.inner)
    let part ← mkAppM ``Spec.part_keeps #[sum,list,nd,real,still,hn,hm,ha,hb]
    let next ← mkFreshExprSyntheticOpaqueMVar (← inferType part).bindingDomain!
    g.assign (.app part next)
    return next.mvarId!
  let (h,g) ← next.intro `sum
  let some g ← simplify g h | return
  for h in ← compute g do for h in ← pieces h do
    unless ← stated h do
      if let some h ← ruled h xs none keys then settle h ps xs

/-- One invariant holds after the transition. -/
private partial def keepInvariant (i? : Option Spec.Invariant) (g : MVarId) (total : Option Expr) (ps : Array Paired) (xs : Array (Expr × List Expr)) :
    TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let rule ← whnfR t.appArg!
  let after := t.appFn!.appArg!
  if rule.isAppOfArity ``Spec.Rule.sum 4 then
    let (tys,part) := (rule.getArg! 1,rule.getArg! 2)
    let some total := total | throwError "the sum at entry is unknown"
    let type ← instantiateMVars (← inferType total)
    if type.isAppOfArity ``Spec.Rule.Holds 2 then return ← keepShare total (type.getArg! 0) after rule
    let T := part.getArg! 0
    let (v,eval) ← evalIn g (rule.getArg! 3) after
    let list := (← keysIn T xs).getD (← mkListLit (← mkAppM ``List #[.const ``Nat []]) [])
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Spec.Total #[after,T,tys,v])
    let gs ← applyWith goal.mvarId! ``Spec.Total.move [(`a,total),(`xs,list),(`real,← objects g tys (placesIn T xs))]
    for g in gs do
      if (← g.getType).isForall then
        for g in ← g.applyConst ``Spec.State.puts_beside do discharge g
      else discharge g
    g.assign (← mkAppM ``Spec.holds_sum #[eval,← instantiateMVars goal])
  else if rule.isAppOfArity ``Spec.Rule.every 2 then
    let test := rule.getArg! 1
    let goal ← mkFreshExprSyntheticOpaqueMVar <| ← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
      mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[rule.getArg! 0,ks])
        (← mkAppM ``Spec.Expr.True #[after,.const ``Spec.nobody [],ks,test]))
    g.assign goal
    let mut g := goal.mvarId!
    let mut keys : Array FVarId := #[]
    let mut fits : Array FVarId := #[]
    repeat
      let some [g'] ← observing? (g.applyConst ``Spec.every_cons) | break
      let (xs,g') ← g'.introN 2 [`key,`fit]
      keys := keys.push xs[0]!
      fits := fits.push xs[1]!
      g := g'
    let [g'] ← g.applyConst ``Spec.every_nil | throwError "the keys of a rule are not a finite list"
    g := g'
    if let some h := total then
      let proof ← g.withContext do
        let fit ← fits.foldrM (init := mkConst ``True.intro) fun h rest => do mkAppM ``And.intro #[.fvar h,rest]
        let ks ← natList (keys.toList.map .fvar)
        mkAppM' h #[ks,← mkExpectedTypeHint fit (← mkAppM ``Spec.keysFit #[rule.getArg! 0,ks])]
      g := (← note g proof `rule).2
    for h in fits do
      let some g' ← simplify g h | return
      g := g'
    split g (keys.map .fvar) xs
  else
    for g in ← compute g [``Spec.Rule.Holds] do for g in ← pieces g do
      unless ← stated g do
        if let some g ← ruled g xs none [] then settle g ps xs
where
  /-- A sum over a part of the records, given that it held at `s`. First the outer keys are compared with the touched places. -/
  keepShare (old s after rule : Expr) : TacticM Unit := do
    let some i := i? | throwError "an unknown sum"
    let .sum outer .. := i.rule | throwError "not a sum"
    let goal ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
      mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[rule.getArg! 0,ks])
        (← mkAppM ``Spec.SumAt #[rule.getArg! 1,rule.getArg! 2,rule.getArg! 3,after,ks])))
    g.assign goal
    let (keys,fits,g) ← introKeys goal.mvarId! outer.length
    let mut g := g
    for h in fits do
      let some g' ← simplify g h | return
      g := g'
    shareAt i.rule old ps g (keys.toList.map .fvar) xs
  /-- Decides which touched place the keys name, if any. -/
  split (g : MVarId) (keys : Array Expr) (xs : Array (Expr × List Expr)) : TacticM Unit := do
    for (t,ks) in xs do
      unless ks.length == keys.size do continue
      let some (a,b) ← undecided g #[(t,ks),(t,keys.toList)] | continue
      let (yes,no) ← g.byCases (← g.withContext <| mkEq a b)
      unless ← dead? no.mvarId do split no.mvarId keys xs
      unless ← dead? yes.mvarId do
        -- the new key disappears, all others keep their names
        let gone ← yes.mvarId.withContext do
          for symm in [keys.contains b,!keys.contains b] do
            if let some r ← observing? (substCore yes.mvarId yes.fvarId (symm := symm) (clearH := true)) then
              return some r
          return none
        if let some (σ,y) := gone then split y (keys.map σ.apply) (xs.map fun (t,ks) => (t,ks.map σ.apply))
        else if let some (y,write) ← joinKeys yes.mvarId yes.fvarId then
          split y (keys.map write) (xs.map fun (t,ks) => (t,ks.map write))
      return
    done g xs keys.toList
  done (start : MVarId) (xs : Array (Expr × List Expr)) (keys : List Expr) : TacticM Unit := do
    let mut g := start
    for d in (← start.getDecl).lctx do
      if d.userName.eraseMacroScopes == `rule then
        let some g' ← simplify g d.fvarId | return
        g := g'
    for h in ← compute g [``Spec.Expr.True] do for h in ← pieces h do
      unless ← stated h do
        if let some h ← ruled h xs total keys then settle h ps xs

/-- The tables for which the updates in `e` leave the value to the invariants. -/
private def leftOpen (e : Expr) : MetaM (Array String) := do
  let hits ← IO.mkRef #[]
  e.forEach fun e => do
    if e.isAppOfArity ``Spec.Update.mk 3 && (e.getArg! 2).isAppOf ``Spec.Delta.solve then
      if let .lit (.strVal t) := e.getArg! 0 then hits.modify (·.push t)
  hits.get

/-- The specification leaves no better final value where it asks for one, or none
at all. The first premise is about cover. -/
private def alone (k : Known) (g : MVarId) (valid s : Expr) (xs : Array (Expr × List Expr)) :
    TacticM Unit := do
  let (hs,g) ← g.introN 4
  let #[cover,other,sol,out] := hs | throwError "alone"
  let some g ← simplify g cover | return
  -- What the updates fix. A computed table shows it only through the tables that its invariant reads. A table that the
  -- invariants settle also needs those that stay as they are and share a rule with it: with `total == a + b` the new total
  -- follows from `a` only if `b` is known to stay. Elsewhere these facts would make every goal about a choice larger, and a
  -- hard one can fail because of that.
  let open_ ← g.withContext do leftOpen (← instantiateMVars (← sol.getType))
  let more : List (Expr × List Expr) :=
    (k.spec.tables.filter fun t => t.keys.isEmpty && !xs.contains (toExpr t.name,[]) && k.spec.invariants.any fun i =>
      i.rule.reads t.name && (!k.computed.isEmpty || open_.any i.rule.reads)).map fun t => (toExpr t.name,[])
  let proof ← g.withContext do
    mkAppM ``Spec.solution_facts #[.fvar sol,← placeList (xs ++ more)]
  let (h,g) ← note g proof `reach
  let some g ← simplify g h | return
  -- both states satisfy the invariants
  let valid' ← g.withContext do mkAppM ``And.left #[← mkAppM ``And.right #[.fvar sol]]
  let some (g,news) ← invariants k g valid' (.fvar other) xs | return
  let some (g,olds) ← invariants k g valid s xs | return
  -- each new value has the type of its table, also where the specification does not ask for it
  let some g ← entries {k with first := false} g valid' | return
  let mut goal := g
  for ((new,old),i) in (news.zip olds).zip k.spec.invariants do
    let (some new,some old,some (T,tys,_)) := (new,old,i.rule.whole?) | continue
    let some list ← goal.withContext (do
        -- A way that touches no entry still needs to know that the sum stays, as after `if c { x(k) += n }`.
        if let some list ← keysIn (toExpr T) xs then return some list
        unless open_.any i.rule.reads do return none
        some <$> mkListLit (← mkAppM ``List #[.const ``Nat []]) [])
      | continue
    let proof ← goal.withContext do
      let nodup ← proved (← mkAppM ``List.Nodup #[list])
      let same ← withLocalDeclD `k (← mkAppM ``List #[.const ``Nat []]) fun x => do
        let no ← mkAppM ``Not #[← mkAppM ``Membership.mem #[list,x]]
        mkForallFVars #[x] (← mkArrow no
          (← mkEq (mkApp2 (.fvar other) (toExpr T) x) (mkApp2 s (toExpr T) x)))
      let sm ← mkFreshExprSyntheticOpaqueMVar same
      let (ys,sg) ← sm.mvarId!.introN 2
      if let some sg ← simplify sg ys[1]! then
        for g in ← sg.apply (.fvar out) do discharge g
      mkAppM ``Spec.Total.diff #[old,new,list,nodup,← objects goal (toExpr tys) (placesIn (toExpr T) xs),← instantiateMVars sm]
    let (h,g') ← note goal proof `moved
    let some g' ← simplify g' h [] #[.fvar out] | return
    goal := g'
  -- the same for the sums over a part of the records, at each outer key that the method names
  let mut named := false
  for ((new,old),i) in (news.zip olds).zip k.spec.invariants do
    let (some new,some old,true) := (new,old,i.rule matches .sum .. && i.rule.whole?.isNone) | continue
    for y in ← sharesAt goal i.rule xs do
      if (← undecided goal (y.inner.toArray.map (mkConst ``Unit,·))).isSome then continue
      let some proof ← observing? (goal.withContext do
          let (list,nd,real) ← y.listed goal y.inner
          let still ← y.still goal s (.fvar other) list #[.fvar out]
          let before := (← instantiateMVars (← inferType old)).getArg! 1
          let ((_,hn),(_,ha)) := (← y.total_ goal s (before.getArg! 3),← y.adds_ goal s y.inner)
          let ((_,hm),(_,hb)) := (← y.total_ goal (.fvar other),← y.adds_ goal (.fvar other) y.inner)
          mkAppM ``Spec.part_change #[← y.here goal old,← y.here goal new,list,nd,real,still,hn,hm,ha,hb]) | continue
      let (h,g') ← note goal proof `moved
      let some g' ← simplify g' h [] #[.fvar out] | return
      goal := g'
      named := true
  -- these are the first facts that name an entry which only a total reads
  if named then
    let some g ← entries {k with first := false} goal valid' | return
    goal := g
  -- a fraction that may not fall excludes some of the values
  unless k.first do
    for i in k.spec.invariants do
      let .grows x y := i.rule | continue
      let some proof ← observing? (do
          let (_,n) ← evalIn goal (toExpr x) s
          let (_,d) ← evalIn goal (toExpr y) s
          let (_,n') ← evalIn goal (toExpr x) (.fvar other)
          let (_,d') ← evalIn goal (toExpr y) (.fvar other)
          goal.withContext do
            let mem ← member k i
            mkAppM ``Spec.solution_grows #[.fvar sol,← mkEqRefl (toExpr false),toExpr i,mem,← mkEqRefl (toExpr i.rule),n,d,n',d'])
        | continue
      let (h,g') ← note goal proof `ratio
      let some g' ← simplify g' h [] #[.fvar out] | return
      goal := g'
  for g in ← compute goal [] #[.fvar out] do for g in ← pieces g do arith g

/-- The side conditions of `Spec.commit_reaches` and `Spec.solution_is`. -/
private def sides (k : Known) (gs : List MVarId) (valid s : Expr) (usl : List Expr)
    (xs : Array (Expr × List Expr)) (totals : List (Option Expr)) : TacticM Unit := do
  let named := fun (g : MVarId) => return (← g.getTag).componentsRev.headD .anonymous
  let final ← match ← gs.findM? fun g => return (← named g) == `valid with
    | some g => (·.appArg!) <$> (g.getType >>= instantiateMVars)
    | none => pure s
  let scene : Blame.Scene := {spec := k.spec, inputs := k.inputs, first := k.first, before := s, after := final}
  for g in gs do g.withContext do
    match ← named g with
    | `same => for g in ← g.applyConst ``Spec.State.puts_outside do discharge g
    | `valid =>
      let [typed,rules] ← g.applyConst ``And.intro | throwError "valid"
      let old ← if k.first then
          let zero ← mkFreshExprSyntheticOpaqueMVar (← inferType (← mkAppOptM ``Spec.State.Blank.typed
            #[none,valid,← mkAppM ``Core.Spec.tables #[← mkAppM ``Package.spec #[k.package]]])).bindingDomain!
          discharge zero.mvarId!
          mkAppM ``Spec.State.Blank.typed #[valid,← instantiateMVars zero]
        else mkAppM ``And.left #[valid]
      let gs ← applyWith typed ``Spec.typed_puts [(`old,old)]
      for g in gs do discharge g
      if let some rules ← simpGoal rules false facts_ then
        let ps ← k.paired valid s
        let goals := (← pieces rules).zip (totals ++ [none])
        let later ← k.after ((goals.map (·.1)).zip k.spec.invariants).toArray
        -- the rules about entries come first, because the others may use them
        let isLocal := fun (n : Nat) => k.spec.invariants[n]?.any k.spec.localRules.contains
        let (entries,rest) := if later.isEmpty then ([],goals.zipIdx) else goals.zipIdx.partition (isLocal ·.2)
        for ((g,t),n) in entries do
          Blame.saying scene (.kept k.spec.invariants[n]?.toList) <| keepInvariant k.spec.invariants[n]? g t ps xs
        for ((g,t),n) in rest do
          Blame.saying scene (.kept k.spec.invariants[n]?.toList) <| keepInvariant k.spec.invariants[n]? g t (later ++ ps) xs
    | `reach => if k.computed.isEmpty then discharge g else Blame.saying scene (.booked usl) <| discharge g
    | `keeps => Blame.saying scene (.kept (k.spec.invariants.filter (·.rule matches .grows ..))) <| discharge g
    | `alone =>
      let open_ := usl.filter fun u => (u.getArg! 2).isAppOf ``Spec.Delta.solve
      if open_.isEmpty then discharge g
      else Blame.saying scene (.only (open_.map fun u => (u.getArg! 0,u.getArg! 1))) <| alone k g valid s xs
    | _ => discharge g

/-- A commit ends in the tables that the code wrote. -/
private def commits (k : Known) (g : MVarId) (valid s us : Expr)
    (xs : Array (Expr × List Expr)) : TacticM Unit := do
  let some usl ← listLit? us | throwError "the updates are not a finite list"
  if usl.isEmpty && !k.first then
    -- the state after it is written as changes of the old one, or it is the old one
    let after := (← instantiateMVars (← g.getType)).appArg!.appArg!
    for g in ← g.applyConst (if after == s then ``Spec.commit_nil else ``Spec.commit_quiet) do discharge g
    return
  let some (g,totals) ← invariants k g valid s xs | return
  g.withContext do
  sides k (← applyWith g ``Spec.commit_reaches [(`xs,← placeList xs)]) valid s usl xs totals

/-- What `P.spec.owes` is, as an equation. -/
private def Known.owed (k : Known) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl (toExpr k.spec.owes))
    (← mkEq (← mkAppM ``Core.Spec.owes #[← mkAppM ``Package.spec #[k.package]]) (toExpr k.spec.owes))

/-- `Backs p s n` as a rule about the tables, if the source names an amount. -/
private def Known.covers (k : Known) (claim : Expr) : MetaM Expr := do
  mkAppOptM ``Spec.Backs.value #[none,claim.getArg! 1,claim.getArg! 2,none,none,← k.owed]

/-- The ether covers what the source says about the final tables. -/
private partial def backed (k : Known) (g : MVarId) (valid s us : Expr) (xs : Array (Expr × List Expr)) : TacticM Unit := do
  let some o := k.spec.owes | throwError "nothing is owed"
  let goal ← instantiateMVars (← g.getType)
  if (goal.getArg! 2).isAppOf ``Exec.unspent then
    for g in ← g.applyConst ``Exec.backs_unspent do
      let (h,g) ← g.intro `paid
      if let some g ← scatter g h then unless ← dead? g do backed k g valid s us xs
    return
  let some (g,_) ← invariants k g valid s xs | return
  let after := goal.getArg! 1
  g.withContext do
  let some usl ← listLit? us | throwError "the updates are not a finite list"
  let scene : Blame.Scene := {spec := k.spec, inputs := k.inputs, first := k.first, before := s, after}
  let old ← match o.due with
    | .value _ => pure none
    | .sum _ _ => if k.first then pure none else (·.find? (·.2.isAppOf ``Spec.SumAt)) <$> factsOf
  let total ← match o.due with
    | .value _ => pure none
    | .sum _ _ => if k.first then pure (some (toExpr 0)) else old.mapM fun (_,t) => return (← instantiateMVars t).getArg! 2 |>.appArg!
  Blame.saying scene (.covered o (goal.getArg! 2) total) do
  let ps ← if usl.isEmpty then pure #[] else k.paired valid s
  match o.due with
  | .value _ =>
    let [holds] ← g.apply (← mkAppM ``Iff.mpr #[← k.covers goal])
      | throwError "the ether"
    for g in ← compute holds [``Spec.Rule.Holds] do for g in ← pieces g do
      unless ← stated g do
        if let some g ← ruled g xs none [] then settle g ps xs
  | .sum tys part =>
    let some rule := k.backed? | throwError "the ether for a sum"
    let old ← if k.first then do
        let blank ← blankSum g s 0 tys.length (toExpr ([] : List Spec.Ty)) (toExpr tys) (toExpr part)
        mkAppM ``Spec.sum_at #[blank,← mkListLit (.const ``Nat []) [],mkConst ``True.intro]
      else match old with
        | some (h,_) => pure (.fvar h)
        | none => throwError "the sum that the ether covers at entry is unknown"
    shareAt rule old ps g [] xs (some (← k.owed))

/-- Two names that a fact makes equal become one. -/
private def merge? (g : MVarId) : MetaM (Option (FVarSubst × MVarId)) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_,a,b) := d.type.eq? | continue
    if a.isFVar && b.isFVar && a != b then
      for symm in [false,true] do
        if let some r ← observing? (substCore g d.fvarId (symm := symm) (clearH := true)) then return some r
  return none

/-- The reasons for which a flow can fail, as far as they do not depend on
answers. The most frequent one comes first. -/
private def whys (f : Expr) : MetaM (Array Expr) := do
  let hits ← IO.mkRef #[Expr.const ``Spec.Failure.empty []]
  f.forEach fun e => do
    if e.isAppOfArity ``Spec.Flow.fail 1 && !e.appArg!.hasLooseBVars then
      unless (← hits.get).contains e.appArg! do hits.modify (·.push e.appArg!)
  hits.get

/-- An arbitrary answer. Its values are numbers of which nothing is known. -/
private def unanswered (g : MVarId) : MetaM MVarId := do
  let (xs,g) ← g.introN 2 [`later,`answer]
  g.withContext do
  let goal ← Core.betaReduce (← instantiateMVars (← g.getType))
  let hits ← IO.mkRef (#[] : Array Expr)
  goal.forEach fun e => do
    if e.isAppOfArity ``Spec.Reply.nth 2 && !e.hasLooseBVars && e.getArg! 0 == .fvar xs[1]! then
      unless (← hits.get).contains e do hits.modify (·.push e)
  let g ← g.replaceTargetDefEq goal
  let (_,g) ← g.generalize ((← hits.get).map fun e => {expr := e, xName? := `value})
  return g

/-- The number that a choice without unknowns asks for, if its condition holds up to it or from it on. The search is
only a guess, and arithmetic has to prove the number. -/
private def computed (P : Expr) (greatest : Bool) : MetaM (Option Expr) := do
  if P.hasFVar || P.hasMVar then return none
  let holds := fun (x : Nat) => return (← whnf (← mkDecide (P.beta #[mkNatLit x]))).isConstOf ``Bool.true
  -- the condition changes at the end of the range
  let start ← holds 0
  unless start == greatest do return if start then some (mkNatLit 0) else none
  let mut hi := 1
  while (← holds hi) == start do
    if 2^256 ≤ hi then return none
    hi := 2*hi
  let mut lo := hi/2
  while lo + 1 < hi do
    let mid := (lo+hi)/2
    if (← holds mid) == start then lo := mid else hi := mid
  return mkNatLit (if greatest then lo else hi)

/-- One attempt of several, with a part of the budget. -/
private def attempt {α : Type} (x : TacticM α) (share := 8) : TacticM (Option α) := do
  let saved ← saveState
  let part := (← readThe Core.Context).maxHeartbeats / share
  let run := withTheReader Core.Context ({· with maxHeartbeats := part}) <| withCurrHeartbeats <| some <$> x
  tryCatchRuntimeEx run fun e => do
    if e.isInterrupt then throw e
    saved.restore
    return none

/-- Replaces a choice of the specification by the number that the code found. A number that some values speak
against comes last: a long search for its proof would be in vain, but facts about all numbers were tested on some of
them only, so it is not out. With `closed` the numbers that need no search, such as the root of zero, come before it.
Each has a short attempt before the first long one: the right number mostly has a short proof, and the search for the
proof of a wrong one would use up everything. With `once` no attempt is really long, and a doubtful
number has only the short one. One that hardly fits (`solutions`) has only the short one too, and none with `once`.
Returns the number too. -/
private def choose (g : MVarId) (f : Expr) (closed : Bool) (picked : Array Expr) (once := false) :
    TacticM (MVarId × Expr) := do
  let #[kind,P,next] := f.getAppArgs | throwError "choice"
  let greatest := kind.isConstOf ``Spec.Choice.greatest
  unless greatest || kind.isConstOf ``Spec.Choice.least do throwError "a unique number"
  let goalOf := fun (x : Expr) => do
    let h ← g.withContext <| mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (.const (if greatest then ``Math.IsMax else ``Math.IsMin) []) P x)
    return (h,← near h.mvarId! x)
  let doubtful := fun (x : Expr) => do
    let saved ← saveState
    let against ← stage "doubt" <| Core.Tactic.refuted? (← goalOf x).2 (limit := 3000) (exact := false)
    saved.restore
    return against
  let use := fun (x : Expr) (short : Bool) => do
    let (h,m) ← goalOf x
    arith m (once := once) (short := short)
    g.withContext do
      let goal ← instantiateMVars (← g.getType)
      let proof ← mkAppOptM (if greatest then ``Spec.choice_max else ``Spec.choice_min) #[P,next,x,← instantiateMVars h]
      return (← g.replaceTargetEq (.app goal.appFn! (next.beta #[x])) (← mkCongrArg goal.appFn! proof),x)
  let mut first := none
  let mut late := #[]
  -- no loop looks for the root of zero, but values that satisfy the facts show that it is one
  let nothing ← g.withContext do
    let at_ := fun n => (P.beta #[mkNatLit n]).headBeta
    let claims := if greatest then #[at_ 0,mkNot (at_ 1)] else #[at_ 0]
    let facts := (← factsOf).filterMap fun (_,p) => if foreign p then none else some p
    return (← stage "nothing" <| Core.Tactic.limited 20000 (Core.Tactic.always facts claims)).getD false
  let (new,known) ← solutions g P greatest picked
  let found := (if nothing then #[mkNatLit 0] else #[]) ++ new ++ (← computed P greatest).toArray
  let mut good := #[]
  for x in found.toList.eraseDups do if (← doubtful x).isSome then late := late.push x else good := good.push x
  let mut hardly := #[]
  unless once do for x in known do unless found.contains x || (← doubtful x).isSome do hardly := hardly.push x
  if hence.core.steps.get (← getOptions) then g.withContext <| say m!"candidates {good}, doubtful {late}, hardly {hardly}"
  for short in [true,false] do
    for x in if short then good ++ late ++ hardly else good do
      let saved ← saveState
      try return ← use x short
      catch e =>
        if e.isInterrupt then throw e
        unless short do first := first <|> some e
        saved.restore
  if closed then
    for x in #[mkNatLit 0,mkNatLit 1] ++ Exec.sides P do
      if (found ++ known).contains x || (← doubtful x).isSome then continue
      if let some r ← attempt (use x false) (share := 2) then return r
  for x in if once then #[] else late do
    let saved ← saveState
    try return ← use x false
    catch e =>
      if e.isInterrupt then throw e
      first := first <|> some e
      saved.restore
  if let some e := first then throw e
  throwError "no number that the code computes was recognized as this one"

/-- Refutes the assumption `none_` that the specification has no number to pick. -/
private def meets (g : MVarId) (none_ : FVarId) (P : Expr) (greatest : Bool) : TacticM Unit := do
  let first (xs : List Expr) (type : Expr → MetaM Expr) : TacticM (Expr × Expr) := do
    for x in xs do
      let goal ← g.withContext <| type x
      let found ← attempt do
        let m ← g.withContext <| mkFreshExprSyntheticOpaqueMVar goal
        arith (← (← m.mvarId!.clear none_).intros).2
        instantiateMVars m
      if let some h := found then return (x,h)
    throwError "no number is known to meet the constraint{indentExpr P}"
  let sides := (Exec.sides P).toList
  let (z,fits) ← first ([mkNatLit 0,mkNatLit 1] ++ sides ++ [mkNatLit (2^256)]) fun x => return P.beta #[x]
  let proof ← g.withContext do
    if greatest then
      let (b,top) ← first (sides ++ [mkNatLit (2^256)]) fun b =>
        withLocalDeclD `n (.const ``Nat []) fun n => do mkForallFVars #[n] (← mkArrow (P.beta #[n]) (← mkLe n b))
      mkAppM ``Math.max_meets #[.fvar none_,z,b,fits,top]
    else mkAppM ``Math.min_meets #[.fvar none_,z,fits]
  (← g.exfalso).assign proof

/-- Turns the newest fact into the goal, so that arithmetic sees what matters. With
`tested` it is the newest test of the code. -/
private def lastly (g : MVarId) (tested : Bool) : MetaM MVarId := g.withContext do
  let mut last := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← Core.Tactic.isFact d.type then
      if !tested then last := #[d]
      else if d.userName.eraseMacroScopes == `test then last := last.push d
  if h : last.size = 1 then
    let d := last[0]
    let p ← instantiateMVars d.type
    let (goal,use) ← match p.not? with
      | some q => pure (q,fun m => mkApp d.toExpr m)
      | none => pure (mkNot p,fun m => mkApp m d.toExpr)
    let m ← mkFreshExprSyntheticOpaqueMVar goal
    g.assign (use m)
    m.mvarId!.tryClear d.fvarId
  else return (← g.revert (last.map (·.fvarId)) (preserveOrder := true)).2

/-- Whether the specification has spoken about everything that the newest test of
the code depends on and that it is going to speak about. Before that the test
cannot contradict it. A number that a solver has found is such a thing while the
specification still has a choice to make and does not name it. A test that follows
from the other facts names no number. The path then contradicts itself somewhere
among these, which may be about any choice that is to come. -/
def heard (g : MVarId) : MetaM Bool := g.withContext do
  let coming ← numbers (← instantiateMVars (← g.getType))
  let mut tests := #[]
  let mut defs : Array (Expr × Array Expr) := #[]
  let mut later := #[]
  let mut cases := false
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← Core.Tactic.isFact d.type) then continue
    let t ← instantiateMVars d.type
    let xs ← numbers t
    if d.userName.eraseMacroScopes == `test then
      tests := tests ++ xs
      cases := cases || (t.find? fun e => e.isAppOf ``And || e.isAppOf ``Or || e.isAppOf ``ite).isSome
      continue
    if let some (_,a,b) := t.eq? then
      if a.isFVar && !a.occurs b then defs := defs.push (a,← numbers b)
      else if b.isFVar && !b.occurs a then defs := defs.push (b,← numbers a)
    -- linear arithmetic has tried what is said about one number, unless it has to split
    if !tests.isEmpty && (cases || xs.size > 1) then later := later ++ xs
  let goal ← instantiateMVars (← g.getType)
  let ahead ← if (goal.find? (·.isConstOf ``Spec.choice)).isNone then pure #[] else
    (fun (new,known) => (new ++ known).filter fun x => !x.occurs goal) <$> solutions g goal true
  if tests.isEmpty then return ahead.isEmpty
  let mut todo := tests.toList
  let mut done := #[]
  repeat
    let x :: rest := todo | break
    todo := rest
    if done.contains x then continue
    if ahead.contains x then return false
    done := done.push x
    match defs.find? (·.1 == x) with
    | some (_,ys) => todo := ys.toList ++ todo
    | none => if coming.contains x && !later.contains x then return false
  return true

/-- Proves that the facts exclude the newest test of the code, with a small effort. The result says how many facts
such a proof can use, and there is no attempt if these are not more than `seen`. -/
private def excluded (g : MVarId) (limit : Nat) (seen : Nat := 0) : TacticM (Bool × Nat) := do
  let saved ← saveState
  let type ← g.getType
  let part ← g.withContext do mkFreshExprSyntheticOpaqueMVar type (← g.getTag)
  let goal ← lastly (← tidy (← part.mvarId!.exfalso)) true
  let near := (← nearby goal true).getD goal
  let count := (← facts near).length
  if count ≤ seen || (← near.getType).isConstOf ``False then
    saved.restore; return (false,seen)
  if let some none ← Core.Tactic.limited limit (Core.Tactic.prove near 2 (again := false)) then
    -- the steps around it would copy the proof once for each of them
    g.withContext do g.assign (← Core.Tactic.Seal.sealed part type)
    return (true,count)
  saved.restore; return (false,count)

/-- The code has reverted at its newest test. Once the specification has passed what
this test is about, the path contradicts itself. The next attempt needs more than `seen`
facts.

This is asked after every test, so it may only cost little. A contradiction that needs more work is found
at the end of the specification or at a choice without a number. -/
private def doomed? (g : MVarId) (seen : Nat) : TacticM (Bool × Nat) := do
  let next ← g.withContext <| whnfR (← instantiateMVars (← g.getType)).appArg!
  if next.isAppOf ``Spec.Flow.fail then return (false,seen)
  -- the test may be about the number that comes next, and the search for a contradiction is long without it
  if next.isAppOfArity ``Spec.named 3 && !Spec.brief (next.getArg! 1) then return (false,seen)
  unless ← heard g do return (false,seen)
  let (closed,count) ← excluded g 6000 seen
  -- a few facts more would hardly change this
  return (closed,if closed || count = seen then count else count + count/8)

/-- What a term is computed from in the end, through the definitions of its unknowns. -/
private partial def sources (defs : Core.Tactic.VarMap Expr) (e : Expr) :
    StateM (Core.Tactic.VarMap (Array Expr)) (Array Expr) := do
  let mut out := #[]
  for x in unknowns e do
    let own ← match x with
      | .fvar v => match (← get).get? v, defs.get? v with
        | some known, _ => pure known
        | none, some t => do
          -- a definition that leads back to itself ends here
          modify (·.insert v #[x])
          let own ← sources defs t
          modify (·.insert v own)
          pure own
        | none, none => pure #[x]
      | _ => pure #[x]
    for y in own do unless out.contains y do out := out.push y
  return out

/-- A value `x` of the specification, defined by `h`, gets the name of the number that the code has computed for it.
From then on nothing has to find out again that they are the same. The number depends on all that the value depends
on. Of several the one that depends on the least comes first, and of equals the last. -/
private def twin (g : MVarId) (x h : FVarId) : TacticM MVarId := g.withContext do
  let some (_,_,t) := (← instantiateMVars (← h.getType)).eq? | return g
  unless Core.Tactic.laborious t do return g
  stage "twin" do
  let all := (← factsOf).filter fun (f,p) => f != h && !foreign p
  let defs := (namesOf all).foldl (init := ({} : Core.Tactic.VarMap Expr)) fun m (a,t,_) =>
    match a with | .fvar v => m.insertIfNew v t | _ => m
  -- A law or an equation about a number without a definition ties it to what else stands there.
  let mut known := {}
  for (_,p) in all do
    unless p.isAppOf ``Exec.Law.holds || (p.eq?.any fun (_,a,_) => !a.isFVar) do continue
    let vs := (unknowns p).filterMap (·.fvarId?)
    let places ← vs.mapM fun v => return (v,(← v.getDecl).index)
    let free := (places.filter fun (v,_) => !defs.contains v).qsort (·.2 > ·.2)
    for (v,_) in free.extract 0 2 do
      unless known.contains v do
        let others := (unknowns p).filter fun e => e.fvarId?.all fun u => !(free.extract 0 2).any (·.1 == u)
        let (own,known') := (sources defs (mkAppN (mkConst ``True) others)).run known
        known := known'.insert v own
  let mut words := #[]
  let (own,known') := (sources defs t).run known
  known := known'
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == x || !d.type.isConstOf ``Nat || t.containsFVar d.fvarId then continue
    let (behind,known') := (sources defs d.toExpr).run known
    known := known'
    if own.all behind.contains then words := words.push (d.toExpr,behind.size,words.size)
  if words.isEmpty then return ← joined g all t
  let some (same,values,positive) ← Core.Tactic.limited 40000 (Core.Tactic.twins (all.map (·.2)) t (words.map (·.1)))
    | return g
  let ranked := (words.filter (same.contains ·.1)).qsort fun (_,n,i) (_,m,j) => n < m || n == m && j < i
  if hence.core.steps.get (← getOptions) then
    say m!"    {ranked.map (·.1)} of {words.size} numbers for {values} values{if positive then "" else ", all zero"}: {← brief t}"
  for (w,_) in ranked.extract 0 (if positive then 2 else 1) do
    let saved ← saveState
    let same ← mkFreshExprSyntheticOpaqueMVar (← mkEq t w)
    if ← tryCatchRuntimeEx (do arith same.mvarId! (brief := true); return true)
        fun e => do if e.isInterrupt then throw e else return false then
      let (eq,g) ← note g (← mkEqTrans (.fvar h) (← instantiateMVars same)) `twin
      let (moved,g) ← substCore g eq (symm := false) (clearH := true)
      -- `cut` finds the number by this name
      let g ← g.rename (moved.get h).fvarId! `twin
      -- values that are all zero support any guess
      return ← if positive then limit g (moved.apply w) (moved.apply t) else return g
    saved.restore
  joined g all t
where
  /-- A quotient that the code has in several words, `u + v*2^256 = T/D`, is no single number of it. The quotient of
  the specification is compared with the whole one, and then the value is the sum of the words. -/
  joined (g : MVarId) (all : Array (FVarId × Expr)) (t : Expr) : TacticM MVarId := do
    unless (t.find? (·.isAppOfArity ``HDiv.hDiv 6)).isSome do return g
    let sums := all.filterMap fun (f,p) => do
      let (ty,a,b) ← p.eq?
      guard (ty.isConstOf ``Nat)
      let words := fun (e : Expr) => (Core.Tactic.bin? e ``HAdd.hAdd).isSome && !Core.Tactic.laborious e
      let quotient := fun (e : Expr) => e.isAppOfArity ``HDiv.hDiv 6
      if words a && quotient b then some (a,b,mkFVar f,false) else
      if words b && quotient a then some (b,a,mkFVar f,true) else none
    if sums.isEmpty then return g
    let some (same,values,positive) ← Core.Tactic.limited 40000 (Core.Tactic.twins (all.map (·.2)) t (sums.map (·.2.1)))
      | return g
    let found := sums.filter (same.contains ·.2.1)
    if hence.core.steps.get (← getOptions) then
      say m!"    {found.size} of {sums.size} sums of words for {values} values{if positive then "" else ", all zero"}: {← brief t}"
    for (_,q,f,symm) in found.extract 0 (if positive then 2 else 1) do
      let saved ← saveState
      let equal := fun (a b : Expr) => do
        if a == b then return some (← mkEqRefl a)
        let same ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
        let saved ← saveState
        if ← tryCatchRuntimeEx (do arith same.mvarId! (brief := true) (once := true); return true)
            fun e => do if e.isInterrupt then throw e else return false then return some (← instantiateMVars same)
        saved.restore
        return none
      -- The two divisors are often the same number in two forms. That is a question without a quotient.
      let parts : TacticM (Option Expr) := do
        let (some (a,b),some (c,d)) := (Core.Tactic.bin? t ``HDiv.hDiv,Core.Tactic.bin? q ``HDiv.hDiv) | return none
        unless ← Core.Tactic.always (all.map (·.2)) #[Lean.mkNatEq a c,Lean.mkNatEq b d] do return none
        let some upper ← equal a c | return none
        let some lower ← equal b d | return none
        return some (← mkCongr (← mkCongrArg t.appFn!.appFn! upper) lower)
      if let some same ← (do if let some e ← parts then return some e else equal t q) then
        let whole ← mkEqTrans same (← if symm then pure f else mkEqSymm f)
        let (eq,g) ← note g (← mkEqTrans (.fvar h) whole) `twin
        return (← substCore g eq (symm := false) (clearH := true)).2
      saved.restore
    return g
  /-- A bound that follows from the definition of `w`, as a fact of its own: `cut` leaves the definition out. A test
  of the path that limits the number is enough. -/
  limit (g : MVarId) (w t : Expr) : TacticM MVarId := g.withContext do
    let tested := fun (p : Expr) => [``LE.le,``LT.lt].any fun f =>
      (Core.Tactic.rel? p f).any fun (a,b) => a == w && b.nat?.isNone
    if (← factsOf).any fun (_,p) => tested p then return g
    let goal := fun (n : Nat) => mkFreshExprSyntheticOpaqueMVar (Lean.mkNatLE w (mkNatLit n))
    let some small ← nearby (← goal 0).mvarId! false | return g
    let facts ← small.withContext do
      return (← factsOf).filterMap fun (f,p) => if foreign p then none else some (p,.fvar f)
    let some found ← Core.Tactic.limited 20000 (small.withContext <| Core.Tactic.limits facts (unknowns t)) | return g
    -- a guess that some values speak against would only cost a search
    let known := (← factsOf).filterMap fun (_,p) => if foreign p then none else some p
    let some found ← Core.Tactic.limited 20000 <| found.filterM fun n => Core.Tactic.always known #[Lean.mkNatLE w (mkNatLit n)]
      | return g
    for n in found.extract 0 2 do
      let saved ← saveState
      let bound ← goal n
      if ← tryCatchRuntimeEx (do arith bound.mvarId! (brief := true) (short := true); return true)
          fun e => do if e.isInterrupt then throw e else return false then
        return (← note g (← instantiateMVars bound) `limit).2
      saved.restore
    return g

/-- A value of the specification can be a choice, such as a cap `if K < y then K else y`, and the path of the code may
have decided its condition by a computation of its own. Then the condition becomes a fact. Otherwise nothing sees that
a formula with the value equals what the code computes on this path. The value keeps its form, since the code may have
the same choice in a word.

Only a condition about a computed number is tried. What the path knows about an entry of a table or an argument itself is
a fact already, and the sampled values often lie on one side of a condition that nothing decides. -/
private def decided (g : MVarId) (h : FVarId) : TacticM MVarId := g.withContext do
  let some (_,_,v) := (← instantiateMVars (← h.getType)).eq? | return g
  unless v.isAppOfArity ``ite 5 do return g
  let c := v.getArg! 1
  unless ← Core.Tactic.isFact c do return g
  let facts := (← factsOf).filter fun (f,p) => f != h && !foreign p
  let own := unknowns c
  unless (namesOf facts).any fun (a,t,_) => own.contains a && Core.Tactic.laborious t do return g
  let known := facts.map (·.2)
  if known.any fun p => p == c || p.not? == some c || c.not? == some p then return g
  stage "decided" do
  for claim in [c,mkNot c] do
    let some true ← Core.Tactic.limited 20000 (Core.Tactic.always known #[claim]) | continue
    let saved ← saveState
    let holds ← mkFreshExprSyntheticOpaqueMVar claim
    if ← tryCatchRuntimeEx (do arith holds.mvarId! (brief := true) (once := true); return true)
        fun e => do if e.isInterrupt then throw e else return false then
      return (← note g (← instantiateMVars holds) `decided).2
    saved.restore
    return g
  return g

/-- Two fixed answers that differ. -/
private partial def clash (gs : List MVarId) : TacticM Bool := gs.anyM fun g => do
  differ (← instantiateMVars (← g.getType))
where
  differ (t : Expr) : TacticM Bool := do
    if t.isAppOfArity ``And 2 then return (← differ t.appFn!.appArg!) || (← differ t.appArg!)
    if t.isConstOf ``False then return true
    let some (_,a,b) := t.eq? | return false
    if t.hasFVar || a == b then return false
    let saved ← saveState
    let equal ← try pure (← script (← mkFreshExprMVar t).mvarId! `(tactic| native_decide)).isEmpty catch _ => pure false
    saved.restore
    return !equal

/-- Replaces one side of the equation `h` by the other one everywhere. A computed side, such as the word
that the code has for the next free index, gets a name first. -/
private def identified (g : MVarId) (h : FVarId) : MetaM (Option (FVarSubst × MVarId)) := do
  let gone := fun (g : MVarId) (h : FVarId) (keep : FVarSubst) => do
    for symm in [false,true] do
      if let some out ← observing? (substCore g h (symm := symm) (clearH := true) (fvarSubst := keep)) then return some out
    return none
  if let some out ← gone g h {} then return some out
  let some (_,a,b) := (← g.withContext do instantiateMVars (← h.getType)).eq? | return none
  -- a sum that wraps around says less than one that does not
  let order := if b.isAppOf ``HMod.hMod && !a.isAppOf ``HMod.hMod then [(b,a),(a,b)] else [(a,b),(b,a)]
  for (e,other) in order do
    if e.occurs other || e.nat?.isSome then continue
    let hyps ← g.withContext do
      let mut out := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          if e.occurs (← instantiateMVars d.type) then
            if ← Core.Tactic.isFact d.type then out := out.push d.fvarId
      return out
    let some (keep,_,g') ← observing? (g.withContext <| g.generalizeHyp #[{expr := e, xName? := `key}] hyps) | continue
    if let some out ← gone g' (keep.get h).fvarId! keep then return some out
  return none

/-- The value of an expression in the state `u` after the writes `ps`. No table in it has keys. Without `u` all
tables were empty. -/
private def valued (u : Option Expr) (ps : List Expr) : Spec.Expr → MetaM Expr
  | .lit n => return mkNatLit n
  | .read T [] => match ps.find? fun p => p.getArg! 2 == toExpr T with
    | some p => return (p.getArg! 3).getArg! 3
    | none => match u with
      | some u => return mkApp2 u (toExpr T) (← natList [])
      | none => return mkNatLit 0
  | .op o x y => do
    let (a,b) := (← valued u ps x,← valued u ps y)
    match o with
    | .add => mkAdd a b
    | .sub => mkSub a b
    | .mul => mkMul a b
    | .div => mkAppM ``HDiv.hDiv #[a,b]
    | .mod => mkAppM ``HMod.hMod #[a,b]
    | _ => throwError "a computed table has no value"
  | _ => throwError "a computed table has no value"

/-- The type of an entry of a table with its value. -/
private def entry_ : MetaM Expr := do
  mkAppM ``Prod #[.const ``String [],← mkAppM ``Prod #[← mkAppM ``List #[.const ``Nat []],.const ``Nat []]]

/-- The sum of the table `T` after the writes `ps`, the newest first: the old sum, which is `total`, and the new entries
without the old ones. -/
private def newSum (u : Option Expr) (T : String) (total : Spec.Expr) (ps : List Expr) : MetaM Expr := do
  let old ← match u with
    | some _ => valued u [] total
    | none => pure (mkNatLit 0)
  let plus (x y : Expr) : MetaM Expr := do
    if x == mkNatLit 0 then return y else if y == mkNatLit 0 then return x else mkAdd x y
  let rec go : List Expr → MetaM (Expr × Expr)
    | [] => return (old,mkNatLit 0)
    | p :: ps => do
      let (new,gone) ← go ps
      let before ← match u, ps with
        | none, [] => pure (mkNatLit 0)
        | some u, [] => pure (mkApp2 u (toExpr T) ((p.getArg! 3).getArg! 2))
        | _, _ => do
          -- the empty state by its definition, so that an entry which nobody wrote reduces to 0
          let empty := (← getConstInfo ``Spec.State.empty).value!
          let s ← mkAppM ``Spec.State.puts #[u.getD empty,← mkListLit (← entry_) ps]
          pure (mkApp2 s (toExpr T) ((p.getArg! 3).getArg! 2))
      return (← plus new ((p.getArg! 3).getArg! 3),← plus gone before)
  let (new,gone) ← go (ps.filter fun p => p.getArg! 2 == toExpr T)
  if gone == mkNatLit 0 then return new else mkSub new gone

/-- The entries that the writes `ps` to the state `u` change in tables without cells. A table keeps its value if the
writes do not touch what it depends on. In the empty state before a creation the invariants need not hold, so there
the value is new in any case. -/
private def besides (k : Known) (u : Expr) (ps : List Expr) : MetaM (List Expr) := do
  let u := if k.first || u.hasLooseBVars then none else some u
  k.computed.filterMapM fun (t,e,sum) => do
    unless k.first || ps.any fun p => match p.getArg! 2 with | .lit (.strVal T) => e.reads T | _ => false do return none
    let ps ← match sum with
      | none => pure ps
      | some (T,total) => pure ((← mkAppM ``Prod.mk #[toExpr T,← mkAppM ``Prod.mk #[← natList [],← newSum u T total ps]]) :: ps)
    return some (← mkAppM ``Prod.mk #[toExpr t,← mkAppM ``Prod.mk #[← natList [],← valued u ps e]])

/-- The writes that a claim about the final tables speaks about, as entries of tables. -/
private partial def tablesOf_ (k : Known) (claim : Expr) : MetaM Expr := do
  if let .lam x ty body i := claim then
    -- a source that says something about its ether adds a second half
    if let some (tables,_) := body.and? then
      return ← tablesOf_ k (if tables.isAppOf ``Eq then .lam x ty tables i else tables.appFn!)
    return body.appArg!.appArg!
  unless claim.isAppOfArity ``Exec.Fills 3 do throwError "a claim about the final tables{indentExpr claim}"
  let some ps ← listLit? claim.appArg! | throwError "the writes are not a finite list{indentExpr claim}"
  let ps ← ps.mapM fun p => do
    let part := (p.getArg! 2).getArg! 3
    let write := p.getArg! 3
    let entry ← if part.isAppOfArity ``Piece.lane 2 then
        mkAppM ``Prod.mk #[← natList [part.getArg! 0],write.getArg! 3]
      else pure write
    mkAppM ``Prod.mk #[(p.getArg! 2).getArg! 2,entry]
  mkListLit (← entry_) ((← besides k (claim.getArg! 1) ps) ++ ps)

/-- The final tables are those that the code wrote. A string is one value of the specification and several
words of the code, so it is taken from the updates and compared word by word. -/
private def reached (k : Known) (g : MVarId) (us ps : Expr) (xs : Array (Expr × List Expr)) : TacticM Unit := g.withContext do
  let some places := k.texts | g.refl
  let some usl ← listLit? us | throwError "the updates are not a finite list"
  let some psl ← listLit? ps | throwError "the writes are not a finite list"
  let text := fun (t : Expr) => match t with
    | .lit (.strVal t) => k.parts.any fun (u,p) => u == t && p != .whole && !p.isLane
    | _ => false
  let ty ← mkAppM ``Prod #[.const ``String [],← mkAppM ``Prod #[← mkAppM ``List #[.const ``Nat []],.const ``Nat []]]
  let strings ← (usl.filter fun u => text (u.getArg! 0)).mapM fun u => do
    unless (u.getArg! 2).isAppOfArity ``Spec.Delta.set 1 do throwError "a string is only assigned"
    mkAppM ``Prod.mk #[u.getArg! 0,← mkAppM ``Prod.mk #[u.getArg! 1,(u.getArg! 2).appArg!]]
  let qs ← mkListLit ty (psl.filter (fun p => !text (p.getArg! 2)) ++ strings)
  -- the words of long strings: those that the code writes, and all of each string that the specification assigns
  let mut ls : Array (Expr × List Expr) := #[]
  let mut others : Array (Expr × List Expr) := #[]
  let goal ← whnfR (← instantiateMVars (← g.getType))
  unless goal.isAppOfArity ``Exec.Fills 4 do throwError "the final tables{indentExpr goal}"
  let some full ← listLit? (← instantiateMVars (goal.getArg! 2)) | throwError "the writes of the code are not a finite list"
  for p in full do
    unless p.isAppOfArity ``Prod.mk 4 && (p.getArg! 2).isAppOfArity ``Prod.mk 4 && (p.getArg! 3).isAppOfArity ``Prod.mk 4 do
      throwError "a write of the code{indentExpr p}"
    let at_ := p.getArg! 2
    let some keys ← listLit? ((p.getArg! 3).getArg! 2) | throwError "the keys of a write are not a finite list"
    if (at_.getArg! 3).isConstOf ``Piece.long then ls := ls.push (at_.getArg! 2,keys)
    else others := others.push (at_.getArg! 2,keys)
  -- a word of a long string is no cell of its table
  for u in usl do
    let some keys ← listLit? (u.getArg! 1) | throwError "the keys of an update are not a finite list"
    others := others.push (u.getArg! 0,keys)
  let words := ls
  let xs := xs.filter fun (t,ks) => !(words.any fun (t',ks') => t == t' && ks == ks') ||
    others.any fun (t',ks') => t == t' && ks == ks'
  for u in usl do
    let .lit (.strVal t) := u.getArg! 0 | continue
    for (name,_,n) in k.behind do
      if name == t then
        if n > 1024 then throwError "the long string {t} has room for {n} words behind the hash; its place needs a size"
        let some keys ← listLit? (u.getArg! 1) | throwError "the keys of a string are not a finite list"
        for j in [0:n] do ls := ls.push (u.getArg! 0,keys ++ [mkNatLit j])
  let [home,homes,cover,longs,short,fixed,words,each,lanes,each_long] ← applyWith g ``Exec.fills_of
      [(`qs,qs),(`xs,← placeList xs),(`ls,← placeList ls),(`ys,toExpr k.parts),(`zs,toExpr places)]
    | throwError "the final tables"
  home.refl
  homes.refl
  for g in ← compute cover [``Piece.plain,``Piece.isLane] do discharge g
  longs.refl
  short.refl
  fixed.refl
  let counted ← k.behind.mapM fun (_,p,n) => g.withContext do
    mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) (← mkEq (← mkAppM ``Package.behind #[k.package,toExpr p]) (mkNatLit n))
  for g in ← compute words [``Nat.forall_lt_succ_right,``Nat.not_lt_zero] counted.toArray do discharge g
  let mut rules : Array (Expr × Expr) := #[]
  let mut known : Array Expr := #[]
  for (h,t) in ← factsOf do
    if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``Piece.of && !turnsRound rules (t.getArg! 1) (t.getArg! 2) then
      rules := rules.push (t.getArg! 1,t.getArg! 2)
      known := known.push (.fvar h)
  -- A no-op path can leave a whole cell or the secondary word of a compact field untouched.
  for g in ← compute each [``Piece.plain,``Piece.isLane,``Exec.putWords,``Exec.spread,``Piece.at_whole,``Piece.keys_whole,
      ``Piece.at_compact,``Piece.keys_compact,``Piece.at_limbLow,``Piece.at_limbHigh,``Piece.at_spill,``Piece.keys_limbLow,``Piece.keys_limbHigh,``Piece.keys_spill] known do
    for g in ← pieces g do same g
  for g in ← compute lanes [``Piece.isLane,``Exec.putWords,``Exec.spread,``Piece.at_lane,``Piece.keys_lane] known do
    for g in ← pieces g do same g
  for g in ← compute each_long [``Exec.putWords,``Exec.spread,``Piece.at_long,``Piece.keys_long,``List.dropLast_singleton,
      ``List.dropLast_cons_cons,``List.getLast?_singleton,``List.getLast?_cons_cons,``Option.getD_some] known do
    -- the specification has the choice between a short and a long string on the left
    for g in ← pieces g do
      let some (_,a,b) := (← instantiateMVars (← g.getType)).eq? | same g
      if a.isAppOfArity ``ite 5 && !b.isAppOfArity ``ite 5 then same (← g.applySymm) else same g

/-- What the end of a path owes for its tables. -/
private def closing (k : Known) (g : MVarId) (valid s us ps : Expr) (xs : Array (Expr × List Expr)) : TacticM Unit := do
  if k.spec.owes.isNone then return ← reached k g us ps xs
  let [tables,ether] ← (← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta).applyConst ``And.intro
    | throwError "the final tables"
  reached k tables us ps xs
  backed k ether valid s us xs

/-- Replaces what these equations have on their left everywhere. -/
private def rewriting (g : MVarId) (proofs : Array Expr) (more : List Name := []) (procs : List Name := []) :
    MetaM (Option MVarId) := g.withContext do
  if proofs.isEmpty then return some g
  let mut thms : SimpTheorems := {}
  for h in proofs, i in [0:proofs.size] do thms ← thms.add (.other (.num `string i)) #[] h
  for n in more do thms ← thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false}) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let hyps := (← factsOf).filterMap fun (h,_) => if proofs.contains (.fvar h) then none else some h
  let own ← procs.foldlM (fun s n => s.add n true) ({} : Simprocs)
  return (← Lean.Meta.simpGoal g ctx (simprocs := #[← Core.Tactic.simprocs,own]) (fvarIdsToSimp := hyps)).1.map (·.2)

theorem choice_le {c : Prop} [Decidable c] {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : (if c then a else b) ≤ n := by
  split <;> assumption

/-- A bound on a length, also if the string is a choice, or a name for one. Then both texts need the bound. -/
private partial def bounded (g : MVarId) (depth : Nat := 8) : MetaM Bool := do
  if ← linear g then return true
  let depth+1 := depth | return false
  let g ← pieced g
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``LE.le 4 do return false
  let a := t.getArg! 2
  if a.isAppOfArity ``ite 5 then return ← (← g.applyConst ``choice_le).allM (bounded · depth)
  for (h,t) in ← factsOf do
    let some (_,x,v) := t.eq? | continue
    if x == a && v.isAppOfArity ``ite 5 then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[v,(← g.getType').getArg! 3])
      g.assign (← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[.fvar h],m])
      return ← bounded m.mvarId! depth
  return ← linear g

/-- An equation between strings becomes one between their lengths and words. The words that the code computes
from the input get the form that the string has. `none` if the goal has no such equation. -/
private def compared (k : Known) (g : MVarId) (f : Expr) : TacticM (Option (Option MVarId)) := g.withContext do
  let some _ := k.texts | return none
  let facts ← factsOf
  let known := fun (e : Expr) => facts.any fun (_,t) => (t.find? fun x => x.isAppOfArity ``Piece.of 2 && x.appArg! == e).isSome
  let stored := fun (e : Expr) => e.getAppNumArgs == 2 && e.getAppFn.isFVar && match e.getArg! 0 with
    | .lit (.strVal t) => k.parts.any fun (u,p) => u == t && p != .whole && !p.isLane
    | _ => false
  let hits ← IO.mkRef (#[] : Array (Expr × Expr))
  f.forEach fun e => do
    if e.isAppOfArity ``Eq 3 && !e.hasLooseBVars then
      let (a,b) := (e.getArg! 1,e.getArg! 2)
      if known a || known b || stored a || stored b then
        unless (← hits.get).contains (a,b) do hits.modify (·.push (a,b))
  if (← hits.get).isEmpty then return none
  let most := (k.parts.map fun (_,p) => match p with | .word i => i+1 | _ => 0) ++
    k.inputs.map fun a => match a.ty with | .text n => (n+31)/32 | _ => 0
  let most := most.foldl max 1
  let mut proofs := #[]
  for (a,b) in ← hits.get do
    for n in [1:most+1] do
      let bound := fun (e : Expr) => do
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[mkApp2 (.const ``Piece.of []) (.const ``Piece.length []) e,mkNatLit (32*n)])
        if let some g ← Hence.Core.Verify.simpGoal m.mvarId! false [] then unless ← bounded g do return none
        return some (← instantiateMVars m)
      let some x ← bound a | continue
      let some y ← bound b | continue
      proofs := proofs.push (← mkAppM ``Piece.equal_iff #[mkNatLit n,x,y])
      break
  if proofs.isEmpty then return none
  -- the same word, cleared behind the end of the string in two ways
  let cleared ← IO.mkRef (#[] : Array Expr)
  for t in facts.map (·.2) ++ #[← instantiateMVars (← g.getType)] do t.forEach fun e => do
    if e.isAppOfArity ``Piece.trimmed 2 && !e.hasLooseBVars then unless (← cleared.get).contains e do cleared.modify (·.push e)
  let forms := facts.filterMap fun (_,t) => t.eq?.bind fun (_,a,b) => if a.isAppOf ``Piece.of && b.isAppOf ``Piece.trimmed then some b else none
  for e in ← cleared.get do
    let some form := forms.find? (·.appArg! == e.appArg!) | continue
    if e == form then continue
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq e form)
    if (← observing? (same m.mvarId!)).isSome then proofs := proofs.push (← instantiateMVars m)
  -- the length and the words of a fixed text are numbers
  return some (← rewriting g proofs [``Piece.alike] [``Spec.piece_known])

/-- A key that the code selects without a jump is a word such as `a ^^^ w`, where `w` holds the test. Once the test is
decided, the key is the number that it selects, everywhere. `none` if nothing of this is known. -/
private def selected (g : MVarId) (e : Expr) : MetaM (Option (FVarSubst × MVarId)) := g.withContext do
  let own := unknowns e
  let tests := (← factsOf).filterMap fun (h,t) => t.eq?.bind fun (_,w,v) =>
    if w.isFVar && own.contains w && !w.occurs v && (v.find? (·.isAppOfArity ``ite 5)).isSome then some (.fvar h) else none
  if e.isFVar || tests.isEmpty then return none
  let mut proofs := tests ++ (← keyFacts g)
  for _ in [0:4] do
    let some (v,proof) ← observing? (simpTerm e false [``Nat.mul_zero,``Nat.zero_mul,``Nat.mul_one,``Nat.one_mul,``Nat.zero_mod,
      ``Nat.xor_zero,``Nat.zero_xor,``Nat.xor_self,``Core.Tactic.xor_back,``Core.Tactic.xor_back',``Core.Tactic.xor_forth,
      ``Core.Tactic.xor_forth'] proofs) | return none
    if v.getAppFn.isFVar || v.nat?.isSome then
      let (h,g) ← note g proof `key
      let hyps := (← g.withContext factsOf).filterMap fun (h,t) => if e.occurs t then some h else none
      let (keep,_,g) ← g.withContext <| g.generalizeHyp #[{expr := e, xName? := `key}] hyps
      return some (← substCore g (keep.get h).fvarId! (symm := false) (clearH := true) (fvarSubst := keep))
    let some wrap := v.find? fun x => x.isAppOfArity ``HMod.hMod 6 && !x.hasLooseBVars | return none
    let small ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[wrap.getArg! 4,wrap.getArg! 5])
    unless ← linear small.mvarId! do return none
    proofs := proofs.push (← mkAppM ``Nat.mod_eq_of_lt #[← instantiateMVars small])
  return none

/-- Whether the function `rest` uses its argument as a key of a table, in a read `s "T" [k]` or in a write. The
arguments of an event and of an error follow a name too, but they are no keys. -/
private def keyOf (rest : Expr) : MetaM Bool := lambdaBoundedTelescope rest 1 fun xs body => do
  let some x := xs[0]? | return false
  return (body.find? fun e => (e.getAppNumArgs == 2 && e.getAppFn.isFVar || e.isAppOfArity ``Spec.Update.mk 2) &&
    ((e.appArg!.listLit?).any fun (_,ks) => ks.contains x)).isSome

/-- The places of the state `s` that the facts and the goal mention, and those
that the method is about to change. -/
def mentioned (g : MVarId) (s : FVarId) : MetaM (Array (Expr × List Expr)) := g.withContext do
  let hits ← IO.mkRef (#[] : Array (Expr × List Expr))
  let place := fun (table keys : Expr) => do
    if let some ks ← listLit? keys then
      unless (← hits.get).contains (table,ks) do hits.modify (·.push (table,ks))
  let visit := fun (e : Expr) => e.forEach fun e => do
    if e.hasLooseBVars then return
    if e.getAppNumArgs == 2 && e.getAppFn == .fvar s then place (e.getArg! 0) (e.getArg! 1)
    else if e.isAppOfArity ``Spec.Update.mk 3 then place (e.getArg! 0) (e.getArg! 1)
  for d in ← getLCtx do
    unless d.isImplementationDetail do visit (← instantiateMVars d.type)
  visit (← instantiateMVars (← g.getType))
  hits.get

/-- No call comes here, and the invariants say so once it is known which of the places in the context are one. The code of
others tests sums that an invariant bounds, and it can do so before it looks for a reason of the specification. -/
private partial def unreached (k : Known) (g : MVarId) (valid s : FVarId) (splits : Nat := 3) : TacticM Unit := do
  let xs ← mentioned g s
  let some (a,b) ← undecided g xs
    | let some (g,_) ← invariants k g (.fvar valid) (.fvar s) xs | return
      arith (← lastly g true)
  if splits == 0 then throwError "too many keys that may be one"
  let (yes,no) ← g.byCases (← g.withContext <| mkEq a b)
  unless ← dead? no.mvarId do unreached k no.mvarId valid s (splits-1)
  unless ← dead? yes.mvarId do
    let some (σ,y) ← identified yes.mvarId yes.fvarId | throwError "cannot identify the keys {a} and {b}"
    unreached k y (σ.get valid).fvarId! (σ.get s).fvarId! (splits-1)

/-- A key and another key or a variable that a fact makes equal become one, such as `src &&& (2^160 - 1)` and the sender, or
`from / 3` and the word that the code has for it. The updates `xs` are computed with one name for each place. No fact is
needed for `n % 8` of the source and `n &&& 7` of the code. -/
private def alike? (g : MVarId) (s : FVarId) (xs : Array (Expr × List Expr)) : MetaM (Option (FVarSubst × MVarId)) :=
  g.withContext do
  let own := xs.flatMap (·.2.toArray)
  let equal := (← factsOf).filterMap fun (h,t) => t.eq?.bind fun (_,a,b) =>
    if a != b && a.nat?.isNone && b.nat?.isNone && (own.contains a || own.contains b) then some (h,a,b) else none
  let rests := own.any fun a => a.isAppOfArity ``HMod.hMod 6 || a.isAppOfArity ``HAnd.hAnd 6
  if equal.isEmpty && !rests then return none
  let keys := own ++ (← mentioned g s).flatMap (·.2.toArray)
  for a in keys do
    unless a.isAppOfArity ``HMod.hMod 6 do continue
    let (x,some n) := (a.getArg! 4,(a.getArg! 5).nat?) | continue
    unless n == 2^n.log2 do continue
    let some b := keys.find? fun b => b.isAppOfArity ``HAnd.hAnd 6 && b.getArg! 4 == x && (b.getArg! 5).nat? == some (n-1) | continue
    let same ← mkEqSymm (← mkExpectedTypeHint (mkApp2 (.const ``Nat.and_two_pow_sub_one_eq_mod []) x (mkNatLit n.log2)) (← mkEq b a))
    let (h,g) ← note g same `same
    return ← identified g h
  for (h,a,b) in equal do
    if (a.isFVar || keys.contains a) && (b.isFVar || keys.contains b) then
      if let some r ← identified g h then return some r
  return none

/-- The code has looked for the contract that the flow `f` calls next. Its address is `t`, and a fact of the path says that
there is no code. -/
private def absent? (at_ : MVarId) (k : Known) : TacticM Bool := at_.withContext do
  let g ← at_.replaceTargetDefEq (← unfoldDefinition (← instantiateMVars (← at_.getType)))
  let [looks,none_] ← g.applyConst ``And.intro | return false
  looks.refl
  let saved ← saveState
  for (h,t) in ← factsOf do
    unless t.isAppOf ``Exec.Val.Nobody do continue
    try
      for g in ← applyWith none_ ``Exec.absent_same [(`none_,.fvar h)] do
        if (← g.getTag).componentsRev.headD .anonymous == `here then g.refl
        else for g in ← compute g (k.method :: wire) do same g
      return true
    catch e =>
      saved.restore
      trace[Hence.core.goal] "somebody else is absent{indentD e.toMessageData}"
  return false

/-- Follows the flow of the specification along one path of the code. -/
partial def follow (k : Known) (g : MVarId) (valid s : FVarId) (seen : Nat := 0) (tested := false) :
    TacticM Unit := do
  -- the code went on in the cases `Ended` and `Offered`, and has failed in the others
  let (f,head) ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    return (← whnfR t.appArg!,t.getAppFn.constName!)
  let offered := head == ``Exec.Offered
  let ended := head == ``Exec.Ended || offered
  let fated := head == ``Exec.Fated
  trace[Hence.core.goal] "flow{indentExpr f}"
  if hence.core.steps.get (← getOptions) then g.withContext do
    let beats := ((← IO.getNumHeartbeats) - (← readThe Core.Context).initHeartbeats) / 1000
    say m!"{(← IO.monoMsNow) % 1000000} ms, {beats} beats: follow {f.getAppFn}{if f.isAppOf ``ite then indentExpr (f.getArg! 1) else ""}"
  if let some g ← compared k g f then
    let some g := g | return
    return ← follow k g valid s seen tested
  if f.isAppOf ``ite && (f.getArg! 1).isAppOf ``Exec.Agreed then
    let [asks,rest] ← g.applyConst (head ++ `agreed)
      | throwError "agreed"
    for g in ← compute asks (k.method :: wire) do same g
    follow k rest valid s seen tested
  else if f.isAppOfArity ``Exec.heeding 3 then
    let [g] ← g.applyConst (if ended then ``Exec.Ended.heeding else ``Exec.Failed.heeding) | throwError "heeding"
    let (h,g) ← g.intro `told
    for g in ← alike g (← k.learn g h) do follow k g valid s seen
  else if f.isAppOf ``ite then
    let mut branches := #[]
    for g in ← g.applyConst (head ++ `ite) do
      let (h,g) ← g.intro1
      -- Before a constructor every field is zero, so a condition that reads one is decided or says something about the inputs.
      let empty ← g.withContext do
        return k.first && (← instantiateMVars (← h.getType)).containsFVar s && (← isBlank (.fvar valid))
      if let some g ← if empty then simplify g h else scatter g h then branches := branches.push g
    for g in ← stage "alive" <| alive branches (f.getArg! 1) tested do
      let (closed,seen) ← if ended then pure (false,seen) else stage "doomed" <| doomed? g seen
      unless closed do follow k g valid s seen (tested := true)
  else if f.isAppOfArity ``Spec.named 3 then
    let (v,rest) := (f.getArg! 1,f.getArg! 2)
    if Spec.brief v then
      follow k (← g.replaceTargetDefEq (.app (← g.getType).appFn! (rest.beta #[v]))) valid s seen tested
    else if ← pure (v.isAppOfArity ``ite 5) <&&> g.withContext (keyOf rest) then
      -- An entry has one key. With a choice as its key, its slot and the facts about it would be choices as well.
      let r ← g.withContext do mkCongrArg (← g.getType).appFn! (← mkAppM ``Spec.named_ite #[v.getArg! 1,v.getArg! 3,v.getArg! 4,rest])
      let to := (← g.withContext <| inferType r).appArg!
      follow k (← g.replaceTargetEq to r) valid s seen tested
    else
      let [g] ← g.applyConst (head ++ `named)
        | throwError "named"
      let (#[x,h],g) ← g.introN 2 [`value,`is] | throwError "named"
      follow k (← twin (← decided g h) x h) valid s seen tested
  else if ended && f.isAppOf (if offered then ``Spec.settle else ``Spec.opened) then
    -- one side makes the call and the other does not
    arith (← lastly (← g.exfalso) false)
  else if f.isAppOfArity ``Spec.settle 3 || f.isAppOfArity ``Spec.opened 4 then
    let us := (← g.withContext <| instantiateMVars f.appArg!).appArg!
    let ps ← g.withContext do
      if ended then return ← tablesOf_ k (← instantiateMVars (← g.getType)).appFn!.appArg!
      mkListLit (← mkAppM ``Prod #[.const ``String [],← mkAppM ``Prod
        #[← mkAppM ``List #[.const ``Nat []],.const ``Nat []]]) []
    let xs ← g.withContext <| placesOf us ps
    let one ← merge? g
    if let some (σ,g) ← if one.isSome then pure one else alike? g s xs then
      follow k g (σ.get valid).fvarId! (σ.get s).fvarId! seen
    else if let some (a,b) ← undecided g xs then
      for e in [a,b] do if let some (σ,g) ← selected g e then
        return ← follow k g (σ.get valid).fvarId! (σ.get s).fvarId! seen
      -- two keys may name one place
      let (yes,no) ← g.byCases (← g.withContext <| mkEq a b)
      -- a case that is proved does not shorten the search for the next one
      let spent ← IO.getNumHeartbeats
      unless ← dead? no.mvarId do follow k no.mvarId valid s seen
      setBack spent
      let y := yes.mvarId
      unless ← dead? y do
        let some (σ,y) ← identified y yes.fvarId | throwError "cannot identify the keys {a} and {b}"
        follow k y (σ.get valid).fvarId! (σ.get s).fvarId! seen
    else if offered then
      let q ← g.withContext <| instantiateMVars f.appFn!.appFn!.appArg!
      let rule := if !q.isAppOf ``Spec.Request.send then ``Exec.Offered.opened
        else if q.appArg!.isAppOf ``Option.none then ``Exec.Offered.opened_send else ``Exec.Offered.opened_capped
      let state :: old :: asks :: final :: most ← g.applyConst rule | throwError "opened"
      old.assign (.fvar valid)
      if rule == ``Exec.Offered.opened_capped then if let le :: _ := most then discharge le
      closing k final (.fvar valid) (.fvar s) us ps xs
      for g in ← compute asks (k.method :: wire) do same g
      commits k state (.fvar valid) (.fvar s) us xs
    else if ended then
      let state :: values :: events :: final :: _ ← g.applyConst ``Exec.Ended.settle | throwError "settle"
      closing k final (.fvar valid) (.fvar s) us ps xs
      for g in ← compute values (k.method :: wire) do same g
      for g in ← compute events ([``Abi.log,``Abi.entries] ++ wire) do same g
      commits k state (.fvar valid) (.fvar s) us xs
    else
      if !fated && (← deserted k g valid s f xs) then return
      let before ← saveState
      let [state,empty] ← g.applyConst (head ++ if f.isAppOf ``Spec.settle then `settle else `opened)
        | throwError "settle"
      if fated then empty.refl else
        let gs ← compute empty
        if ← clash gs then
          -- A commit that fails has no data. The code has some, so no call comes here, such as one that makes a balance
          -- overflow. By now it is known which of the touched places are one, so the sums say something about all of them.
          let saved ← saveState
          before.restore
          let never := do
            let some (g,_) ← invariants k (← g.exfalso) (.fvar valid) (.fvar s) xs | return
            arith (← lastly g true)
          if (← observing? never).isSome then return
          saved.restore
        for g in gs do for g in ← pieces g do arith g
      let open_ := ((← state.withContext <| listLit? us).getD []).any fun u => (u.getArg! 2).isAppOf ``Spec.Delta.solve
      let gs ← applyWith state (if open_ then ``Spec.commit_unsolved else ``Spec.commit_fails)
        [(`xs,← state.withContext <| placeList xs)]
      for g in gs do
        if (← g.getTag).componentsRev.headD .anonymous == `alone then alone k g (.fvar valid) (.fvar s) xs
        else discharge g
  else if f.isAppOf ``Spec.Flow.call && !ended then
    if fated then
      let [all] ← g.applyConst ``Exec.Fated.later | throwError "later"
      return ← follow k (← unanswered all) valid s seen
    if ← deserted k g valid s f #[] then return
    -- the code gives up before a call that cannot change the reason
    let saved ← saveState
    let mut first := none
    for why in ← g.withContext <| whys f do
      try
        let [is,all] ← applyWith g ``Exec.Failed.later [(`why,why)] | throwError "later"
        let gs ← compute is failure
        if ← clash gs then
          let next ← saveState
          saved.restore
          if (← observing? do arith (← lastly (← g.exfalso) true)).isSome then return
          saved.restore
          if (← observing? do unreached k (← g.exfalso) valid s).isSome then return
          next.restore
        for g in gs do same g
        return ← follow k (← unanswered all) valid s seen
      catch e =>
        first := first <|> some e
        saved.restore
    if let some e := first then
      throwError "the code gives up before a call, and it is not proved that its answer makes no difference{indentD e.toMessageData}"
  else if f.isAppOf ``Spec.Flow.fail && fated then
    let [is] ← g.applyConst ``Exec.Fated.fail | throwError "fail"
    same is
  else if f.isAppOf ``Spec.Flow.fail && !ended then
    let before ← saveState
    let [is] ← g.applyConst ``Exec.Failed.fail | throwError "fail"
    let gs ← compute is failure
    if ← clash gs then
      -- with another reason than the code the specification does not come here
      let saved ← saveState
      before.restore
      if (← observing? do arith (← lastly (← g.exfalso) false)).isSome then return
      before.restore
      if (← observing? do unreached k (← g.exfalso) valid s).isSome then return
      saved.restore
    for g in gs do same g
  else if f.isAppOfArity ``Spec.choice 3 then
    let saved ← saveState
    let kind := f.getArg! 0
    let greatest := kind.isConstOf ``Spec.Choice.greatest
    let reverts := !ended && !fated && (greatest || kind.isConstOf ``Spec.Choice.least)
    -- Where the code has failed, it may not have come to this number at all. So one attempt has to do before the
    -- question whether the path contradicts itself.
    let found ← try pure (Except.ok (← stage "choose" <| choose g f (!reverts) k.picked (once := reverts)))
      catch e => pure (Except.error e)
    match found with
    | .ok (next,x) => follow {k with picked := k.picked.push x} next valid s seen
    | .error e =>
      saved.restore
      unless reverts do
        g.withContext <| throwError "it is not proved that the code finds the number{indentExpr f.appFn!}{indentD e.toMessageData}"
      -- the code reverts first: either no call comes here, or every number leads to this failure
      let some_ ← g.withContext <| observing? do arith (← lastly (← g.exfalso) true)
      if some_.isSome then return
      if let some (next,x) ← observing? (stage "choose" <| choose g f false k.picked) then
        return ← follow {k with picked := k.picked.push x} next valid s seen
      let [no,all] ← g.applyConst (if greatest then ``Exec.Failed.greatest else ``Exec.Failed.least)
        | throwError "choice"
      let (none_,no) ← no.intro `none_
      -- without a number the specification fails with empty data
      let blank ← no.withContext do
        let exit ← whnfR (← instantiateMVars ((← no.getType).getArg! 2))
        return exit.isAppOfArity ``World.Exit.reverted 1 && (← whnfR exit.appArg!).isAppOf ``List.nil
      if blank then follow k (← no.clear none_) valid s seen
      else meets no none_ (f.getArg! 1) greatest
      let (_,all) ← all.introN 2 [`number,`picked]
      follow k all valid s seen
  else
    let context ← g.getDecl
    let g ← g.exfalso
    -- the condition decided last is the one that the code must have tested, and
    -- the newest test of the code is the one that failed
    let goal ← lastly g !ended
    tryCatchRuntimeEx (arith goal) fun e => do
      unless f.isAppOf ``Spec.Flow.fail || f.isAppOf ``Spec.Flow.done do
        withLCtx context.lctx context.localInstances do
          throwError "no normal form of the specification was found here:{indentExpr f}{indentD e.toMessageData}"
      let verb := if ended then "accepts" else "rejects"
      throwError "the code {verb} the request on this path, and it is not proved that the specification does so too{indentD e.toMessageData}"
where
  /-- The code gives up because nobody is at the address that the flow calls next. Then the flow has to fail with the same
  reason when this call fails without data. -/
  deserted (k : Known) (g : MVarId) (valid s : FVarId) (f : Expr) (xs : Array (Expr × List Expr)) : TacticM Bool := do
    let open_ := f.isAppOfArity ``Spec.opened 4
    unless open_ || f.isAppOfArity ``Spec.Flow.call 3 do return false
    let (q,rest) := if open_ then (f.getArg! 1,f.getArg! 2) else (f.getArg! 0,f.getArg! 2)
    unless q.isAppOfArity ``Spec.Request.call 5 do return false
    unless (← g.withContext factsOf).any (·.2.isAppOf ``Exec.Val.Nobody) do return false
    let answers := [``Spec.Reply.Fails,``Spec.Reply.Ok,``Spec.Reply.said,``Spec.Reply.nth]
    let saved ← saveState
    let nobody ← mkAppM ``Spec.Reply.failed #[← mkListLit (.const ``UInt8 []) []]
    let reasons ← g.withContext <| withLocalDeclD `later (.const ``Spec.State []) fun u => do
      let (r,_) ← simpTerm (rest.beta #[u,nobody]) true answers
      if r.isAppOfArity ``Spec.Flow.fail 1 && !r.containsFVar u.fvarId! then return #[r.appArg!]
      return (← whys r).filter fun e => !e.containsFVar u.fvarId!
    let state? ← if !open_ then pure none else some <$> g.withContext do
      let us := (← instantiateMVars f.appArg!).appArg!
      let new ← xs.toList.mapM fun (t,ks) => do
        let ks ← natList ks
        let (v,_) ← simpTerm (← mkAppM ``Spec.result #[← mkAppM ``Spec.deltas #[us,t,ks],mkApp2 (.fvar s) t ks]) true lists (← keyFacts g)
        mkAppM ``Prod.mk #[t,← mkAppM ``Prod.mk #[ks,v]]
      let ty ← mkAppM ``Prod #[.const ``String [],← mkAppM ``Prod #[← mkAppM ``List #[.const ``Nat []],.const ``Nat []]]
      if new.isEmpty then return (us,.fvar s)
      return (us,← mkAppM ``Spec.State.puts #[.fvar s,← mkListLit ty new])
    for why in reasons do
      let found ← try
        let gs ← match state? with
          | none => applyWith g ``Exec.Failed.deserted [(`why,why)]
          | some (_,u) => applyWith g ``Exec.Failed.deserted_open [(`why,why),(`u,u)]
        for g in gs do
          match (← g.getTag).componentsRev.headD .anonymous with
          | `at_ => unless ← absent? g k do throwError "somebody is there"
          | `state => commits k g (.fvar valid) (.fvar s) state?.get!.1 xs
          | `same => for g in ← compute g failure do same g
          | _ =>
            let (_,g) ← g.intro `later
            for g in ← compute g answers do follow k g valid s
        pure true
      catch e =>
        saved.restore
        trace[Hence.core.goal] "nobody is there, but with the reason {why}{indentD e.toMessageData}"
        pure false
      if found then return true
    return false
  failure : List Name := [``Option.getD_some,``Option.getD_none,``Option.map_some,``Option.map_none] ++ wire

/-- The call whose return data `e` reads. -/
private partial def answerOf (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``Exec.Val.reply,#[_,i]) => i.nat?
  | (``List.drop,#[_,_,b]) | (``EVM.read,#[_,b]) | (``List.length,#[_,b]) => answerOf b
  | _ => none

/-- A place in the input as a sum of unknowns and a number, without the reductions of the machine. -/
private partial def summed (e : Expr) : Array Expr × Nat :=
  if let some n := e.nat? then (#[],n) else
  match e.getAppFnArgs with
  | (``HAdd.hAdd,#[_,_,_,_,a,b]) => let (xs,n) := summed a; let (ys,m) := summed b; (xs ++ ys,n+m)
  | (``HMod.hMod,#[_,_,_,_,a,m]) => if m.nat?.isSome then summed a else (#[e],0)
  | _ => (#[e],0)

/-- Places in the input that the input itself names get one normal form, if the sums do not wrap around. -/
private partial def offsets (g : MVarId) (rounds : Nat := 4) : MetaM MVarId := g.withContext do
  let hits ← IO.mkRef (#[] : Array Expr)
  let visit := fun (e : Expr) => e.forEach fun e => do
    if !e.hasLooseBVars && e.isAppOfArity ``List.drop 3 && (e.getArg! 1).nat?.isNone then
      unless (← hits.get).contains (e.getArg! 1) do hits.modify (·.push (e.getArg! 1))
  visit (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    unless d.isImplementationDetail do visit (← instantiateMVars d.type)
  let mut thms : SimpTheorems := {}
  for e in ← hits.get, i in [0:(← hits.get).size] do
    let (xs,n) := summed e
    let e' ← xs.foldrM (fun x r => mkAppM ``HAdd.hAdd #[x,r]) (mkNatLit n)
    if e == e' then continue
    -- only the bounds of the unknowns matter, and as numbers they are cheap to compare
    let bounds := (← factsOf).filter fun (_,t) => t.isAppOfArity ``LT.lt 4 && xs.contains (t.getArg! 2) && (t.getArg! 3).nat?.isSome
    let claim ← bounds.foldrM (fun (_,t) r => mkArrow t r) (← mkEq e e')
    let claim ← withLocalDeclsD (xs.mapIdx fun i _ => (Name.mkSimple s!"x_{i}",fun _ => pure (.const ``Nat []))) fun ys =>
      mkForallFVars ys (claim.replace fun x => (xs.idxOf? x).map (ys[·]!))
    let m ← mkFreshExprMVarAt {} {} claim
    let (_,h) ← m.mvarId!.intros
    if ← linear h then
      thms ← thms.add (.other (.num `place i)) #[] (mkAppN (← instantiateMVars m) (xs ++ bounds.map (Expr.fvar ·.1)))
  if thms.lemmaNames.isEmpty || rounds == 0 then return g
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false}) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let hyps := (← factsOf).filterMap fun (h,t) => if (t.find? (·.isAppOf ``List.drop)).isSome then some h else none
  match (← Lean.Meta.simpGoal g ctx (fvarIdsToSimp := hyps)).1 with
  -- a sum inside of another one changes first, and then the outer one has a new form
  | some (_,g) => offsets g (rounds-1)
  | none => throwError "the places of the strings"

/-- Strings among the arguments get names. The prover knows their length and their words. The words are left out if
nothing but the length matters here, since a long string has hundreds of them, and each is one more unknown. -/
private def strings (k : Known) (g : MVarId) : MetaM MVarId := do
  if k.texts.isNone then return g
  let found ← g.withContext do
    let hits ← IO.mkRef (#[] : Array Expr)
    let visit := fun (e : Expr) => e.forEach fun e => do
      if !e.hasLooseBVars && e.isAppOfArity ``Abi.textAt 2 then
        unless (← hits.get).contains e do hits.modify (·.push e)
    visit (← instantiateMVars (← g.getType))
    for (_,t) in ← factsOf do visit t
    hits.get
  let mut places : Array (Nat × String × Nat) := #[]
  let mut offset := k.start
  for a in Spec.flat k.inputs do
    if let .text most := a.ty then places := places.push (offset,a.name,most)
    offset := offset + 32*Abi.Wire.words a.wire
  let mut g := g
  for e in found do
    let (args,o) := (e.getArg! 0,e.getArg! 1)
    let at_ := match (o.getArg! 1).getAppFnArgs with
      | (``List.drop,#[_,n,_]) => n.nat?.getD 0
      | _ => 0
    let some (_,name,most) := places.find? (·.1 == at_) | throwError "a string that is no argument{indentExpr e}"
    let new ← g.withContext do
      let some inside := (← factsOf).find? fun (_,t) =>
          t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Abi.inside 2 && (t.getArg! 1).getArg! 0 == args && (t.getArg! 1).getArg! 1 == o
        | throwError "a string that may lie outside of the input{indentExpr e}"
      let h := Expr.fvar inside.1
      let length ← mkAppM ``Piece.of #[.const ``Piece.length [],e]
      let read := fun (t : Expr) => e.occurs (t.replace fun x => if x == length then some (mkNatLit 0) else none)
      let whole := read (← instantiateMVars (← g.getType)) || (← factsOf).any fun (_,t) => read t
      let words ← if !whole then pure [] else
        (List.range ((most+31)/32)).mapM fun i => mkAppM ``Piece.word_textAt #[args,o,mkNatLit i]
      return [← mkAppM ``Abi.inside_iff #[h],← mkAppM ``Piece.length_textAt #[h]] ++ words
    for proof in new do
      let (h,g') ← note g proof `piece
      let some (h,g') ← simpFact g' h true [``List.drop_drop,``List.length_drop] | throwError "the words of a string"
      let some g' ← scatter g' h `piece | throwError "the words of a string"
      g := g'
    let hyps ← g.withContext do
      return (← factsOf).filterMap fun (h,t) => if e.occurs t then some h else none
    let (_,_,g') ← g.withContext <| g.generalizeHyp #[{expr := e, xName? := Name.mkSimple name}] hyps
    g := g'
  return g

/-- Writes each number of a finite type in one way. The type of an address has the bound `2^160` in one
place and its value in another, and two names for one address would hide that they are equal. The
simplifier evaluates the bound, so the value stays. -/
private def oneSpelling (g : MVarId) (atoms : Array Expr) : MetaM (MVarId × Array Expr) := g.withContext do
  let mut kept : Array Expr := #[]
  let mut again : Array (Expr × Expr) := #[]
  for e in atoms do
    let mut d := e
    if e.isAppOfArity ``Fin.val 2 then
      if let some n ← evalNat (e.getArg! 0) then d := mkApp2 e.getAppFn (toExpr n) e.appArg!
    if d != e then again := again.push (e,d)
    unless kept.contains d do kept := kept.push d
  if again.isEmpty then return (g,kept)
  let write := fun (e : Expr) => e.replace fun x => (again.find? (·.1 == x)).map (·.2)
  let mut g := g
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let old ← instantiateMVars d.type
      let new := write old
      if new != old then g ← g.replaceLocalDeclDefEq d.fvarId new
  let old ← instantiateMVars (← g.getType)
  let new := write old
  return (← if new == old then pure g else g.replaceTargetDefEq new,kept)

/-- The method speaks of the balance. The code also compares the balance when it sends ether, and there
what was paid is one more unknown that only makes the search longer. -/
private def Known.funds (k : Known) : MetaM Bool := do
  if k.spec.owes.isSome then return true
  let some c := (← getEnv).find? k.method | return false
  return c.value?.any (·.getUsedConstants.contains ``Spec.Ambient.balance)

/-- Something is computed with the length of the calldata. Otherwise it is only compared with the length of the arguments. -/
private def measured (e : Expr) : Bool :=
  let size (e : Expr) := e.isAppOf ``List.length && e.appArg!.isAppOfArity ``World.Frame.data 1
  (e.find? fun e => [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,``HMod.hMod,``HAnd.hAnd].any fun op =>
    (bin? e op).any fun (a,b) => (a.find? size).isSome || (b.find? size).isSome).isSome

/-- The method can fail with the bytes of another contract. -/
private def Known.passes (k : Known) : MetaM Bool := do
  let some c := (← getEnv).find? k.method | return false
  return c.value?.any (·.getUsedConstants.contains ``Spec.Reason.passed)

/-- Gives the arguments and the environment names of their own, with bounds. With `passes` the length of an answer
stays known behind its name. -/
def nameAtoms (inputs : List Spec.Slot) (start : Nat) (g : MVarId) (wf σ : FVarId) (funds := false) (texts := false)
    (shared := false) (passes := false) : MetaM MVarId := do
  let mut g ← if texts then offsets (← joined g) else pure g
  -- the name of a length does not say whose code it is
  for (h,t) in ← g.withContext factsOf do
    let some (_,a,b) := t.eq? | continue
    if a.isAppOfArity ``Exec.Val.codeSize 3 && b.nat? == some 0 then
      (_,g) ← note g (← g.withContext <| mkExpectedTypeHint (.fvar h) (mkAppN (.const ``Exec.Val.Nobody []) a.getAppArgs)) `nobody
  let found ← g.withContext do
    let hits ← IO.mkRef (#[] : Array Expr)
    let visit := fun (e : Expr) => e.forEach fun e => do
      if !e.hasLooseBVars && e.containsFVar σ then
        if e.isAppOfArity ``EVM.read 2 || (e.isAppOfArity ``Exec.Val.var 2 && e.getArg! 0 == .fvar σ) ||
            e.isAppOf ``Fin.val || e.isAppOf ``World.Frame.value || e.isAppOf ``List.length ||
            e.isAppOfArity ``Exec.Val.balance 2 || e.isAppOfArity ``Exec.Val.codeSize 3 || shared && stored e then
          unless (← hits.get).contains e do hits.modify (·.push e)
    visit (← instantiateMVars (← g.getType))
    for d in ← getLCtx do
      unless d.isImplementationDetail do visit (← instantiateMVars d.type)
    hits.get
  let (g',found) ← oneSpelling g found
  g := g'
  let mut places : Array (Nat × String) := #[]
  let mut offset := start
  for a in Spec.flat inputs do
    places := places.push (offset,a.name)
    offset := offset + 32*Abi.Wire.words a.wire
  -- what lies at a place that the input names has to get its name before this place, and a code before its address
  let (deep,flat) := found.partition fun e => e.isAppOf ``Exec.Val.codeSize || (e.find? fun e => e.isAppOfArity ``List.drop 3 && (e.getArg! 1).nat?.isNone).isSome
  let found := deep ++ flat
  -- bytes past the end of the calldata are zero
  for e in found do
    if e.isAppOfArity ``EVM.read 2 then
      if (e.getArg! 1).isAppOf ``List.drop || (e.getArg! 0).nat? != some 32 || (answerOf e).isSome then continue
      let (_,g') ← note g (← g.withContext <| mkAppM ``Exec.selector_short #[e.getArg! 1]) `short
      g := g'
  -- what was paid is in the balance at entry
  if funds && found.any (·.isAppOf ``World.Frame.value) &&
      found.any (fun e => e.isAppOfArity ``Exec.Val.balance 2 && (e.getArg! 1).nat? == some 0) then
    let (h,g') ← note g (← g.withContext <| mkAppM ``Exec.Val.WF.paid #[.fvar wf]) `paid
    if let some (_,g') ← simpFact g' h false [] then g := g'
  -- the bound of a length that no operation uses would only be one more fact
  let sized ← g.withContext do
    if texts || measured (← instantiateMVars (← g.getType)) then return true
    (← getLCtx).anyM fun d => return !d.isImplementationDetail && measured (← instantiateMVars d.type)
  if passes then
    for e in found do
      if let (``List.length,#[_,r]) := e.getAppFnArgs then
        if let (``Exec.Val.reply,#[v,i]) := r.getAppFnArgs then
          (_,g) ← note g (← g.withContext <| mkAppM ``Exec.reply_long #[v,i]) `long
  let mut names : Array (Expr × Name) := #[]
  for e in found do
    let (proof?,name) ← g.withContext do
      if e.isAppOfArity ``EVM.read 2 then
        let off := match (e.getArg! 1).getAppFnArgs with
          | (``List.drop,#[_,n,_]) => (summed n).2
          | _ => 0
        let name := if (e.getArg! 1).isAppOfArity ``List.drop 3 && ((e.getArg! 1).getArg! 1).nat?.isNone then Name.mkSimple s!"input_at_{off}" else
          match answerOf e, places.find? (·.1 == off) with
          | some i,_ => Name.mkSimple s!"answer_{i}_{off}"
          | _,some (_,n) => Name.mkSimple n
          | _,none => if off == 0 then `selector else Name.mkSimple s!"input_{off}"
        return (some (← mkAppM ``EVM.read_lt #[e.getArg! 0,e.getArg! 1]),name)
      else if e.isAppOfArity ``Exec.Val.var 2 then
        return (some (← mkAppM ``Exec.Val.WF.var #[.fvar wf,e.getArg! 1]),
          Name.mkSimple s!"word_{(e.getArg! 1).nat?.getD 0}")
      else if stored e then
        return (some (← mkAppM ``Exec.W.den_lt #[.fvar wf,e.appArg!]),`slot)
      else if e.isAppOf ``Fin.val then
        let a := e.getAppArgs.back!
        let name := match a.getAppFn with
          | .const n _ => Name.mkSimple n.getString!
          | _ => `word
        return (some (← mkAppM ``Fin.isLt #[a]),name)
      else if e.isAppOf ``World.Frame.value then
        return (some (← mkAppM ``Exec.Val.WF.value #[.fvar wf]),`callvalue)
      else if e.isAppOfArity ``Exec.Val.balance 2 then
        -- another one after each call
        let name := match (e.getArg! 1).nat? with
          | some 0 | none => `balance
          | some i => Name.mkSimple s!"balance_{i}"
        return (some (← mkAppM ``Exec.Val.WF.rich #[.fvar wf,e.getArg! 1]),name)
      else if e.isAppOf ``Exec.Val.codeSize then
        return (some (← mkAppM ``Exec.codeSize_lt #[e.getArg! 0,e.getArg! 1,e.appArg!]),`code_size)
      else if let (true,some ``Exec.Buf.data) := (sized,buffer e.appArg!) then
        -- code computes with this length: the ends of strings, or what follows the selector
        return (some (← mkExpectedTypeHint (← mkAppM ``Exec.Val.WF.short #[.fvar wf])
          (← mkLt e (← mkAppM ``HPow.hPow #[mkNatLit 2,mkNatLit 64]))),`size)
      else if let (true,(``Exec.Val.reply,#[_,i])) := (texts,e.appArg!.getAppFnArgs) then
        return (some (← mkExpectedTypeHint (← mkAppM ``Exec.Val.WF.heard #[.fvar wf,i])
          (← mkLt e (← mkAppM ``HPow.hPow #[mkNatLit 2,mkNatLit 64]))),Name.mkSimple s!"size_{i.nat?.getD 0}")
      else if let (true,some b) := (texts,buffer e.appArg!) then
        return (some (← mkExpectedTypeHint (← mkAppM ``Exec.Val.WF.size #[.fvar wf,.const b []])
          (← mkLt e (.const ``EVM.modulus []))),`size)
      else return (none,match answerOf e with | some i => Name.mkSimple s!"size_{i}" | none => `size)
    names := names.push (e,name)
    if let some proof := proof? then
      let (h,g') ← note g proof `bound
      if let some (_,g') ← simpFact g' h false [] then g := g'
  -- a word from storage comes after the keys of its entry
  let (words,others) := names.partition fun (e,_) => e.isAppOfArity ``Exec.Val.var 2
  let words := words.qsort fun a b => (a.1.appArg!.nat?.getD 0) < (b.1.appArg!.nat?.getD 0)
  let named ← observing? do
    let some g ← Core.Tactic.nameAll g (others ++ words) | throwError "facts that depend on each other"
    return g
  if let some all := named then g := all
  for (e,name) in if named.isSome then #[] else others ++ words do
    let hyps ← g.withContext do
      let mut out := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          if e.occurs (← instantiateMVars d.type) then
            if ← Core.Tactic.isFact d.type then out := out.push d.fvarId
      return out
    let (_,_,g') ← g.withContext <| g.generalizeHyp #[{expr := e, xName? := name}] hyps
    g := g'
  -- a word that only repeats another number, such as one from the storage, needs no name of its own
  repeat
    let some (h,symm) ← g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let some (_,.fvar a,.fvar b) := (← instantiateMVars d.type).eq? | continue
          if a == b then continue
          for (x,symm) in [(b,true),(a,false)] do
            if (← x.getUserName).eraseMacroScopes.toString.startsWith "word_" then return some (d.fvarId,symm)
        return none
      | break
    let some (_,g') ← observing? (substCore g h (symm := symm) (clearH := true)) | break
    g := g'
  -- a word that is a key of a table is written as the entry that it repeats, since the specification has it so
  repeat
    let some (h,symm) ← g.withContext <| keyed g | break
    let some (_,g') ← observing? (substCore g h (symm := symm) (clearH := true)) | break
    g := g'
  return g
where
  /-- An entry of a table. -/
  entry (e : Expr) : MetaM Bool := do
    unless e.getAppNumArgs == 2 && e.getAppFn.isFVar do return false
    -- the tables after a call have the unfolded type
    let .forallE _ name rest _ ← whnf (← inferType e.getAppFn) | return false
    return name.isConstOf ``String && rest.isArrow && rest.bindingBody!.isConstOf ``Nat
  /-- An equation between an entry of a table and a word that is a key of another entry or of a write. -/
  keyed (g : MVarId) : MetaM (Option (FVarId × Bool)) := do
    let keys ← IO.mkRef (#[] : Array Expr)
    let visit := fun (e : Expr) => e.forEach fun e => do
      let list ← if e.hasLooseBVars then pure none
        else if ← entry e then pure (some e.appArg!)
        else if e.isAppOfArity ``Prod.mk 4 && e.appArg!.isAppOfArity ``Prod.mk 4 && ((e.getArg! 0).find? (·.isConstOf ``String)).isSome then
          pure (some (e.appArg!.getArg! 2))
        else pure none
      if let some list := list then
        for k in ((← listLit? list).getD []) do
          if k.isFVar then keys.modify (·.push k)
    visit (← instantiateMVars (← g.getType))
    let facts ← factsOf
    for (_,t) in facts do visit t
    let keys ← keys.get
    for (h,t) in facts do
      let some (_,a,b) := t.eq? | continue
      if keys.contains a && !a.occurs b then if ← entry b then return some (h,false)
      if keys.contains b && !b.occurs a then if ← entry a then return some (h,true)
    return none
  /-- A read of the storage of which no table is known. In a function that is proved for any arguments
  the tests and the statement both speak about it. -/
  stored (e : Expr) : Bool := e.isAppOfArity ``Exec.W.den 3 &&
    (e.appArg!.isAppOfArity ``Exec.W.sel 2 || e.appArg!.isAppOfArity ``Exec.W.tsel 2)
  /-- Several tests joined into one word: what is known about the word says something about each test. -/
  joined (g : MVarId) : MetaM MVarId := do
    let found ← g.withContext do
      let facts ← factsOf
      let mut out := #[]
      for (h,t) in facts do
        let some (_,x,e) := t.eq? | continue
        unless x.isAppOf ``Exec.Val.var && e.isAppOf ``HOr.hOr do continue
        let zero ← mkEq x (mkNatLit 0)
        for (h',t') in facts do
          if t' == zero then out := out.push (← mkEqTrans (← mkEqSymm (.fvar h)) (.fvar h'))
          else if t' == mkNot zero then
            out := out.push (← mkAppM ``Exec.joined_not #[.fvar h,.fvar h'])
      return out
    let mut g := g
    for proof in found do
      let saved ← saveState
      let (h,g') ← note g proof `joined
      if let some (h,g') ← simpFact g' h false facts_ then
        if let some g' ← scatter g' h `joined then
          g := g'
          continue
      -- the tests contradict each other, and the caller finds this fact
      saved.restore
      let no ← g.withContext <| mkFreshExprSyntheticOpaqueMVar (.const ``False [])
      let (h,g') ← note no.mvarId! proof `joined
      if let some (h,g') ← simpFact g' h false facts_ then discard <| scatter g' h
      g := (← note g (← instantiateMVars no) `joined).2
    return g
  buffer (e : Expr) : Option Name :=
    if e.isAppOfArity ``World.Frame.data 1 then some ``Exec.Buf.data
    else if e.isAppOfArity ``Exec.Val.buf 2 && e.appArg!.isConstOf ``Exec.Buf.code then some ``Exec.Buf.code else none

private theorem escaped {x m : Nat} (h : (if x < m then x else m) = m) : ¬x < m := by
  intro a
  exact (Nat.ne_of_lt a) ((ite_eq_left a).symm.trans h)

private theorem uncapped_word {x m : Nat} (h : ¬(if x < m then x else m) = m) : x < m := by
  exact Classical.byContradiction fun a => h (ite_eq_right a)

/-- Resolve a capped word once, before copying the decoder into arithmetic and loop facts. -/
private def uncap (g : MVarId) (reads : Array Expr) : MetaM (Option (MVarId × Array Expr)) := g.withContext do
  let mut tests := #[]
  let mut touched := #[]
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    let some (_,a,b) := (t.not?.getD t).eq? | continue
    for (val,cap,rev) in [(a,b,false),(b,a,true)] do
      unless val.isAppOfArity ``ite 5 && val.appArg! == cap do continue
      let c := val.getArg! 1
      unless c.isAppOfArity ``LT.lt 4 && (c.getArg! 0).isConstOf ``Nat && c.appArg! == cap && c.getArg! 2 == val.getArg! 3 do continue
      let no := t.not?.isSome
      let mut h := d.toExpr
      if rev then h ← mkAppM (if no then ``Ne.symm else ``Eq.symm) #[h]
      tests := tests.push (← mkAppM (if no then ``uncapped_word else ``escaped) #[h])
      touched := touched.push c
  if tests.isEmpty then return some (g,#[])
  let mut goal := g
  let mut known := #[]
  for proof in tests do
    let (h,next) ← note goal proof `bound
    known := known.push (.fvar h)
    goal := next
  for d in ← getLCtx do
    if reads.any (·.containsFVar d.fvarId) then continue
    unless (d.type.find? fun e => e.isAppOfArity ``ite 5 && touched.contains (e.getArg! 1)).isSome do continue
    let some (_,next) ← simpFact goal d.fvarId false [``if_true,``if_false] known | return none
    goal := next
  return some (goal,known)

/-- Splits what is known at the end of a path into facts about words. -/
private def prepareWords (k : Known) (g : MVarId) (path : FVarId) (more : Array Expr := #[]) :
    MetaM (Option (MVarId × Array Expr)) := do
  let reads ← g.withContext do
    let mut out := more
    for d in ← getLCtx do
      if d.type.isAppOfArity ``Eq 3 && (d.type.getArg! 1).isAppOfArity ``Exec.W.den 3 then
        out := out.push d.toExpr
      -- slots of different entries differ, which decides a read after a write
      if let some (_,a,b) := d.type.not?.bind (·.eq?) then
        if [a,b].any fun e => (e.find? (·.isAppOfArity ``Exec.W.den 3)).isSome then out := out.push d.toExpr
      -- nobody knows whether these slots differ, but then the same holds for their keys
      if let some (a,_) := d.type.iff? then
        if (a.find? (·.isAppOfArity ``Exec.W.den 3)).isSome then out := out.push d.toExpr
    return out
  let some (path,g) ← simpFact g path false
    ([``Exec.Sym.holds,k.leaf,``Exec.Fact.holds] ++ facts_ ++ laws_) reads | return none
  -- the newest test comes first and keeps a name of its own
  let t ← g.withContext do instantiateMVars (← path.getType)
  let g ← if t.isAppOfArity ``And 2 then do
      let (rest,g) ← note g (← g.withContext <| mkAppM ``And.right #[.fvar path]) `h
      let (newest,g) ← note g (← g.withContext <| mkAppM ``And.left #[.fvar path]) `test
      let some g ← scatter (← g.tryClear path) rest | return none
      let some g ← scatter g newest `test | return none
      pure g
    else do
      let (newest,g) ← note g (.fvar path) `test
      let some g ← scatter (← g.tryClear path) newest `test | return none
      pure g
  let some g ← alternatives g | return none
  let some (g,tests) ← uncap g reads | return none
  return some (g,reads ++ tests)

/-- Two entries with several keys have one slot if all their keys agree. `Lowered.same` says it with numbers. -/
private theorem both_flags (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0) &&& (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp [*]
private theorem same_flags (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0) = if q then 1 else 0) ↔ (p ↔ q) := by
  by_cases p <;> by_cases q <;> simp [*]

private theorem value_below {a v n : Nat} (h : a = v) (lt : a < n) : v < n := h ▸ lt

/-- What the bit fields of loaded words are, if some word holds several values. Each fact is an equation whose left side is
kept as it is in the code: so it rewrites the whole term, before the rules about single operations take it apart. The last
result are the facts about words of the code, which can be keys. -/
private def fieldFacts (k : Known) (g : MVarId) (eqs : FVarId) (base : List Name) : MetaM (Bool × MVarId × Array Expr) := do
  let some value := (← getConstInfo k.low).value? | throwError "{k.low} has no definition"
  let value := value.consumeMData
  unless value.isAppOfArity ``Exec.Lowered.mk 6 do return (false,g,#[])
  let some reads ← listLit? (value.getArg! 0) | return (false,g,#[])
  let some fields ← listLit? (value.getArg! 2) | return (false,g,#[])
  let plain := reads.all fun r => r.isAppOfArity ``Exec.Read.mk 6 && (r.getArg! 0).isAppOfArity ``Exec.W.sel 2
  if plain && fields.isEmpty then return (false,g,#[])
  let mut goal := g
  let mut coded : Array Expr := #[]
  let mut known : Array Expr := #[]
  for (rule,list) in [(``Exec.Lowered.Holds.read,reads),(``Exec.Lowered.Holds.field,fields)] do
    for e in list, i in [0:list.length] do
      let (h,g') ← goal.withContext do
        let fact ← mkAppM rule #[.fvar eqs,mkNatLit i,e,← mkEqRefl (← mkAppM ``Option.some #[e])]
        let some (_,a,b) := (← whnfR (← instantiateMVars (← inferType fact))).eq? | throwError "no equation"
        -- the term as the code has it, and not as a component of the listed fact
        let a := mkApp a.appFn! (e.getArg! (if rule == ``Exec.Lowered.Holds.read then 0 else 2))
        let (v,proof) ← simpTerm b false base known
        note goal (← mkExpectedTypeHint (← mkEqTrans fact proof) (← mkEq a v)) `rewrites
      goal := g'
      known := known.push (.fvar h)
      -- a word from the storage has a bound, one from the code has none
      if rule == ``Exec.Lowered.Holds.read && ((e.getArg! 0).find? (·.isConstOf ``Exec.Buf.code)).isSome then
        coded := coded.push (.fvar h)
        goal ← goal.withContext do
          let some wf ← (← getLCtx).findDeclM? fun d => return if d.type.isAppOf ``Exec.Val.WF then some d.toExpr else none | return goal
          let proof ← mkAppM ``Exec.Lowered.Holds.read_small #[.fvar eqs,wf,mkNatLit i,e,← mkEqRefl (← mkAppM ``Option.some #[e])]
          let (v,same) ← simpTerm (← inferType proof) true base known
          return (← note goal (← mkExpectedTypeHint (← mkEqMP same proof) v) `word).2
      if rule == ``Exec.Lowered.Holds.read then
        -- a word is limited by the machine, and a field by its place in the word
        let some bits ← (lit? <$> whnf (e.getArg! 5)) | continue
        if bits < 256 then
          let (_,g') ← goal.withContext do
            let some (_,a,v) := (← inferType (.fvar h)).eq? | throwError "no equation"
            let fact ← mkAppM ``Exec.Lowered.Holds.fit #[.fvar eqs,mkNatLit i,e,← mkEqRefl (← mkAppM ``Option.some #[e])]
            let limit := mkNatLit (2^bits)
            let fact ← mkExpectedTypeHint fact (← mkAppM ``LT.lt #[a,limit])
            note goal (← mkExpectedTypeHint (← mkAppM ``value_below #[.fvar h,fact]) (← mkAppM ``LT.lt #[v,limit])) `bound
          goal := g'
  return (true,goal,coded)

/-- Splits what is known at the end of a path into facts about tables and
words. The second result rewrites storage reads into table entries. -/
private def prepare (k : Known) (g : MVarId) (path eqs : FVarId) (more : Array Expr := #[]) :
    MetaM (Option (MVarId × Array Expr)) := do
  let base := [k.low,``Spec.State.empty,``Exec.Val.tables] ++ facts_
  let mut goal := g
  let (cut,g',coded) ← goal.withContext do fieldFacts k goal eqs base
  goal := g'
  for part in (if cut then [``Exec.Lowered.Holds.same] else [``Exec.Lowered.Holds.reads,``Exec.Lowered.Holds.same]) do
    let (h,g') ← note goal (← goal.withContext <| mkAppM part #[.fvar eqs]) `read
    let some (h,g') ← simpFact g' h false (``both_flags :: ``same_flags :: base) coded | return none
    let some g' ← scatter g' h | return none
    goal := g'
  -- single words that the invariants mention
  if !k.first then
    let used := k.spec.invariants.flatMap fun i => match i.rule.whole? with
      | some (_,_,e) => tablesOf e
      | none => []
    for t in used.eraseDups do
      if k.words.contains t then
        let (_,g') ← note goal (← goal.withContext do
          let mem ← mkDecideProof (← mkAppM ``Membership.mem
            #[← mkAppM ``Exec.Lowered.words #[.const k.low []],toExpr t])
          mkAppM ``Exec.Lowered.Holds.small #[.fvar eqs,toExpr t,mem]) `word
        goal := g'
        if k.epoch ≠ 0 then
          let (h,g') ← note goal (← goal.withContext do
            let known ← mkDecideProof (← mkAppM ``Membership.mem
              #[← mkAppM ``Exec.Lowered.epochs #[.const k.low []],mkNatLit k.epoch])
            let mem ← mkDecideProof (← mkAppM ``Membership.mem
              #[← mkAppM ``Exec.Lowered.words #[.const k.low []],toExpr t])
            mkAppM ``Exec.Lowered.Holds.later #[.fvar eqs,mkNatLit k.epoch,known,toExpr t,mem]) `word
          let some (_,g') ← simpFact g' h false base | return none
          goal := g'
  prepareWords k goal path more

/-- What gives the words of a call their normal form. -/
private def heard_ : List Name := [``Exec.Out.den,``Exec.Mem.den,``Exec.Chunk.den,``Exec.Src.den,``Exec.SLog.den,``Exec.slice_word,``Exec.logged,
  ``List.reverse_cons,``List.reverse_nil,``List.nil_append,``List.cons_append,``List.flatMap_cons,``List.flatMap_nil,
  ``List.append_nil] ++ facts_

/-- Assigns `?x` in `e = ?x` the normal form of `e`. -/
private def normal (k : Known) (reads : Array Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let some (_,a,b) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  let ether := if k.spec.owes.isSome then [``Exec.newest,``Exec.unspent_zero] else []
  let (v,proof) ← simpTerm a false ([k.leaf,k.low,``Exec.Leaf.before,``Exec.Leaf.since,``Exec.Leaf.past,``Exec.Leaf.tables,
    ``Exec.Val.tables,``List.dropWhile,``List.takeWhile,``List.isEmpty,``List.tail,``Exec.Leaf.calls,``Exec.Sent.heard,
    ``Exec.Sent.asks] ++ heard_ ++ ether) reads
  unless ← isDefEq b v do throwError "the result has no normal form"
  g.assign proof

/-- Gives the tables without cells the values that follow from the writes. `apart` says that they have none, `agree`
speaks about the final state. -/
private def filled (k : Known) (apart agree : MVarId) : MetaM MVarId := agree.withContext do
  let goal ← instantiateMVars (← agree.getType)
  let some after := goal.find? fun e => e.isAppOfArity ``Spec.State.puts 2 && (e.getArg! 1).isAppOfArity ``HAppend.hAppend 6
    | throwError "the final tables{indentExpr goal}"
  let list := after.getArg! 1
  let some ps ← listLit? (list.getArg! 5) | throwError "the writes are not a finite list"
  let new ← besides k (after.getArg! 0) ps
  unless ← isDefEq (list.getArg! 4) (← mkListLit (← entry_) new) do throwError "the values of the computed tables"
  apart.refl
  let all ← mkListLit (← entry_) (new ++ ps)
  agree.replaceTargetDefEq (goal.replace fun e => if e == list then some all else none)

/-- The last goals of a path that succeeds: about the flow and about the size of the input. With `part` the tables
without cells get their values first. -/
private def ending (k : Known) (part : Bool) (rest : List MVarId) : MetaM (MVarId × MVarId) := do
  let open_ ← rest.filterM fun g => return !(← g.isAssigned) && !(← g.getType).isAppOf ``List
  if part then
    let [apart,size,agree] := open_ | throwError "the end of a path"
    return (← filled k apart agree,size)
  let [size,agree] := open_ | throwError "the end of a path"
  return (agree,size)

/-- Settles what the final tables have to satisfy. Only a source that says something about its ether adds to it. `normal`
finds the normal form of the ether. -/
private def covering (k : Known) (gs : List MVarId) (normal : MVarId → MetaM Unit) : MetaM (List MVarId) := do
  let (into,rest) ← gs.partitionM fun g => return (← g.getTag).componentsRev.headD .anonymous == `into
  let [into] := into | throwError "the final tables"
  let founds := (← instantiateMVars (← into.getType)).bindingBody!.isForall && k.kind == .returned && k.first
  if k.spec.owes.isNone then
    let [owes] ← into.applyConst (if founds then ``Exec.free_founds else ``Exec.free_into) | throwError "the final tables"
    owes.refl
  else
    let same :: _ ← into.applyConst (if founds then ``Exec.owed_founds else ``Exec.owed_into) | throwError "the final tables"
    normal same
  return rest

/-- Puts the answers of a path into the flow of the specification. -/
private def answers (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  let mut goal ← instantiateMVars (← g.getType)
  let rules := [``Exec.play_nil,``Exec.play_fail,``Exec.play_ite,``Exec.play_named,``Exec.play_choice,``Exec.play_send,``Exec.play_capped,
    ``Exec.play_create,``Exec.play_call,``Exec.play_ack,``Exec.says_nothing,``Exec.says_abi,
    ``Exec.heeding_true,``Exec.nth_returned,``Exec.fails_failed,``Exec.fails_returned,``Exec.said_failed,
    ``Exec.said_returned,``Exec.born_failed,
    ``Exec.born_returned,``Exec.ack_zero,
    ``Abi.values,``value_bytes,``value_plain,``Abi.words,``Spec.accepts,``Spec.Slot.accepts,``Spec.Wire.carries,``Spec.Ty.has,
    ``Spec.Ty.bound,``List.range,``List.range.loop] ++ wire
  if goal.isAppOfArity ``Exec.passed 4 then
    if (goal.getArg! 2).isAppOf ``List.nil then
      goal := (goal.getArg! 1).beta #[goal.getArg! 3]
      g ← g.replaceTargetDefEq goal
    else
      let (e,proof) ← simpTerm goal true ([``Exec.passed_nil,``Exec.passed_fail,``Exec.passed_settle,``Exec.passed_ite,
        ``Exec.passed_named,``Exec.passed_choice,``Exec.passed_send,``Exec.passed_create,``Exec.passed_call,``Exec.passed_ack,
        ``Exec.passed_opened,``implies_true,``true_and,``and_true] ++ rules)
      return ← g.replaceTargetEq e proof
  let f := goal.appArg!
  unless f.isAppOfArity ``Exec.play 4 do return g
  let (e,proof) ← if (f.getArg! 2).isAppOf ``List.nil then
      pure (f.appArg!,← mkAppOptM ``Exec.play_nil #[f.getArg! 0,f.getArg! 1,f.getArg! 3])
    else simpTerm f true rules
  g.replaceTargetEq (.app goal.appFn! e) (← mkCongrArg goal.appFn! proof)

/-- The locks in the storage that a commit leaves closed: the conditions of the methods that are false now, with the numbers
of their fields and the two proofs that `latched_reaches` needs. A field has the number that the commit writes, or the one that
a fact gives it if the commit does not write it. -/
private def closedLocks (k : Known) (ok : FVarId) : MetaM (Option (List Spec.Expr × List (String × Nat) × Expr × Expr)) := do
  let all := k.spec.latches
  if all.isEmpty then return none
  let some (_,commit,after) := (← instantiateMVars (← ok.getType)).eq? | return none
  let (s,t) := (commit.getArg! 2,after.appArg!)
  let some us ← listLit? (commit.getArg! 3) | return none
  let facts ← factsOf
  let mut known : List (String × Nat) := []
  let mut proofs : List Expr := []
  for F in (all.flatMap (·.fields)).eraseDups do
    let name := mkStrLit F
    let none_ ← mkListLit (.const ``Nat []) []
    let own := us.filter fun u => u.isAppOfArity ``Spec.Update.mk 3 && u.getArg! 0 == name
    let found : Option (Nat × Option Expr) := match own with
      | [u] => if (u.getArg! 2).isAppOfArity ``Spec.Delta.set 1 then (u.getArg! 2).appArg!.nat?.map (·,none) else none
      | [] => facts.findSome? fun (h,fact) => do
        let (_,a,b) ← fact.eq?
        guard (a == mkApp2 s name none_)
        return (← b.nat?,some (.fvar h))
      | _ => none
    let some (n,fact) := found | continue
    let made ← mkAppM ``Exec.commit_reaches #[.fvar ok,name,none_]
    let proof ← match fact with
      | none => mkExpectedTypeHint made (← mkEq (mkApp2 t name none_) (mkNatLit n))
      | some h => mkEqTrans (← mkExpectedTypeHint made (← mkEq (mkApp2 t name none_) (mkApp2 s name none_))) h
    known := known ++ [(F,n)]
    proofs := proofs ++ [proof]
  let es := all.filter fun e => Exec.shuts known [e]
  if es.isEmpty then return none
  -- `∀ x ∈ known, t x.1 [] = x.2`
  let pair := mkApp2 (.const ``Prod [.zero,.zero]) (.const ``String []) (.const ``Nat [])
  let p ← withLocalDeclD `x pair fun x => do
    let lhs := mkApp2 t (← mkAppM ``Prod.fst #[x]) (← mkListLit (.const ``Nat []) [])
    mkLambdaFVars #[x] (← mkEq lhs (← mkAppM ``Prod.snd #[x]))
  let mut is ← mkAppOptM ``Exec.none_left #[pair,p]
  for ((F,n),proof) in (known.zip proofs).reverse do
    is ← mkAppOptM ``Exec.one_more #[pair,p,toExpr (F,n),none,← mkExpectedTypeHint proof (p.beta #[toExpr (F,n)]),is]
  let no ← mkExpectedTypeHint (← mkEqRefl (.const ``Bool.true []))
    (← mkEq (mkApp2 (.const ``Exec.shuts []) (toExpr known) (toExpr es)) (.const ``Bool.true []))
  return some (es,known,is,no)

/-- What a commit before a call with open methods says about the tables after it. `h` proves `Spec.Stills` for the
tables that this commit left. Only the tables count that the open methods cannot write, or not while a lock is closed.
Of these it takes the entries that the path or the rest of the specification mentions now or behind a later call, since
such an entry comes to the start of the path only through all calls between them. An invariant of the state after the call can
need more: the fields that it reads, and its entries under a key that is mentioned. -/
private def opened (k : Known) (g : MVarId) (h : FVarId) : TacticM (Option MVarId) := do
  let mut commit := none
  for (f,t) in ← g.withContext factsOf do
    if let some (_,a,b) := t.eq? then
      if a.isAppOfArity ``Spec.commit 4 && b.isAppOfArity ``Spec.Commit.ok 1 then
        if ← g.withContext do return b.appArg! == (← instantiateMVars (← h.getType)).getArg! 2 then commit := some f
  let some ok := commit | return some g
  let locks ← g.withContext <| closedLocks k ok
  let found ← g.withContext do
    let still ← instantiateMVars (← h.getType)
    let st := still.getArg! 3
    let some ms := (← listLit? (still.getArg! 1)).bind (·.mapM fun | .lit (.strVal n) => some n | _ => none) | return #[]
    let hits ← IO.mkRef (#[] : Array (Expr × Expr))
    let places ← IO.mkRef (#[] : Array (String × Expr))
    let closed := fun n => k.spec.sealed ms n || locks.any (k.spec.latched ·.1 n)
    let number := fun (x : Expr) => if x.isAppOfArity ``Exec.Val.state 2 then x.appArg!.nat? else none
    let before := (← instantiateMVars (← ok.getType)).eq?.map (·.2.1.getArg! 2)
    -- the last state of the path has a name and no number, and in the rest of the specification later states are bound
    let since := fun (x : Expr) => x == st || (number st).any fun n => match number x with
      | some m => n < m
      | none => x.isBVar || x.isFVar && some x != before
    let visit := fun (e : Expr) => e.forEach fun e => do
      let place := if e.isApp && e.appFn!.isApp && since e.appFn!.appFn! then some (e.appFn!.appArg!,e.appArg!)
        else if e.isAppOfArity ``Spec.Update.mk 3 then some (e.getArg! 0,e.getArg! 1) else none
      let some (T,ks) := place | return
      if ks.hasLooseBVars then return
      let .lit (.strVal n) := T | return
      unless (← places.get).contains (n,ks) do
        places.modify (·.push (n,ks))
        if closed n then hits.modify (·.push (T,ks))
    for d in ← getLCtx do
      unless d.isImplementationDetail do visit (← instantiateMVars d.type)
    visit (← instantiateMVars (← g.getType))
    let rules := k.spec.invariants.map (·.rule)
    let field ← mkListLit (.const ``Nat []) []
    let keysOf := fun n => (k.spec.tables.find? (·.name == n)).map (·.keys)
    for t in k.spec.tables do
      let own := rules.filter (·.reads t.name)
      if own.isEmpty || !closed t.name then continue
      let near := fun (n,ks) => if keysOf n == some t.keys && own.any (·.reads n) then some ks else none
      let named ← places.get
      for ks in if t.keys.isEmpty then #[field] else named.filterMap near do
        unless (← hits.get).contains (mkStrLit t.name,ks) do hits.modify (·.push (mkStrLit t.name,ks))
    let yes (e : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl (.const ``Bool.true [])) (← mkEq e (.const ``Bool.true []))
    let mut out := #[]
    let mut behind_ := none
    for (T,ks) in ← hits.get do
      let .lit (.strVal n) := T | continue
      if k.spec.sealed ms n then
        out := out.push (← mkAppM ``Exec.opened_reaches #[.fvar ok,.fvar h,T,ks,
          ← yes (mkApp3 (.const ``Spec.sealed []) (still.getArg! 0) (still.getArg! 1) T)])
      else if let some (es,_,is,no) := locks then
        let shut ← yes (mkApp3 (.const ``Spec.latched []) (still.getArg! 0) (toExpr es) T)
        behind_ := some (T,shut)
        out := out.push (← mkAppM ``Exec.latched_reaches #[.fvar ok,.fvar h,is,no,T,ks,shut])
    -- the lock itself, for the next call
    if let (some (T,shut),some (es,known,is,no)) := (behind_,locks) then
      for (F,n) in known do
        if es.any (·.fields.contains F) then
          let here ← yes (← mkAppM ``List.contains #[toExpr known,toExpr (F,n)])
          let own ← yes (← mkAppM ``List.contains #[mkApp2 (.const ``Spec.behind []) (toExpr es) T,mkStrLit F])
          out := out.push (← mkAppM ``Exec.latched_field #[.fvar h,is,no,shut,mkStrLit F,mkNatLit n,here,own])
    return out
  let mut g := g
  for proof in found do
    let (h,g') ← note g proof `reach
    let some g' ← simplify g' h | return none
    g := g'
  return some (← g.tryClear h)

/-- Goes on behind the last call that left methods open. What the specification tested
before it becomes a fact. -/
private partial def after (k : Known) (g : MVarId) (next : MVarId → TacticM Unit) : TacticM Unit := do
  let t ← g.withContext do return (← instantiateMVars (← g.getType)).headBeta
  if t.isConstOf ``True then g.assign (.const ``True.intro [])
  else if t.isAppOfArity ``And 2 then
    for g in ← g.applyConst ``And.intro do after k g next
  else if t.isAppOfArity ``Spec.named 3 then
    let [g] ← g.applyConst ``Exec.named_intro | throwError "named"
    let (_,g) ← g.introN 2 [`value,`is]
    after k g next
  else if t.isForall then
    let (h,g) ← g.intro1
    let fact ← g.withContext do instantiateMVars (← h.getType)
    if fact.isAppOf ``Exists then after k (← g.tryClear h) next
    else if fact.isAppOfArity ``Spec.Stills 4 then
      let some g ← opened k g h | return
      after k g next
    else if ← g.withContext <| isProp fact then
      let some g ← scatter g h | return
      unless ← dead? g do after k g next
    else after k g next
  else next (← g.replaceTargetDefEq t)

/-- The tables after a call that left methods open, by a name of their own. -/
private def later_ (k : Known) (g : MVarId) (σ later valid s : FVarId) : MetaM (MVarId × FVarId × FVarId) := do
  if k.epoch = 0 then return (g,valid,s)
  let (h,g) ← g.withContext do
    let e := mkNatLit k.epoch
    let known ← mkDecideProof (← mkAppM ``Membership.mem #[← mkAppM ``Exec.Lowered.epochs #[.const k.low []],e])
    let state := mkApp2 (.const ``Exec.Val.state []) (.fvar σ) e
    let type ← mkAppM ``Spec.Valid #[← mkAppM ``Package.spec #[k.package],state]
    note g (← mkExpectedTypeHint (mkApp2 (.fvar later) e known) type) `valid
  let state := mkApp2 (.const ``Exec.Val.state []) (.fvar σ) (mkNatLit k.epoch)
  let hyps ← g.withContext do
    return (← factsOf).filterMap fun (h,t) => if state.occurs t then some h else none
  let (sub,xs,g) ← g.withContext <| g.generalizeHyp #[{expr := state, xName? := `s}] hyps
  let #[s] := xs | throwError "later"
  return (g,(sub.get h).fvarId!,s)

/-- What the source says about the ether, given for the tables `s`, as facts about the entries of `s`. The proof that a sum
over records has some total stays in the context. -/
private def backing (k : Known) (g : MVarId) (s : FVarId) : TacticM (Option MVarId) := do
  let some o := k.spec.owes | return some g
  let mut g := g
  for (h,t) in ← g.withContext factsOf do
    unless t.isAppOfArity ``Spec.Backs 3 do continue
    -- other tables are those before a call that left methods open, and nothing speaks about them any more
    if t.getArg! 1 != .fvar s then
      g ← g.clear h
      continue
    match o.due with
    | .value _ =>
      let (p,g') ← note g (← g.withContext do mkAppM ``Iff.mp #[← k.covers t,.fvar h]) `purse
      let some g' ← simplify (← g'.clear h) p [``Spec.Rule.Holds] | return none
      g := g'
    | .sum .. =>
      let (p,g') ← note g (← g.withContext do mkAppM ``Spec.Backs.sum #[.fvar h,← k.owed]) `purse
      let #[c] ← (← g'.clear h).cases p | throwError "the ether for a sum"
      let some p := c.fields[1]? | throwError "the ether for a sum"
      let some g' ← scatter c.mvarId p.fvarId! `backed | return none
      g := g'
  return some g

/-- What is known about these numbers alone excludes every value. -/
private def nowhere (g : MVarId) (these : Array Expr) : MetaM Bool := do
  let saved ← saveState
  let g ← g.exfalso
  let own ← g.withContext <| (← facts g).filterM fun h => do
    let used ← numbers (← instantiateMVars (← inferType h))
    return !used.isEmpty && used.all these.contains
  try Omega.omega (← g.withContext <| Tactic.unchained own) g; return true
  catch _ => saved.restore; return false

/-- A computation that ends in a number or drops an operand. -/
private def ready (e : Expr) : Bool :=
  let number := fun (x : Expr) => x.nat?.isSome
  let zero := fun (x : Expr) => x.nat? == some 0
  let one := fun (x : Expr) => x.nat? == some 1
  (e.find? fun e => match e.getAppFnArgs with
    | (``Eq,#[_,a,b]) | (``LT.lt,#[_,_,a,b]) | (``LE.le,#[_,_,a,b]) | (``HMod.hMod,#[_,_,_,_,a,b]) => number a && number b
    | (``HMul.hMul,#[_,_,_,_,a,b]) => zero a || zero b || one a || one b || number a && number b
    | (``HXor.hXor,#[_,_,_,_,a,b]) | (``HAdd.hAdd,#[_,_,_,_,a,b]) => zero a || zero b || number a && number b
    | (``HDiv.hDiv,#[_,_,_,_,a,b]) => zero a || one b || number a && number b
    | _ => false).isSome

/-- Evaluates the facts after an unknown has become a number, and with them the
unknowns that are numbers now. `none` if one of the facts is false. -/
private partial def evaluated (g : MVarId) (keep : FVarSubst) : MetaM (Option (MVarId × FVarSubst)) := do
  let mut g := g
  let ctx := (← g.getDecl).lctx
  for d in ctx do
    if d.isImplementationDetail then continue
    unless ← g.withContext <| Core.Tactic.isFact d.type do continue
    unless ready (← instantiateMVars d.type) do continue
    let some (h,g') ← simpFact g d.fvarId false [``Nat.mul_zero,``Nat.zero_mul,``Nat.mul_one,``Nat.one_mul,``Nat.zero_mod,
      ``Nat.zero_div,``Nat.div_one,``Nat.xor_zero,``Nat.zero_xor,``Nat.add_zero,``Nat.zero_add,``not_false_eq_true,
      ``not_true_eq_false,``true_and,``and_true,``false_and,``and_false,``implies_true,``false_implies,``forall_const] | return none
    g := g'
    if (← g.withContext do instantiateMVars (← h.getType)).isConstOf ``True then g ← g.tryClear h
  let some (h,symm) ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_,a,b) := (← instantiateMVars d.type).eq? | continue
        if a.isFVar && b.nat?.isSome then return some (d.fvarId,false)
        if b.isFVar && a.nat?.isSome then return some (d.fvarId,true)
      return none
    | return some (g,keep)
  let some (σ,next) ← observing? (substCore g h (symm := symm) (clearH := true) (fvarSubst := keep)) | return some (g,keep)
  evaluated next σ

/-- One of a few cases, with an effort of its own that the others do not pay for. -/
private def separately (x : TacticM Unit) : TacticM Unit := do
  let spent ← IO.getNumHeartbeats
  try withCurrHeartbeats x finally setBack spent

/-- The unknowns on which the choices of a path depend, with their numbers. -/
private def choosing (g : MVarId) : MetaM (Array (Expr × Expr)) := g.withContext do
  let facts ← factsOf
  let names := namesOf facts
  return chosen (facts.map (·.2)) fun x => names.any (·.1 == x)

/-- What the facts call different, both ways. -/
private def different (g : MVarId) : MetaM (Array (Expr × Expr)) := g.withContext do
  let mut out : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if let some (_,a,b) := d.type.not?.bind (·.eq?) then out := out ++ #[(a,b),(b,a)]
  return out

/-- A key that is a variable, and a number that the facts mention for the same table and that the key can still be. -/
private def numberOf (g : MVarId) (s : FVarId) : TacticM (Option (Expr × Expr)) := do
  let places ← mentioned g s
  let known ← different g
  return places.findSome? fun (t,ks) => ks.zipIdx.findSome? fun (x,i) =>
    if !x.isFVar then none else places.findSome? fun (t',ks') =>
      match ks'[i]? with
      | some n => if t == t' && n.nat?.isSome && !known.contains (x,n) then some (x,n) else none
      | none => none

/-- An invariant about the entries 0, 1 and 2 says something about entry `i` only
once `i` is one of these numbers. So a key is replaced by the numbers that the
facts mention for the same table. These are few, and each has an effort of its own.
With `choices` the same is done for an unknown on which the choices of a long path depend. -/
private partial def numbered (g : MVarId) (valid s : FVarId) (next : MVarId → FVarId → FVarId → TacticM Unit)
    (choices := false) : TacticM Unit := do
  let known ← different g
  let pick ← (← numberOf g s).elim (if choices then return (← choosing g).find? (!known.contains ·) else pure none) (pure <| some ·)
  let some (x,n) := pick | separately <| closed g fun g => next g valid s
  let (yes,no) ← g.byCases (← g.withContext <| mkEq x n)
  -- what stayed open while every number was possible may be decided for one
  Core.Tactic.Undecided.replace {← Core.Tactic.Undecided.known with goals := {}}
  unless ← stage "nowhere" <| nowhere no.mvarId #[x] do numbered no.mvarId valid s next choices
  let y := yes.mvarId
  if ← stage "dead" <| dead? y then return
  let some (σ,y) ← observing? (substCore y yes.fvarId (symm := false) (clearH := true)) | throwError "a key is not a variable"
  let some (y,σ) ← stage "evaluated" <| evaluated y σ | return
  let goal ← instantiateMVars (← y.getType)
  let (e,proof) ← y.withContext <| simpTerm goal.appArg! true []
  let y ← y.withContext <| y.replaceTargetEq (.app goal.appFn! e) (← mkCongrArg goal.appFn! proof)
  numbered y (σ.get valid).fvarId! (σ.get s).fvarId! next choices

/-- The contract rests if its way is open, because this way is open at no other time. -/
private def rests (free : FVarId) : MetaM Expr := do
  let doors := (← instantiateMVars (← free.getType)).getArg! 1
  let only := toExpr [0]
  mkAppM ``Package.Free.rests #[.fvar free,← mkExpectedTypeHint (← mkEqRefl only) (← mkEq doors only)]

/-- The limits at the entries of the goal and the context. `known` proves that `s` is within them. A way that
can be open while a call of the contract is running has no limits in `k`. -/
private def limited (k : Known) (g : MVarId) (known : MetaM Expr) (s : FVarId) : TacticM (Option MVarId) := do
  if k.limits.isEmpty then return some g
  let known ← g.withContext known
  let mut g := g
  for l in k.limits do
    let at_ := (← mentioned g s).filterMap fun (t,ks) => if t == toExpr l.table then some ks else none
    if at_.isEmpty then continue
    let (h,g') ← g.withContext do
      let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Membership.mem #[← mkAppM ``Package.limits #[k.package],toExpr l])
      unless (← simpGoal goal.mvarId! true []).isNone do throwError "a limit is not found"
      let type ← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
        mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[toExpr l.keys,ks])
          (← mkAppM ``LE.le #[mkApp2 (.fvar s) (toExpr l.table) ks,mkNatLit l.most]))
      (← g.assert `limits type (mkApp2 known (toExpr l) (← instantiateMVars goal))).intro1
    g := g'
    for ks in at_ do
      let (bound,g') ← note g (← instantiate g (.fvar h) (toExpr l.keys) ks) `limit
      let some g' ← simplify g' bound [``Spec.keysFit] | return none
      g := g'
    g ← g.clear h
  return some g

/-- The facts of the path in normal form, so that no goal has to find it again. It pays for a path with a
solver or with many operations: a goal about a short one learns what it needs faster than this step. A
path that is too long for it stays as it is. Hardly any normal form that is found needs more than two fifths of the effort.
Without this limit one that is not found takes all of it, and often far longer than the path does afterwards. -/
private def condensed (g : MVarId) : TacticM (Option MVarId) := do
  Core.Tactic.Undecided.restart
  let facts ← g.withContext factsOf
  unless long? (facts.map (·.2)) do
    if hence.core.steps.get (← getOptions) then say m!"    a short path: {operations (facts.map (·.2))} words"
    return some g
  let saved ← saveState
  let skip := fun t => foreign t || t.isAppOf ``Package.Opens
  let part (c : Core.Context) : Core.Context := {c with maxHeartbeats := c.maxHeartbeats*2/5}
  tryCatchRuntimeEx (withTheReader Core.Context part <| withCurrHeartbeats <| Core.Tactic.condense g skip) fun e => do
    if e.isInterrupt then throw e
    if hence.core.steps.get (← getOptions) then say m!"    not condensed: {e.toMessageData}"
    saved.restore
    return some g

theorem above {x n : Nat} (h : n ≤ x) (ne : x ≠ n) : n+1 ≤ x := Nat.lt_of_le_of_ne h ne.symm
theorem below {x n : Nat} (h : x ≤ n+1) (ne : x ≠ n+1) : x ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h ne)

/-- An unknown for which one value is left becomes this value. A path through a loop that counts down excludes
one value after the other, and its end is known only from the bound on the counter. -/
private partial def pinned (g : MVarId) : MetaM MVarId := do
  let found ← g.withContext do
    let facts ← factsOf
    let mut out := none
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isConstOf ``Nat || d.value?.isSome then continue
      let x := d.toExpr
      let mut low : Nat × Expr := (0,mkApp (.const ``Nat.zero_le []) x)
      let mut high : Option (Nat × Expr) := none
      let mut never : Array (Nat × Expr) := #[]
      for (h,t) in facts do
        let h := Expr.fvar h
        let (t,no) := match t.not? with | some t => (t,true) | none => (t,false)
        if let some (_,a,b) := t.eq? then
          unless no do continue
          if a == x then if let some n := b.nat? then never := never.push (n,h)
          if b == x then if let some n := a.nat? then never := never.push (n,← mkAppM ``Ne.symm #[h])
          continue
        let strict := t.isAppOfArity ``LT.lt 4
        unless strict || t.isAppOfArity ``LE.le 4 do continue
        let (a,b) := (t.getArg! 2,t.getArg! 3)
        -- `a ≤ b` or `a < b`, also from the negation of the other order
        let (a,b,strict,h) ← if no then pure (b,a,!strict,← mkAppM (if strict then ``Nat.le_of_not_lt else ``Nat.lt_of_not_le) #[h])
          else pure (a,b,strict,h)
        if a == x then if let some n := b.nat? then
          let n := if strict then n-1 else n
          if (strict && n+1 ≠ b.nat?.getD 0) || high.any (·.1 ≤ n) then continue
          high := some (n,← if strict then mkAppM ``Nat.le_of_lt_succ #[← mkExpectedTypeHint h (← mkAppM ``LT.lt #[x,mkNatLit (n+1)])] else pure h)
        if b == x then if let some n := a.nat? then
          let n := if strict then n+1 else n
          if low.1 < n then low := (n,h)
      let some (last,most) := high | continue
      let mut n := low.1
      let mut least := low.2
      let mut last := last
      let mut most := most
      let le := fun (a b : Expr) => mkAppM ``LE.le #[a,b]
      repeat
        let some (_,ne) := never.find? (·.1 = n) | break
        if last ≤ n then break
        least ← mkExpectedTypeHint (← mkAppOptM ``above #[x,mkNatLit n,← mkExpectedTypeHint least (← le (mkNatLit n) x),ne]) (← le (mkNatLit (n+1)) x)
        n := n+1
      repeat
        let some (_,ne) := never.find? (·.1 = last) | break
        if last ≤ n then break
        most ← mkAppOptM ``below #[x,mkNatLit (last-1),← mkExpectedTypeHint most (← le x (← mkAdd (mkNatLit (last-1)) (mkNatLit 1))),
          ← mkExpectedTypeHint ne (← mkAppM ``Ne #[x,← mkAdd (mkNatLit (last-1)) (mkNatLit 1)])]
        last := last-1
      if n = last then
        out := some (← mkExpectedTypeHint (← mkAppOptM ``Nat.le_antisymm #[x,mkNatLit n,most,least]) (← mkEq x (mkNatLit n)))
        break
    return out
  let some proof := found | return g
  let (h,g) ← note g proof `last
  let some (_,g) ← observing? (substCore g h (symm := false) (clearH := true)) | return g
  pinned g

/-- A zero divisor can be a product of several computed amounts. When all of them
are positive by their own inputs, reasoning about the other loop results (and
eventually inventing an optimum for a loop never entered) is unnecessary. Try
the disjunction with just its definitions and the bounds on those inputs. -/
private def impossibleZero (g : MVarId) (facts : Array (FVarId × Expr)) : TacticM Bool := do
  let some (guard,p) := facts.findRev? (fun (_,p) => p.isAppOfArity ``Or 2 && Core.Tactic.asksForZero p)
    | return false
  let run := g.withContext do
    let mut inputs ← numbers p
    let mut keep := #[guard]
    for (x,rhs,h) in (namesOf facts).reverse do
      if inputs.contains x then
        inputs ← numbers rhs inputs
        keep := keep.push h
    let mut drop := #[]
    for (h,t) in facts do
      if keep.contains h then continue
      if (t.isAppOf ``LT.lt || t.isAppOf ``LE.le || notZero t true) &&
          (← numbers t).all inputs.contains then continue
      drop := drop.push h
    let small ← Core.Tactic.clearAll (← g.exfalso) drop
    unless ← Core.Tactic.closes small do throwError "zero remains possible"
  return (← attempt run (share := 32)).isSome

/-- Follows the specification from the normal form of a path. If no values satisfy the facts of the code, they may
contradict each other before the specification says anything. It would then ask for numbers that do not exist, and each
of these searches is longer than this one. -/
private def followShort (k : Known) (g : MVarId) (valid s : FVarId) : TacticM Unit := do
  let facts ← g.withContext factsOf
  if ← stage "zero divisor" (impossibleZero g facts) then return
  let known := facts.filterMap fun (_,p) => if foreign p then none else some p
  if ← stage "barren" <| g.withContext <| Core.Tactic.barren known then
    let effort := (← readThe Core.Context).maxHeartbeats / 1000
    if (← stage "excluded" <| excluded g (if effort = 0 then 100000 else effort/10)).1 then return
  follow k g valid s

/-- The path with the normal form of its facts. The division of two words by one has its value only if the divisor is
not zero, and a method may leave that open: the same exit is then taken for a price of zero and for a result that is
too large. Without the value every goal would work with the steps of the division, so the path has two cases. -/
private partial def condensedBy (g : MVarId) (next : Tactic.SavedState → MVarId → MVarId → TacticM Unit)
    (cases : Nat := 2) : TacticM Unit := do
  Core.Tactic.Undecided.restart
  let saved ← saveState
  let some short ← stage "condense" <| condensed g | return
  let open_ := (← Core.Tactic.Undecided.known).divisors
  let some d := if short == g || cases == 0 then none else open_[0]? | next saved g short
  saved.restore
  let (yes,no) ← g.byCases (← g.withContext <| mkEq d (mkNatLit 0))
  for g in [yes.mvarId,no.mvarId] do condensedBy g next (cases-1)

/-- One of the attempts at a path: from which state and with which facts, and how much it may do. -/
private structure Attempt where
  state : Tactic.SavedState
  goal : MVarId
  effort : Nat
  /-- The facts are in their normal form. -/
  short : Bool := false
  /-- Words keep their names while their values are choices, see `hence.core.names`. -/
  names : Bool := false
  /-- The arm of a cap is bounded by the cap, see `hence.core.caps`. -/
  caps : Bool := false

/-- Names for the quotients by unknown numbers in the normal form `short` of the path `g`, before the normal form is
made again. The code computes a quotient in two words, `n/d%2^256` and `n/(2^256*d)`. Both are words of `n/d`, and with
a name for that they are the two words of one number, as they are for a product. The specification finds the name when
it divides the same numbers. -/
private partial def quotients (short g : MVarId) (most : Nat := 6) : MetaM (Array Expr) := do
  let here := (← g.getDecl).lctx
  let facts : Array (FVarId × Expr) ← short.withContext factsOf
  let goal ← instantiateMVars (← short.getType)
  let all := (((facts.push (⟨.anonymous⟩,goal)).forM fun h => collect h.2).run (#[],{})).run.2.1
  let found := (all.filter fun e => (collectFVars {} e).fvarIds.all here.contains).qsort fun a b => a.approxDepth < b.approxDepth
  return found.extract 0 most
where
  collect (p : Expr) : StateM (Array Expr × Hence.Core.Tactic.ExprSet) Unit := do
    if (← get).2.contains p then return
    modify fun (out,seen) => (match whole? p with | some q => if out.contains q then out else out.push q | none => out,seen.insert p)
    match p with
    | .app f a => collect f; collect a
    | .mdata _ a => collect a
    | _ => return
  /-- `n/d` for `n/d` itself and for its high word. -/
  whole? (e : Expr) : Option Expr := do
    if e.hasLooseBVars then failure
    let (n,m) ← Core.Tactic.bin? e ``HDiv.hDiv
    if let some (a,b) := Core.Tactic.bin? m ``HMul.hMul then
      let one := (Core.Tactic.lit? a).isSome
      if one || (Core.Tactic.lit? b).isSome then
        let q := mkNatDiv n (if one then b else a)
        return ← if Core.Tactic.isShare q then some q else none
    if Core.Tactic.isShare e then some e else none

/-- Gives the numbers names, each with its definition. -/
private def namedAs (found : Array Expr) (g : MVarId) : MetaM MVarId := do
  let mut g := g
  for e in found do
    if hence.core.steps.get (← getOptions) then g.withContext do say m!"    a name for {e}"
    g ← g.withContext do
      let target ← instantiateMVars (← g.getType)
      let type ← withLocalDeclD `quotient (mkConst ``Nat) fun q => do
        withLocalDeclD `named (mkNatEq q e) fun h => mkForallFVars #[q,h] target
      let new ← mkFreshExprSyntheticOpaqueMVar type (← g.getTag)
      g.assign (mkApp2 new e (← mkEqRefl e))
      return (← new.mvarId!.introNP 2).2
  return g

/-- The last attempt at a condition that nothing has decided: with names for the quotients by unknown numbers. The names
come from the normal form, where the code's division has its value. A condition without such a quotient fails as before,
and so does one that numbers refute. The report is about the facts as they were. -/
private def withQuotients (g : MVarId) (first : TacticM Unit) (next : MVarId → TacticM Unit) : TacticM Unit := do
  let plain ← saveState
  tryCatchRuntimeEx first fun e => do
    if e.isInterrupt || !e.isRuntime && Blame.hasExample e.toMessageData then throw e
    plain.restore
    let effort := (← readThe Core.Context).maxHeartbeats
    let run : TacticM Bool := do
      let some short ← condensed g | return true
      let found ← quotients short g
      if found.isEmpty then return false
      plain.restore
      let named ← namedAs found g
      withTheReader Core.Context (fun c => {c with options := hence.core.quotients.set c.options true}) do
        let some short ← stage "names" <| condensed named | return true
        next short
        return true
    let done ← tryCatchRuntimeEx (withTheReader Core.Context ({· with maxHeartbeats := effort}) <| withCurrHeartbeats run)
      fun e' => if e'.isInterrupt then throw e' else return false
    unless done do throw e

/-- Replaces the method by its cases, names the unknowns and follows them. The goal lies behind one step
for every fact of the path, and each case behind several for every word. Lean keeps a copy of the whole
proof for each step, so both are theorems of their own. -/
private def cases_ (k : Known) (goal : MVarId) (wf σ valid s : FVarId) (later free : Option FVarId := none) :
    TacticM Unit :=
  Core.Tactic.Seal.part goal fun g => do
  let g ← g.withContext do
    let r ← g.rewrite (← g.getType) (.const k.flow [])
    g.replaceTargetEq r.eNew r.eqProof
  let g ← stage "answers" <| answers g
  let first := s
  let (g,valid,s) ← match later with | some h => later_ k g σ h valid s | none => pure (g,valid,s)
  -- what the statement says about locks and later tables is used up, the arithmetic does not need it
  let g ← match later with | some h => g.tryClear h | none => pure g
  let g ← strings k g
  let g ← clearRewrites g
  let g ← stage "nameAtoms" <| nameAtoms k.inputs k.start g wf σ (← k.funds) k.texts.isSome (passes := ← k.passes)
  let g ← stage "pinned" <| pinned g
  after k g fun g => do
  let some g ← stage "backing" <| backing k g s | return
  let some (g,_) ← stage "invariants" <| invariants k g (.fvar valid) (.fvar s) (← mentioned g s) | return
  let g? ← match free with
    | some free => stage "limits" <| limited k g (rests free) first
    | none => pure (some g)
  let some g := g? | return
  -- no use of the limits is left, and the arithmetic does not need them
  let g ← match free with | some h => g.tryClear h | none => pure g
  numbered g valid s fun g valid s => Core.Tactic.Seal.part g fun g => do
    let some g ← entries k g (.fvar valid) | return
    let alone := fun (g : MVarId) (valid s : FVarId) => condensedBy g fun plain g short => do
      let ready ← saveState
      let effort := (← readThe Core.Context).maxHeartbeats
      -- The normal form makes most long paths easier and a few harder. A path that ends at its budget gets
      -- half of it for the facts as they were, and then three times as much for the normal form. One that ends at the
      -- depth of its terms would end there again, whatever its budget is, so the same facts are not tried twice.
      -- Before that comes an attempt in which words keep their names while their values are choices. It decides some
      -- paths that nothing else does, and it loses others. It needs a normal form of its own: in the first one the
      -- choices are written out.
      -- The normal form can say less than the facts did, such as when it has used a test to simplify that same test. So a
      -- counterexample to it is not one to the path yet: the facts as they were get one attempt, and only what they
      -- are false for ends the search. The report stays the one about the normal form.
      -- A search that ends before its budget without a counterexample has not decided anything either, so the facts as
      -- they were get their turn as well. More of the same budget would not help it. If nothing proves the path, the
      -- report is about what that search left open.
      -- The bounds of caps come late, and only if an attempt has met a cap: they lead the search another way, which is far
      -- longer for some paths. What proves the path without them stays as cheap as it is. The normal form is the one that
      -- was found without them. With them the first of two long divisions can end so early that the second one is no
      -- longer recognized, and then its steps are in all facts.
      let rec tries (deep ended : Option MVarId) (refuted : Bool) (last : Option Exception) : List Attempt → TacticM Unit
        | [] => do if let some e := last then throw e
        | a :: rest => do
          let met := (← (← Core.Tactic.Undecided.store).get).capped
          let vain := if refuted then a.names || a.caps || a.short else
            if a.caps then !met else deep == some a.goal || ended == some a.goal && !a.names
          if vain then return ← tries deep ended refuted last rest
          a.state.restore
          let g := a.goal
          let with_ (c : Core.Context) : Core.Context := {c with
            maxHeartbeats := a.effort, options :=
              let options := if a.names then hence.core.names.set c.options true else c.options
              if a.caps then hence.core.caps.set options true else options}
          tryCatchRuntimeEx (withTheReader Core.Context with_ <|
              withCurrHeartbeats <| if a.names then condensedBy g fun _ g short =>
                  if short == g then follow k g valid s else followShort k short valid s
                else if a.short then followShort k g valid s else follow k g valid s) fun e => do
            if e.isInterrupt then throw e
            let example_ := !e.isRuntime && Blame.hasExample e.toMessageData
            if example_ && !a.short then throw ((last.filter fun _ => refuted).getD e)
            if hence.core.steps.get (← getOptions) then say m!"    an attempt ended: {e.toMessageData}"
            -- What ended with the bounds of caps says nothing about the same facts without them.
            if e.isRuntime then
              tries (if e.isMaxRecDepth && !a.caps then some g else deep) ended refuted (if last.any (!·.isRuntime) then last else some e) rest
            else tries deep (if a.caps then ended else some g) (refuted || example_) (some <| (last.filter (!·.isRuntime)).getD e) rest
      -- a normal form that was not found must not cost the path its own effort
      if short == g then return ← tries none none false none [{state := ready, goal := g, effort},{state := ready, goal := g, effort, caps := true}]
      let first : Attempt := {state := ready, goal := short, effort, short := true}
      let last := if hence.core.patient.get (← getOptions) then [{first with effort := 3*effort}] else []
      tries none none false none ([first,{state := plain, goal := g, effort := effort/2},{state := plain, goal := g, effort, names := true},
        {first with caps := true}] ++ last)
    -- What nothing has decided gets one more attempt, with names for its quotients.
    let alone := fun (g : MVarId) (valid s : FVarId) => withQuotients g (alone g valid s) (followShort k · valid s)
    if (← choosing g).isEmpty then return ← alone g valid s
    -- To find the normal form takes longer than all that comes after it, and it is the same for every number of such
    -- an unknown. So the numbers share one. Whatever is open then is tried with a form for each number of its own.
    let each := fun (g : MVarId) next => numbered g valid s (choices := true) fun g valid s =>
      Core.Tactic.Seal.part g fun g => next g valid s
    let saved ← saveState
    tryCatchRuntimeEx (condensedBy g fun _ g short => if short == g then each g alone else each short (followShort k · · ·)) fun e => do
      if e.isInterrupt then throw e
      if hence.core.steps.get (← getOptions) then say m!"    the shared normal form does not do: {e.toMessageData}"
      saved.restore
      each g alone

/-- Adds the bound of the block time that the package declares. `ticks` proves `P.Ticks` of it. -/
private def clocked (k : Known) (g : MVarId) (ticks : MetaM Expr) : MetaM MVarId := do
  let some n := k.clock | return g
  let (_,g) ← note g (← g.withContext do
    let ticks ← ticks
    let time := (← instantiateMVars (← inferType ticks)).appArg!
    mkExpectedTypeHint (mkApp2 ticks (mkNatLit n) (← mkEqRefl (← mkAppM ``Option.some #[mkNatLit n])))
      (← mkAppM ``LT.lt #[time,mkNatLit (2^n)])) `clock
  return g

/-- What is known about the contract's ether: at entry it covered the tables without what this call paid, and `spent` says what
the calls of the path left. Both are facts from here on. -/
private def spending (k : Known) (g : MVarId) (reads : Array Expr) (free spent : FVarId) : MetaM (Option MVarId) := do
  let (_,g) ← note g (← g.withContext <| mkAppM ``Package.Free.backs #[.fvar free]) `backed
  let proof ← g.withContext do mkAppM ``Exec.Leaf.Spends.known #[.fvar spent,← k.owed]
  let (h,g) ← note g proof `backed
  let some (h,g) ← simpFact (← g.clear spent) h false ([k.leaf,k.low,``Exec.Spent,``Exec.newest,``Exec.Leaf.past,``List.tail,``Exec.shut_only,``Exec.open_only] ++ heard_) reads
    | return none
  let left ← g.withContext do instantiateMVars (← h.getType)
  if (left.find? (·.isAppOf ``Exec.Spent)).isSome then throwError "what the calls left of the ether{indentExpr left}"
  scatter g h `backed

/-- One path of one method. -/
def path (k : Known) (g : MVarId) : TacticM Unit := do
  let (xs,g) ← g.introN 10 [`H,`σ,`s,`wf,`valid,`path,`eqs,`free,`later,`spent]
  closed g fun g => do
  let #[_,σ,s,wf,valid,path,eqs,free,later,spent] := xs | throwError "the condition has no path"
  let g ← if k.spec.owes.isNone then g.clear spent else pure g
  let g ← clocked k g (mkAppM ``Package.Free.tick #[.fvar free])
  let (path,g) ← if k.offers then pure (path,g) else do
    let (answered,g) ← g.intro `answered
    if !k.quits then pure (path,← g.clear answered) else
      let both ← g.withContext do
        let quits := (← whnf (← answered.getType)).bindingDomain!
        mkAppM ``And.intro #[.app (.fvar answered) (← mkExpectedTypeHint (← mkEqRefl (.const ``Bool.true [])) quits),.fvar path]
      let (both,g) ← note g both `path
      pure (both,← g.tryClear path)
  let more ← match k.guard with
    | none => pure #[]
    | some n => g.withContext do
      let e := toExpr n
      let slot ← mkEq (mkApp3 (.const ``Exec.Val.tstore []) (.fvar σ) (mkNatLit 0) e) (mkNatLit 0)
      let mem := mkApp2 (← mkAppM ``Package.Free.opens #[.fvar free]) e (← mkEqRefl (← mkAppM ``Option.some #[e]))
      pure #[← mkExpectedTypeHint (← mkAppM ``List.eq_of_mem_singleton #[mem]) slot]
  let some (g,reads) ← stage "prepare" <| prepare k g path eqs more | return
  let some g ← if k.spec.owes.isNone then pure (some g) else spending k g reads free spent | return
  let short := [``Exec.least,k.method,``Abi.words,``Spec.flat,``Abi.Wire.words] ++ inputs_
  let lie := ``Abi.inside :: short
  let long := fun (g : MVarId) => do
    if let some g ← simpGoal g true lie then for g in ← pieces g do arith (← nameAtoms k.inputs k.start g wf σ (← k.funds) k.texts.isSome (passes := ← k.passes))
  -- the strings among the arguments lie inside of the calldata
  let given := fun (g : MVarId) => do
    let (h,g) ← g.intro `long
    let some (h,g) ← simpFact g h true short | return none
    scatter g h
  if k.offers && k.texts.isSome then
    let (sent :: is :: gas :: open_ :: old :: hs :: tables :: rs :: rest) ← g.applyConst ``Exec.offers_written | throwError "offered"
    sent.refl
    let rest ← covering k rest (normal k reads)
    for g in [is,gas,open_,old,hs,tables,rs] do normal k reads g
    let [size,agree] ← rest.filterM fun g => return !(← g.isAssigned) | throwError "offered"
    long size
    let some agree ← given agree | return
    return ← cases_ k (← agree.tryClear free) wf σ valid s later
  if k.offers then
    let part := !k.computed.isEmpty
    let (sent :: is :: gas :: open_ :: old :: hs :: tables :: rs :: single :: rest) ←
      g.applyConst (if part then ``Exec.offered_computed else ``Exec.asks_offered) | throwError "offered"
    sent.refl; single.refl
    let rest ← covering k rest (normal k reads)
    for g in [is,gas,open_,old,hs,tables,rs] do normal k reads g
    let (agree,size) ← ending k part rest
    long size
    return ← cases_ k (← agree.tryClear free) wf σ valid s later
  match k.kind with
  | .fault =>
    let saved ← saveState
    let [kind,size,ro,view] ← g.applyConst ``Exec.asks_fault | throwError "fault"
    if ← withReducible ro.assumptionCore then
      kind.refl; view.refl
      long size
    else
      -- The code comes to INVALID, and it has to be exactly where the source fails with this reason. A source without the
      -- reason leaves only a path that is impossible, such as the test of a divisor that cannot be zero.
      saved.restore
      let (kind :: old :: hs :: rest) ← g.applyConst ``Exec.asks_invalid | throwError "invalid"
      kind.refl
      for g in [old,hs] do stage "normal" <| normal k reads g
      let [size,fails] ← rest.filterM fun g => return !(← g.isAssigned) && !(← g.getType).isConst | throwError "invalid"
      stage "long" <| long size
      let some fails ← given fails | return
      let (other,fails) ← fails.intro `other
      cases_ k (← fails.tryClear other) wf σ valid s later free
  | .reverted =>
    let (kind :: is :: old :: hs :: rest) ← g.applyConst ``Exec.asks_reverted | throwError "reverted"
    kind.refl
    for g in [is,old,hs] do stage "normal" <| normal k reads g
    let [empty,fails] ← rest.filterM fun g => return !(← g.isAssigned) && !(← g.getType).isConst
      | throwError "reverted"
    let (h,empty) ← empty.intro `few
    -- without data nothing is owed, with data the calldata is long enough
    if let [empty] ← compute empty then
      if let some (_,g) ← simpFact empty h true lie then
        arith (← nameAtoms k.inputs k.start (← g.exfalso) wf σ (← k.funds) k.texts.isSome (passes := ← k.passes))
    let (h,fails) ← fails.intro `long
    let some (h,fails) ← simpFact fails h true short | return
    let some fails ← if k.texts.isSome then scatter fails h else pure (some fails) | return
    let (other,fails) ← fails.intro `other
    cases_ k (← fails.tryClear other) wf σ valid s later free
  | .returned =>
    if k.texts.isSome then
      let (kind :: is :: old :: hs :: tables :: ls :: rs :: rest) ← g.applyConst ``Exec.asks_written | throwError "returned"
      kind.refl
      let rest ← covering k rest (normal k reads)
      for g in [is,old,hs,tables,ls,rs] do stage "normal" <| normal k reads g
      let [size,agree] ← rest.filterM fun g => return !(← g.isAssigned) | throwError "returned"
      stage "long" <| long size
      let some agree ← given agree | return
      let (other,agree) ← agree.intro `other
      return ← cases_ k (← agree.tryClear other) wf σ valid s later free
    let part := !k.computed.isEmpty
    let (kind :: is :: old :: hs :: tables :: ls :: rs :: single :: rest) ←
      g.applyConst (if part then ``Exec.asks_computed else ``Exec.asks_returned) | throwError "returned"
    kind.refl; single.refl
    let rest ← covering k rest (normal k reads)
    for g in [is,old,hs,tables,ls,rs] do stage "normal" <| normal k reads g
    let (agree,size) ← ending k part rest
    stage "long" <| long size
    let (other,agree) ← agree.intro `other
    cases_ k (← agree.tryClear other) wf σ valid s later free

/-- A path that contradicts the invariants. -/
def barred (k : Known) (g : MVarId) : TacticM Unit := do
  let (xs,g) ← g.introN 8 [`H,`σ,`s,`wf,`valid,`path,`eqs,`free]
  let #[_,σ,s,wf,valid,path,eqs,free] := xs | throwError "the condition has no path"
  let some (g,_) ← prepare k (← g.tryClear free) path eqs | return
  let g ← nameAtoms k.inputs k.start g wf σ (← k.funds) k.texts.isSome (passes := ← k.passes)
  let some (g,_) ← invariants k g (.fvar valid) (.fvar s) (← mentioned g s) | return
  let some g ← entries k g (.fvar valid) | return
  arith g

/-- The words that the constraint of a solver is made of. No round changes them. -/
private def coefficients (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := [e]
  let mut inside := false
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if e.isAppOfArity ``Math.Convex.mk 3 then
      out := out ++ e.getAppArgs
      inside := true
    else match e with
      | .app f a => todo := f :: a :: todo
      | .lam _ _ b _ | .mdata _ b => todo := b :: todo
      | _ => pure ()
  return if inside then out else #[]

private def variablesOf (es : Array Expr) : Core.Tactic.VarSet :=
  es.foldl (fun out e => (collectFVars {} e).fvarIds.foldl (·.insert ·) out) {}

/-- Splits `(own ∧ main) ∧ rank` into `(main ∧ rank) ∧ own'` and the parts of `own` that speak only
about the coefficients. -/
private def settled (g : MVarId) (law rank : Expr) : MetaM (MVarId × List MVarId) := g.withContext do
  let_expr And own main := law | throwError "one condition"
  unless main.isAppOf ``Math.Top || Core.Tactic.isLoopLaw main do throwError "no solver"
  let known := variablesOf (coefficients main)
  let fixed := fun (e : Expr) => known.size > 0 && (collectFVars {} e).fvarIds.all known.contains && e.hasFVar
  let rec parts : Expr → List Expr
    | .app (.app (.const ``And _) a) b => parts a ++ parts b
    | e => [e]
  let left := (parts own).filter (!fixed ·)
  let core := mkAnd main rank
  let goal := left.foldl mkAnd core
  let new ← mkFreshExprSyntheticOpaqueMVar goal
  -- the proofs of the parts that stay, the last one outermost
  let mut (proofs,here,type) := (#[],new,goal)
  for p in left.reverse do
    let_expr And rest _ := type | throwError "parts"
    proofs := proofs.push (p,mkApp3 (.const ``And.right []) rest p here)
    (here,type) := (mkApp3 (.const ``And.left []) rest p here,rest)
  let mut later := []
  for p in parts own do
    if fixed p then
      let m ← mkFreshExprSyntheticOpaqueMVar p
      later := later ++ [m.mvarId!]
      proofs := proofs.push (p,m)
  let known := proofs
  let rec build (e : Expr) : MetaM Expr := do
    if let .app (.app (.const ``And _) a) b := e then
      return mkApp4 (.const ``And.intro []) a b (← build a) (← build b)
    let some (_,h) := known.find? (·.1 == e) | throwError "parts"
    return h
  let first ← build own
  let second := mkApp3 (.const ``And.left []) main rank here
  g.assign <| mkApp4 (.const ``And.intro []) law rank (mkApp4 (.const ``And.intro []) own main first second)
    (mkApp3 (.const ``And.right []) main rank here)
  return (new.mvarId!,later)

/-- The numbers that a goal is computed from, in the order of the search. -/
private def behind (start : Array Expr) (names : Array (Expr × Expr × FVarId)) : MetaM (Array Expr) := do
  let mut out := start
  let mut i := 0
  while i < out.size do
    if let some (_,t,_) := names.find? (·.1 == out[i]!) then
      for x in ← numbers t do unless out.contains x do out := out.push x
    i := i+1
  return out

/-- The coefficients of a solver as numbers of which only the size is known. Their definitions are
long, and a round needs them only if its code computes the slope from the same numbers. The code has tested where the
first loop starts, so the tests and a bound say enough about that number: it may be the result of an earlier solver from
which the coefficients are computed as well. -/
private def opaque_ (g : MVarId) (start := false) : MetaM (Option MVarId) := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let cs := coefficients goal
  let names := namesOf (← factsOf)
  let mut own := #[]
  for c in cs do own ← numbers c own
  let others := (← numbers goal).filter (!own.contains ·)
  let sources := (← behind own names).filter (!own.contains ·)
  let related (xs : Array Expr) := return (← behind xs (names.filter fun (x,_,_) => !own.contains x)).any sources.contains
  let mut first : Array Expr := #[]
  if ← related others then
    unless start do return none
    let facts ← factsOf
    first := others.filter fun x => x.isFVar && facts.any fun (_,t) => bounds t x
    if first.isEmpty || (← related (others.filter (!first.contains ·))) then return none
  let hits ← IO.mkRef (#[] : Array Expr)
  for c in cs do
    c.forEach' fun e => do
      if e.hasLooseBVars || !e.hasFVar then return true
      if e.isAppOfArity ``HMod.hMod 6 && (e.getArg! 5).nat?.any (0 < ·) then
        unless (← hits.get).contains e do hits.modify (·.push e)
        return false
      return true
  let words ← hits.get
  let mut g := g
  for w in words do
    let m := w.getArg! 5
    let pos ← mkDecideProof (mkNatLT (mkNatLit 0) m)
    let (_,g') ← g.note `size (mkApp3 (.const ``Nat.mod_lt []) (w.getArg! 4) m pos) (mkNatLT w m)
    g := g'
  g ← g.withContext do
    let hyps := (← factsOf).filterMap fun (h,t) => if words.any (·.occurs t) then some h else none
    if words.isEmpty then return g
    return (← g.generalizeHyp (words.map fun w => {expr := w, xName? := `coefficient}) hyps).2.2
  g.withContext do
    let known := variablesOf (coefficients (← instantiateMVars (← g.getType)))
    let mut (new,dropped) := (g,false)
    for (h,t) in (← factsOf).reverse do
      let some (_,a,b) := t.eq? | continue
      let names := fun (x y : Expr) => x.isFVar && (known.contains x.fvarId! || first.contains x) && y.hasFVar && !y.isFVar
      if names a b || names b a then
        new ← new.tryClear h
        dropped := true
    return if dropped || !words.isEmpty then some new else none

/-- The ends of a search over an interval are ordered, and the upper one has a bound. In its invariant this stands
together with the question that the search answers and all numbers in it. As facts of their own the two are light. -/
private def ends (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    for (inv,order,within) in [(``Math.Octave.Inv,``Math.Octave.Inv.order,``Math.Octave.Inv.within),
        (``Math.Halving.Inv,``Math.Halving.Inv.order,``Math.Halving.Inv.within)] do
      if t.isAppOfArity inv 4 then
        for rule in [order,within] do g := (← note g (← mkAppM rule #[d.toExpr]) `range).2
  return g

private def conjunction (ps : List Expr) : Expr := ps.dropLast.foldr mkAnd (ps.getLastD (mkConst ``True))

/-- The parts of a proposition with their proofs. -/
private partial def projections (p proof : Expr) : List (Expr × Expr) :=
  match p with
  | .app (.app (.const ``And _) a) b =>
    projections a (mkApp3 (mkConst ``And.left) a b proof) ++ projections b (mkApp3 (mkConst ``And.right) a b proof)
  | _ => [(p,proof)]

/-- Literals that bound something in these facts: first the greatest one that is no power of two, then the next power
of two, which mostly is the size of a type. -/
private def limits (facts : Array Expr) : List Nat :=
  let all := facts.foldl (init := (#[] : Array Nat)) fun out t => Id.run do
    let mut out := out
    for r in [``LT.lt,``LE.le] do
      for e in (Core.Tactic.heads (fun e => (Core.Tactic.rel? e r).isSome) t).toArray do
        let some (a,b) := Core.Tactic.rel? e r | continue
        for n in [a,b].filterMap Core.Tactic.lit? do
          if 1 < n && n < 2^255 && !out.contains n then out := out.push n
    return out
  let power (n : Nat) := 2^n.log2 == n
  let first := (all.filter (!power ·)).foldl max 0
  let next := (all.filter fun n => power n && first < n).foldl (fun m n => if m = 0 then n else min m n) 0
  [first,next].filter (0 < ·)

/-- Bounds for the choices behind the sizes `goal`, as facts. The sizes are products of them, see `choice`. Those with
the same numbers behind them come together, because most of the work is to read the facts. -/
private def choicesFirst (g : MVarId) (goal : Expr) : TacticM MVarId := g.withContext do
  let facts ← factsOf
  let mut equations : Array (Expr × Expr × Array Expr) := #[]
  for (_,t) in facts do
    let some (_,a,b) := t.eq? | continue
    if a.isFVar then equations := equations.push (a,b,← numbers b)
    else if b.isFVar then equations := equations.push (b,a,← numbers a)
  let behind (xs : Array Expr) : Array Expr := Id.run do
    let mut near := xs
    for _ in equations do
      let before := near.size
      for (x,_,ys) in equations.reverse do
        if near.contains x then near := ys.foldl (fun near y => if near.contains y then near else near.push y) near
      if near.size = before then break
    return near
  let used := behind (← numbers goal)
  let mut groups : Array (Array Expr × Array Expr) := #[]
  for (x,e,xs) in equations do
    unless used.contains x && (← choice e) && !facts.any (fun (_,t) => bounds t x) do continue
    let own := behind xs
    match groups.findIdx? fun (_,ys) => ys.size = own.size && ys.all own.contains with
    | some i => groups := groups.modify i fun (vs,ys) => if vs.contains x then (vs,ys) else (vs.push x,ys)
    | none => groups := groups.push (#[x],own)
  let effort := (← readThe Core.Context).maxHeartbeats
  let mut g := g
  for (vs,own) in groups do
    let mut near := #[]
    for (_,t) in facts do if (← numbers t).any own.contains then near := near.push t
    let limits := limits near
    let low (v : Expr) := mkNatLE (mkNatLit 1) v
    let up (n : Nat) (v : Expr) := mkNatLE v (mkNatLit n)
    let attempts := limits.take 1 |>.flatMap (fun n => [vs.toList.flatMap fun v => [low v,up n v],vs.toList.map (up n)])
    for ps in attempts ++ (limits.drop 1).map fun n => vs.toList.map (up n) do
      let all := conjunction ps
      let m ← g.withContext <| mkFreshExprSyntheticOpaqueMVar all
      let saved ← saveState
      let ok ← tryCatchRuntimeEx (do
          withTheReader Core.Context ({· with maxHeartbeats := effort/8}) <| separately <| arith m.mvarId! (own := true)
          return true) fun e => do
        if e.isInterrupt then throw e
        return false
      unless ok do saved.restore; continue
      let (h,g') ← (← g.assert `choices all (← instantiateMVars m)).intro1P
      g := g'
      for (p,proof) in projections all (mkFVar h) do g := (← (← g.assert `choice p proof).intro1P).2
      if ps.length > 1 then g ← g.tryClear h
      break
  return g

/-- When the loop of a solver starts, the bounds in its law come first, and what follows may use them. In a
round the context has them already. -/
private def boundsFirst (g : MVarId) (law rank : Expr) : TacticM MVarId := do
  let mut g := g
  let bounds := (Core.Tactic.members law).dropLast
  if rank.isAppOf ``LE.le && !bounds.isEmpty then
    -- the bounds of one number together, see `oneNumber`
    let mut groups : List (List Expr) := []
    for p in bounds.reverse do
      if let (q :: more) :: rest := groups then
        if ← g.withContext <| oneNumber (mkAnd p q) then
          groups := (p :: q :: more) :: rest
          continue
      groups := [p] :: groups
    let all := conjunction (groups.map conjunction)
    g ← stage "choicesFirst" <| choicesFirst g all
    let m ← g.withContext <| mkFreshExprSyntheticOpaqueMVar all
    arith m.mvarId! (sizes := true)
    let (h,g') ← (← g.assert `bounds all (← instantiateMVars m)).intro1P
    g := g'
    if bounds.length > 1 then
      for (p,proof) in projections all (mkFVar h) do g := (← (← g.assert `bound p proof).intro1P).2
      g ← g.tryClear h
  Core.Tactic.withoutKnown g

/-- The law of a head and the size of its rank, from facts about numbers. A condition that several callers
share gets less effort: if it stays open, every caller proves its own with more facts. A search that finds
nothing uses all that it gets, and no method starts before it ends. -/
private def owes (g : MVarId) (shared := false) : TacticM Unit := do
  let effort := (← readThe Core.Context).maxHeartbeats
  -- An attempt with an effort of its own does not use up that of the path. The last one may take three times as
  -- much, and what it finds would be lost if the path counted it.
  let within (most : Nat) (g : MVarId) (behind := false) : TacticM Unit :=
    withTheReader Core.Context ({· with maxHeartbeats := most}) <| separately <| arith g behind
  let once (g : MVarId) := if shared then within (effort/2) g else arith g
  -- a bound without unknowns is decided
  let goal ← instantiateMVars (← g.getType)
  let_expr And law rank := goal | once g
  let g ← if Core.Tactic.ofSolver law then stage "boundsFirst" <| do boundsFirst (← ends g) law rank else pure g
  let_expr And law rank := ← instantiateMVars (← g.getType) | once g
  -- the start of a solver has the same condition with a rank that is a number
  if !rank.hasFVar && !Core.Tactic.ofSolver law then
    for g in ← g.applyConst ``And.intro do once g
  else
    let (g,sizes) ← try settled g law rank catch _ => pure (g,[])
    for g in sizes do
      unless ← withReducible g.assumptionCore do once g
    -- `opaque_` assigns the goal, so the second attempt needs the state before it
    let saved ← saveState
    if let some short ← stage "opaque" <| opaque_ g (start := rank.isAppOf ``LE.le) then
      -- What the round needs is behind the goal now, so the facts there get all of this part.
      let run := do within (effort/4) short (behind := true); return true
      if ← tryCatchRuntimeEx run fun e => do
          if e.isInterrupt then throw e
          say m!"    with opaque coefficients: {e.toMessageData}"
          return false
        then return
      saved.restore
    -- There is no other attempt after this one, and a round of a solver needs more than most paths.
    let most := if hence.core.patient.get (← getOptions) then 3*effort else effort
    within (if shared then effort/2 else most) g

/-- Runs `find`, and once more with the bounds of caps if it ends undecided and has met a cap, as `cases_` does for a
path. The report is about what the first run left open. -/
private def capsLast (find : TacticM Unit) : TacticM Unit := do
  let saved ← saveState
  let vain (e : Exception) := e.isInterrupt || !e.isRuntime && Blame.hasExample e.toMessageData
  tryCatchRuntimeEx find fun e => do
    if vain e || !(← (← Core.Tactic.Undecided.store).get).capped then throw e
    if hence.core.steps.get (← getOptions) then say m!"    ended without the bounds of caps: {e.toMessageData}"
    saved.restore
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => {c with options := hence.core.caps.set c.options true}) <|
        withCurrHeartbeats find) fun e' => throw (if vain e' then e' else e)

/-- Runs `find`, and once more with words that keep their names while their values are choices if it ends without a
counterexample, as `cases_` does for a path. At the start of a solver a bound can depend on a word that the code has
capped or chosen: with the choice written out everywhere, the search for the bound can use up the effort of the path.
The report is about what the first run left open. -/
private def namesLast (find : TacticM Unit) : TacticM Unit := do
  if hence.core.names.get (← getOptions) then return ← find
  let saved ← saveState
  let vain (e : Exception) := e.isInterrupt || !e.isRuntime && Blame.hasExample e.toMessageData
  tryCatchRuntimeEx find fun e => do
    if vain e then throw e
    if hence.core.steps.get (← getOptions) then say m!"    ended without names for choices: {e.toMessageData}"
    saved.restore
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => {c with options := hence.core.names.set c.options true}) <|
        withCurrHeartbeats find) fun e' => throw (if vain e' then e' else e)

/-- The same with names for quotients at the end. A round has its own names for what its solver works with. -/
private def owing (g : MVarId) (shared := false) : TacticM Unit := do
  if Core.Tactic.aboutLoop (← instantiateMVars (← g.getType)) then return ← owes g shared
  withQuotients g (owes g shared) (owes · shared)

/-- Runs `find`. If it ends undecided while a key can still be one of several numbers, each number gets a run of its own: the
rules of an enum are facts about the entries 0 and 1 and say nothing about entry `k`. A search at the end of its budget is not
repeated, since it would cost as much for each number. -/
private def numbersLast (g : MVarId) (valid s : FVarId) (find : MVarId → TacticM Unit) : TacticM Unit := do
  let saved ← saveState
  tryCatchRuntimeEx (find g) fun e => do
    if e.isInterrupt || e.isRuntime || Blame.hasExample e.toMessageData then throw e
    saved.restore
    if (← numberOf g s).isNone then throw e
    if hence.core.steps.get (← getOptions) then say m!"    ended while a key has several numbers: {e.toMessageData}"
    withCurrHeartbeats <| numbered g valid s fun g _ _ => find g

/-- One arrival at the head of a loop, or the bounds of the arguments at a call of a library. -/
def arrival (k : Known) (bounds := false) (g : MVarId) : TacticM Unit := do
  let (xs,g) ← g.introN 8 [`H,`σ,`s,`wf,`valid,`path,`eqs,`free]
  let #[_,σ,s,wf,valid,path,eqs,free] := xs | throwError "the condition has no path"
  let g ← clocked k g (mkAppM ``Package.Free.tick #[.fvar free])
  let some (g,reads) ← stage "prepare" <| prepare k g path eqs | return
  let some g ← simpGoal g false ([k.leaf] ++ facts_ ++ laws_) reads | return
  let g ← clearRewrites g
  let g ← stage "nameAtoms" <| nameAtoms k.inputs k.start g wf σ (← k.funds) k.texts.isSome (passes := ← k.passes)
  let some (g,_) ← stage "invariants" <| invariants k g (.fvar valid) (.fvar s) (← mentioned g s) | return
  let some g ← limited k g (rests free) s | return
  let some g ← entries k g (.fvar valid) | return
  namesLast <| numbersLast g valid s fun g => capsLast <| if bounds then arith g else owing g

/-- What a function owes at a loop or a join, whatever its arguments are. -/
def always (k : Known) (g : MVarId) : TacticM Unit := do
  let (xs,g) ← g.introN 4 [`H,`σ,`wf,`path]
  let #[_,σ,wf,path] := xs | throwError "the condition has no path"
  let some (g,reads) ← prepareWords k g path | return
  let some g ← simpGoal g false ([k.leaf] ++ facts_ ++ laws_) reads | return
  owing (← nameAtoms [] 0 g wf σ (shared := true)) (shared := true)

/-- One path of the initcode. -/
def founding (k : Known) (g : MVarId) : TacticM Unit := do
  let (xs,g) ← g.introN 8 [`H,`σ,`wf,`path,`eqs,`ro,`size,`tick]
  let #[_,σ,wf,path,eqs,ro,size,tick] := xs | throwError "the condition has no path"
  let g ← clocked k g (pure (.fvar tick))
  let g ← g.tryClear tick
  let some (g,reads) ← prepare k g path eqs #[.fvar ro,.fvar size] | return
  let short := [``Exec.Scant,``Exec.ample,``Exec.supplied,``Exec.behind,``Spec.flat,``Abi.words,``Abi.Wire.words] ++ inputs_
  let lie := ``Abi.inside :: short
  let long := fun (g : MVarId) => do
    if let some g ← simpGoal g true lie then for g in ← pieces g do arith (← nameAtoms k.inputs k.start g wf σ (← k.funds) k.texts.isSome (passes := ← k.passes))
  -- the bytes behind the initcode are long enough, and the strings lie inside of them
  let given := fun (g : MVarId) => do
    let (h,g) ← g.intro `long
    let some (h,g) ← simpFact g h true short | return none
    scatter g h
  match k.kind with
  | .fault => arith (← nameAtoms k.inputs k.start (← g.exfalso) wf σ (← k.funds) k.texts.isSome (passes := ← k.passes))
  | .reverted =>
    let (kind :: is :: rest) ← g.applyConst ``Exec.founds_reverted | throwError "reverted"
    kind.refl; normal k reads is
    let [empty,fails] ← rest.filterM fun g => return !(← g.isAssigned) && !(← g.getType).isConst
      | throwError "reverted"
    let (h,empty) ← empty.intro `few
    -- without data nothing is owed, with data the arguments are complete
    if let [empty] ← compute empty then
      if let some (_,g) ← simpFact empty h true lie then
        arith (← nameAtoms k.inputs k.start (← g.exfalso) wf σ (← k.funds) k.texts.isSome (passes := ← k.passes))
    let some fails ← given fails | return
    start fails wf σ
  | .returned =>
    if k.texts.isSome then
      let (kind :: ls :: rs :: rest) ← g.applyConst ``Exec.founds_written | throwError "returned"
      kind.refl
      let rest ← covering k rest (normal k reads)
      for g in [ls,rs] do normal k reads g
      let [size,agree] ← rest.filterM fun g => return !(← g.isAssigned) | throwError "returned"
      long size
      let some agree ← given agree | return
      return ← start agree wf σ
    let part := !k.computed.isEmpty
    let (kind :: ls :: rs :: single :: rest) ←
      g.applyConst (if part then ``Exec.founds_computed else ``Exec.founds_returned) | throwError "returned"
    kind.refl; single.refl
    let rest ← covering k rest (normal k reads)
    for g in [ls,rs] do normal k reads g
    let (agree,size) ← ending k part rest
    long size
    start agree wf σ
where
  start (g : MVarId) (wf σ : FVarId) : TacticM Unit := do
    let (xs,g) ← g.introN 3 [`other,`s,`blank]
    let #[_,s,blank] := xs | throwError "blank"
    cases_ k g wf σ blank s

/-- A path that no call takes. -/
def void (leaf : Name) (g : MVarId) : TacticM Unit := do
  let (xs,g) ← g.introN 4 [`H,`σ,`wf,`path]
  let #[_,σ,wf,path] := xs | throwError "void"
  let some (path,g) ← simpFact g path false ([``Exec.Sym.holds,leaf,``Exec.Fact.holds] ++ facts_) | return
  let some g ← scatter g path | return
  let g ← nameAtoms [] 0 g wf σ
  -- mostly the size of the calldata and the selector exclude each other, whatever happens later
  let input ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun a d =>
      if [`size,`selector].contains d.userName.eraseMacroScopes then a.push d.toExpr else a
  unless ← nowhere g input do arith g

/-! ### Reasons that cannot occur -/

/-- All entries `s t keys` in the goal and the context. -/
private def entriesOf (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let hits ← IO.mkRef (#[] : Array Expr)
  let visit := fun (e : Expr) => e.forEach fun e => do
    if !e.hasLooseBVars && e.isApp && e.getAppNumArgs == 2 && e.getAppFn.isFVar then
      if (← inferType e.getAppFn).isConstOf ``Spec.State then
        unless (← hits.get).contains e do hits.modify (·.push e)
  visit (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    unless d.isImplementationDetail do visit (← instantiateMVars d.type)
  hits.get

/-- That an entry with keys of the declared widths fits its word. -/
def word (k : Known) (stored : Expr) (t : String) (keys : Expr) : MetaM (Option Expr) := do
  let some (p,i,E) := k.homes.lookup t | do
    let some t := k.graves.find? (·.name == t) | return none
    let bs := toExpr (t.keys.map (·.bound))
    return some (← mkAppM ``Package.Stored.grave #[stored,toExpr t,bs,keys,← mkEqRefl (.const ``Bool.true []),← mkEqRefl bs])
  mkAppM ``Package.Stored.entry #[stored,toExpr (t,p),toExpr i,toExpr E,keys,
    ← mkEqRefl (← mkAppM ``Option.some #[toExpr (t,p)]),← mkEqRefl (toExpr true),
    ← mkEqRefl (← mkAppM ``Option.some #[toExpr E])]

/-- Entries fit their storage words. -/
private def words (k : Known) (g : MVarId) (stored : Expr) (only : Option FVarId := none) : MetaM (Option MVarId) := do
  let mut g := g
  for e in ← entriesOf g do
    if only.any (e.getAppFn != .fvar ·) then continue
    let .lit (.strVal t) := e.getArg! 0 | continue
    if let some n := k.spec.tables.findIdx? (·.name == t) then
      if let (some rule,some ks) := (← k.fact? (wordName · n),← g.withContext <| listLit? (e.getArg! 1)) then
        if ks.length == (k.spec.tables[n]?.map (·.keys.length)).getD 0 then
          let some g' ← noted g `word (.app (mkAppN (.app rule e.getAppFn) ks.toArray) stored) | return none
          g := g'
          continue
    let some proof ← g.withContext <| word k stored t (e.getArg! 1) | continue
    let (h,g') ← note g proof `word
    let some g' ← simplify g' h [``Storage.Entry.Admits,``Storage.Fits,``Spec.Inside] | return none
    g := g'
  return some g

/-- The equations that a condition is made of. -/
private partial def equations : Spec.Expr → List (Spec.Expr × Spec.Expr)
  | .op .eq x y => [(x,y)]
  | .ite c x (.lit 0) => equations c ++ equations x
  | _ => []

/-- How often a table occurs as a summand. `none` if it also occurs elsewhere. -/
private partial def summand (T : String) : Spec.Expr → Option Nat
  | .read t ks => if ks.any fun k => (tablesOf k).contains T then none else some (if t == T then 1 else 0)
  | .op .add x y => return (← summand T x) + (← summand T y)
  | e => if (tablesOf e).contains T then none else some 0

/-- Shows that the updates have a solution. An unknown takes what the sum of its
table or an equation leaves for it. -/
private partial def solvable (k : Known) (g : MVarId) (valid s : FVarId) : TacticM Unit := do
  let (us,xs) ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let us := t.appArg!.bindingBody!.getArg! 2
    let none_ ← mkListLit (← mkAppM ``Prod #[.const ``String [],← mkAppM ``Prod
      #[← mkAppM ``List #[.const ``Nat []],.const ``Nat []]]) []
    return (us,← placesOf us none_)
  if let some (a,b) ← undecided g xs then
    let (yes,no) ← g.byCases (← g.withContext <| mkEq a b)
    unless ← dead? no.mvarId do solvable k no.mvarId valid s
    unless ← dead? yes.mvarId do
      for symm in [false,true] do
        if let some (σ,y) ← observing? (substCore yes.mvarId yes.fvarId (symm := symm) (clearH := true)) then
          return ← solvable k y (σ.get valid).fvarId! (σ.get s).fvarId!
      throwError "cannot identify the keys {a} and {b}"
    return
  let some usl ← listLit? us | throwError "the updates are not a finite list"
  let some (g,totals) ← invariants k g (.fvar valid) (.fvar s) xs | return
  g.withContext do
  let open_ := fun (x : Expr × List Expr) => usl.any fun u =>
    u.getArg! 0 == x.1 && (u.getArg! 2).isAppOf ``Spec.Delta.solve &&
      ((u.getArg! 1).listLit?.map (·.2)) == some x.2
  let old := fun (x : Expr × List Expr) => return mkApp2 (.fvar s) x.1 (← natList x.2)
  let pair := fun (x : Expr × List Expr) (v : Expr) => do mkAppM ``Prod.mk #[x.1,← mkAppM ``Prod.mk #[← natList x.2,v]]
  let table := fun (ps : List Expr) => do
    mkAppM ``Spec.State.puts #[.fvar s,← mkListLit (← mkAppM ``Prod #[.const ``String [],← mkAppM ``Prod
      #[← mkAppM ``List #[.const ``Nat []],.const ``Nat []]]) ps]
  let mut known : List ((Expr × List Expr) × Expr) := []
  for x in xs do
    unless open_ x do
      let v ← mkAppM ``Spec.result #[← mkAppM ``Spec.deltas #[us,x.1,← natList x.2],← old x]
      known := known ++ [(x,(← simpTerm v true lists (← keyFacts g)).1)]
  let fixed ← known.mapM fun (x,v) => pair x v
  let mut all := fixed
  for x in xs do
    if open_ x then
      let mut value := none
      for i in k.spec.invariants do
        if let some (T,_,e) := i.rule.whole? then
          if toExpr T == x.1 then
            let before ← if k.first then pure (mkNatLit 0) else Prod.fst <$> evalIn g (toExpr e) (.fvar s)
            let (after,_) ← evalIn g (toExpr e) (← table fixed)
            let mine := xs.toList.filter (·.1 == x.1)
            let gain ← mine.foldlM (fun n y => return mkNatAdd n (← old y)) after
            let loss := (known.filter (·.1.1 == x.1)).foldl (fun n y => mkNatAdd n y.2) before
            value := some (mkNatSub gain loss)
      if value.isNone then
        -- an equation between fields: the other side, less what stands next to the unknown
        for i in k.spec.invariants do
          let .holds test := i.rule | continue
          for (l,r) in equations test do
            for (l,r) in [(l,r),(r,l)] do
              let .lit (.strVal T) := x.1 | continue
              if value.isSome || summand T l != some 1 || (tablesOf r).contains T then continue
              let new ← table (fixed ++ [← pair x (mkNatLit 0)])
              value := some (mkNatSub (← evalIn g (toExpr r) new).1 (← evalIn g (toExpr l) new).1)
      if value.isNone then
        -- the total of a sum: what the sum was and what its entries gain, less what they lose
        -- and what stands next to the unknown
        for i in k.spec.invariants do
          let some (T,_,e) := i.rule.whole? | continue
          let .lit (.strVal U) := x.1 | continue
          if value.isSome || T == U || summand U e != some 1 || xs.any (fun y => y.1 == toExpr T && open_ y) then continue
          let mine := known.filter (·.1.1 == toExpr T)
          let before ← if k.first then pure (mkNatLit 0) else Prod.fst <$> evalIn g (toExpr e) (.fvar s)
          let brief := fun (e : Expr) => return (← simpTerm e true lists (← keyFacts g)).1
          let change := fun (y : Expr × List Expr) => do
            if usl.any fun u => u.getArg! 0 == y.1 && !#[``Spec.Delta.add,``Spec.Delta.sub].contains (u.getArg! 2).getAppFn.constName then
              return ((known.lookup y).getD (← old y),← old y)
            let ds ← mkAppM ``Spec.deltas #[us,y.1,← natList y.2]
            return (← brief (← mkAppM ``Spec.credits #[ds]),← brief (← mkAppM ``Spec.debits #[ds]))
          let changes ← mine.mapM fun y => change y.1
          let gain := changes.foldl (fun n y => mkNatAdd n y.1) before
          let loss := changes.foldl (fun n y => mkNatAdd n y.2) (mkNatLit 0)
          let rest := (← evalIn g (toExpr e) (← table (fixed ++ [← pair x (mkNatLit 0)]))).1
          value := some (mkNatSub gain (mkNatAdd loss rest))
      let some v := value | throwError "no invariant determines the unknown"
      all := all ++ [← pair x v]
  let t ← table all
  let goal ← g.getType
  let p := goal.appArg!
  let m ← mkFreshExprSyntheticOpaqueMVar (p.beta #[t])
  g.assign (← mkAppOptM ``Exists.intro #[none,p,t,m])
  sides k (← applyWith m.mvarId! ``Spec.solution_is [(`xs,← placeList xs)]) (.fvar valid) (.fvar s) usl xs totals

/-- A state that a method has seen: the proofs that it is valid, that it fits its storage, if it does, and
that it is within the limits, if this is known. -/
private structure Seen where
  state : FVarId
  valid : FVarId
  stored : Option FVarId
  limits : Option FVarId := none
  /-- That no remembered moment of it is later than the block, if this is assumed. -/
  past : Option FVarId := none

/-- The places that the changes in `e` and the questions about them name, `none` if `e` does not speak of changes. -/
private def changed? (e : Expr) : MetaM (Option (Array (Expr × List Expr))) := do
  let hits ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  e.forEach fun e => do
    if e.isAppOfArity ``Spec.State.update 4 then hits.modify (·.push (e.getArg! 1,e.getArg! 2,e.getArg! 3))
    else if e.isAppOfArity ``Spec.deltas 3 then hits.modify (·.push (e.getArg! 0,e.getArg! 1,e.getArg! 2))
  if (← hits.get).isEmpty then return none
  let mut out : Array (Expr × List Expr) := #[]
  for (us,table,keys) in ← hits.get do
    if us.hasLooseBVars || table.hasLooseBVars || keys.hasLooseBVars then continue
    let some us ← listLit? us | continue
    for (t,ks) in (table,keys) :: us.map (fun u => (u.getArg! 0,u.getArg! 1)) do
      let some ks ← listLit? ks | continue
      unless out.contains (t,ks) do out := out.push (t,ks)
  return some out

/-- What turns the trace of a method into cases over numbers. -/
private def tracing (k : Known) (row : Option Name) : List Name :=
  row.toList ++ [k.method,``Spec.Spread,``Spec.Cause.Holds,``Spec.Truth,
    ``Spec.Lacks,``Spec.Track.bind,``Spec.Track.blame,``Spec.Here.point,``Spec.Frame.eval,``Spec.Frame.evalAll,
    ``Spec.Frame.bind,``Spec.Expr.eval,``Spec.evalAll,``Spec.Op.apply,``Spec.Change.eval,
    ``Spec.Reason.eval,``Spec.Ctx.get,``Spec.accepts,``Spec.flat,``Spec.Slot.accepts,``Spec.Ty.has,
    ``Spec.Ty.bound,``Spec.Wire.carries,``Abi.Wire.words]

/-- The tables that are read with exactly these keys. -/
private partial def readAt (keys : List Spec.Expr) : Spec.Expr → List String
  | .read t ks => (if ks == keys then [t] else []) ++ ks.flatMap (readAt keys)
  | .op _ x y => readAt keys x ++ readAt keys y
  | .ite c x y => readAt keys c ++ readAt keys x ++ readAt keys y
  | _ => []

/-- The places, and those that an invariant compares with one of them, if their table has a sum: from
`each m, m.locked <= m.units` and the sum of all units follows a bound for `m.locked`. -/
private def related (k : Known) (xs : Array (Expr × List Expr)) : Array (Expr × List Expr) := Id.run do
  let summed := k.spec.invariants.filterMap fun i => i.rule.whole?.map (·.1)
  let mut out := xs
  for i in k.spec.invariants do
    let .every tys test := i.rule | continue
    let tables := (readAt ((List.range tys.length).map .var) test).eraseDups
    for (t,ks) in xs do
      let .lit (.strVal t) := t | continue
      unless tables.contains t && ks.length == tys.length do continue
      for T in tables do
        if summed.contains T && !out.contains (toExpr T,ks) then out := out.push (toExpr T,ks)
  return out

/-- The remembered moments of the state `s` that the goal or the context names are not later than the block. -/
private def moments (k : Known) (g : MVarId) (past s : FVarId) : TacticM (Option MVarId) := do
  let ts := k.spec.stamps
  let mut g := g
  for (t,ks) in ← mentioned g s do
    let .lit (.strVal T) := t | continue
    unless ts.contains T do continue
    let known ← g.withContext do
      let mem ← mkDecideProof (← mkAppM ``Membership.mem #[toExpr ts,t])
      let list ← mkListLit (.const ``Nat []) ks
      -- `Past` is a plain statement about all entries of the tables
      mkExpectedTypeHint (mkApp3 (.fvar past) t mem list) (← mkAppM ``LE.le #[mkApp2 (.fvar s) t list,← now past])
    let (h,g') ← note g known `moment
    let some g' ← simplify g' h | return none
    g := g'
  return some g
where
  now (past : FVarId) : MetaM Expr := return (← instantiateMVars (← past.getType)).getArg! 1

/-- Whether the open goal `g` follows if no remembered moment of `s` is later than the block. This is only a question:
the assumption has no proof, and the caller gives up `g` in any case. -/
private def timely (k : Known) (g : MVarId) (s : FVarId) : TacticM Bool := do
  let some past ← g.withContext <| (← getLCtx).findDeclM? fun d => do
      let t ← instantiateMVars d.type
      if !t.isAppOfArity ``Spec.Ctx.Real 1 then return none
      return some (← mkFreshExprSyntheticOpaqueMVar <|
        ← mkAppM ``Spec.Past #[toExpr k.spec.stamps,← mkAppM ``Spec.Ctx.time #[t.appArg!],.fvar s])
    | return true
  let (h,g) ← note g past `past
  let some g' ← moments k g h s | return true
  if g' == g then return false
  return (← observing? (arith g')).isSome

/-- Closes every case of a run in which one reason was reduced to arithmetic. `seen` are the
states of this case, the last one first. `helps` learns whether an open case follows from the order of time. -/
private partial def exclude (k : Known) (row : Name) (helps : Option (IO.Ref Bool)) (g : MVarId) (seen : List Seen) :
    TacticM Unit := g.withContext do
  let some now := seen.head? | throwError "no state"
  let t ← whnfR (← instantiateMVars (← g.getType))
  let again : MVarId → TacticM Unit := fun g => exclude k row helps g seen
  if t.isConstOf ``True then g.assign (mkConst ``trivial)
  else if t.isAppOfArity ``And 2 then
    for g in ← g.applyConst ``And.intro do again g
  else if t.isAppOfArity ``Spec.Commit.Fails 2 then
    for g in ← g.applyConst ``Spec.fails_intro do
      if let some g ← simpGoal g true reasons then again g
  else if t.isAppOfArity ``Spec.Commit.Stands 2 then
    for g in ← g.applyConst ``Spec.stands_intro do
      let (covered,g) ← g.intro `covered
      let some g ← simplify g covered (reasons ++ lists) | return
      again g
  else if t.isAppOfArity ``Spec.Commit.Runs 2 then
    for g in ← g.applyConst ``Spec.runs_intro do again g
  else if t.isAppOfArity ``Spec.Trace.Later 2 then
    -- the run goes on in any state that the open methods can leave
    let some all ← unfoldDefinition? t | throwError "a call with an open window"
    let (s,g) ← (← g.replaceTargetDefEq all).intro `later
    let (here,g) ← g.intro `here
    let (stored,g) ← note g (← g.withContext <| mkAppM ``Package.Between.stored #[.fvar here]) `stored
    let (valid,g) ← note g (← g.withContext <| mkAppM ``Package.Between.valid #[.fvar here]) `valid
    exclude k row helps (← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta) ({state := s, valid, stored} :: seen)
  else if t.isAppOfArity ``Spec.named 3 then
    let [g] ← g.applyConst ``Spec.named_intro | throwError "a named value"
    let (_,g) ← g.introN 2 [`x,`named]
    again (← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta)
  else if t.isAppOf ``Spec.Trace.Avoids then throwError "a run without a rule{indentExpr t}"
  else if let some xs ← changed? (if t.isForall then t.bindingDomain! else t) then
    -- a reason that speaks of the changes needs to know which of their keys name one place
    let some (a,b) ← undecided g xs
      | if let some g ← simpGoal g true (``Spec.State.update :: reasons ++ lists) (← keyFacts g) then
          if (← changed? (← g.getType)).isSome then throwError "changes that cannot be computed{indentExpr (← g.getType)}"
          again g
    let (yes,no) ← g.byCases (← mkEq a b)
    unless ← dead? no.mvarId do again no.mvarId
    unless ← dead? yes.mvarId do
      let some (σ,y) ← identified yes.mvarId yes.fvarId | throwError "cannot identify the keys {a} and {b}"
      let name := fun (h : FVarId) => (σ.get h).fvarId!
      exclude k row helps y (seen.map fun x => {state := name x.state, valid := name x.valid, stored := x.stored.map name, limits := x.limits.map name, past := x.past.map name})
  else if t.isForall then
    let (h,g) ← g.intro1
    let fact ← g.withContext <| do isProp (← h.getType)
    if !fact then return ← again g
    let some g ← simplify g h (reasons ++ wire) | return
    unless ← dead? g do again g
  else if t.isAppOf ``Exists && (t.appArg!.bindingBody!).isAppOf ``Spec.Solution then
    solvable k g now.valid now.state
  else
    let optimum := (Core.Tactic.Optima.exists? t).isSome
    if optimum && (t.find? (·.isConstOf ``Spec.Expr.True)).isSome then
      if let some g ← simpGoal g true reasons then again g
      return
    -- a comparison stays the goal: the search begins with the facts about its unknowns, and `False` has none
    let compared := t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4
    let mut g ← if t.isConstOf ``False || optimum || compared then pure g else
      match ← g.falseOrByContra with | some g => pure g | none => return
    for x in seen do
      let some (g',_) ← invariants k g (.fvar x.valid) (.fvar x.state) (related k (← mentioned g x.state)) | return
      let some g' ← entries k g' (.fvar x.valid) | return
      let g? ← match x.limits with | some h => limited k g' (pure (.fvar h)) x.state | none => pure (some g')
      let some g' := g? | return
      let g? ← match x.stored with | some h => words k g' (.fvar h) (some x.state) | none => pure (some g')
      let some g' := g? | return
      let g? ← match x.past with | some h => moments k g' h x.state | none => pure (some g')
      let some g' := g? | return
      g := g'
    try Verify.stage "reason" (arith g)
    catch e =>
      if let (some helps,some first) := (helps,seen.getLast?) then
        helps.set (← Verify.stage "the order of time" <| timely k g first.state)
      throw e
where
  reasons : List Name := [``Spec.Means,``Spec.Cause.Holds,``Spec.Expr.True,``Spec.Truth,``Spec.Lacks,``Spec.Track.blame,
    ``Spec.Track.bind,``Spec.Here.point,``Spec.Frame.eval,``Spec.Frame.evalAll,``Spec.Expr.eval,
    ``Spec.evalAll,``Spec.Op.apply,``Spec.Ctx.get]

/-- The cases of a method as a function of what a reason says about a failure, with the proof of
`Package.Cases`. To write them out takes longer than most reasons, and a method has many of these. -/
def casesOf (k : Known) : MetaM (Expr × Expr) := do
  let own ← if k.first then mkAppM ``Spec.creation #[← mkAppM ``Package.spec #[k.package]] else pure (.const k.method [])
  let blames := mkAppN (mkConst ``Package.Blames) #[k.package,toExpr k.first,own,mkNatLit (Spec.flat k.inputs).length]
  forallTelescope (← inferType blames) fun xs _ => do
    let (short,same) ← Verify.stage "cases" <| simpTerm (mkAppN blames xs) true (``Package.Blames :: tracing k none)
    let X ← mkLambdaFVars xs short
    let proof ← withLocalDeclD `h short fun h => do mkLambdaFVars (xs.push h) (← mkEqMPR same h)
    return (X,proof)

/-- No failure of the method satisfies this row of the list. `cases` names a proof of `Package.Cases`. With `onTime`
no remembered moment is later than the block when the call begins. If it fails without `onTime`, `helps` can become
false: then a second attempt with it has no chance. -/
def never (k : Known) (row : Name) (cases : Option Name) (onTime : Bool) (helps : Option (IO.Ref Bool)) (g : MVarId) : TacticM Unit := do
  let gs ← match cases with
    | none => applyWith g (if onTime then ``Package.onTime_intro else ``Package.never_intro) [(`n,mkNatLit (Spec.flat k.inputs).length)]
    | some h => do g.apply (← mkAppOptM (if onTime then ``Package.Cases.onTime else ``Package.Cases.never) (Array.replicate 5 none |>.push (mkConst h)))
  let [len,line,all] := gs | throwError "never"
  len.refl
  line.assign (← mkDecideProof (← line.getType))
  let (xs,g) ← all.introN 5 [`s,`c,`start,`real,`ticks]
  let #[s,_,start,real,ticks] := xs | throwError "never"
  let (past,g) ← if onTime then do let (h,g) ← g.intro `past; pure (some h,g) else pure (none,g)
  let g ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some t' ← unfoldDefinition? t | throwError "the cases of a method"
    g.change t'.headBeta
  let (valid,stored,limits,g) ← if k.first then
      let (h,g) ← note g (← g.withContext <| mkAppM ``Package.Begin.blank #[.fvar start]) `blank
      pure (h,none,none,g)
    else
      let (h,g) ← note g (← g.withContext <| mkAppM ``Package.Begin.stored #[.fvar start]) `stored
      let (v,g) ← note g (← g.withContext <| mkAppM ``Package.Begin.valid #[.fvar start]) `valid
      if k.limits.isEmpty then pure (v,some h,none,g) else
        let known ← g.withContext do
          let m := (← instantiateMVars (← start.getType)).getArg! 2
          let only := toExpr [0]
          let doors ← mkAppM ``Exec.Way.doors #[k.package,← mkAppM ``Exec.Way.method #[m]]
          mkAppM ``Package.Begin.limits #[.fvar start,← mkExpectedTypeHint (← mkEqRefl only) (← mkEq doors only)]
        let (l,g) ← note g known `limits
        pure (v,some h,some l,g)
  let mut goal := g
  for part in [``Spec.Ctx.Real.sender,``Spec.Ctx.Real.self,``Spec.Ctx.Real.value,``Spec.Ctx.Real.balance,
      ``Spec.Ctx.Real.time] do
    let (h,g) ← note goal (← goal.withContext <| mkAppM part #[.fvar real]) `bound
    let some g ← simplify g h | return
    goal := g
  goal ← (← clocked k goal (pure (.fvar ticks))).tryClear ticks
  let some g ← Verify.stage "trace" (simpGoal goal true (tracing k row)) | return
  -- What was paid is in the balance. Two more unknowns make every search longer, so this is only for a
  -- reason that speaks of the balance. The bound of the balance itself is one fact.
  let speaks ← g.withContext do
    let facts := (← factsOf).filter fun (_,t) => t.getUsedConstants.contains ``Spec.Ctx.balance
    return facts.size > 1 || (← instantiateMVars (← g.getType)).getUsedConstants.contains ``Spec.Ctx.balance
  let g ← if speaks then do
      let (h,g) ← note g (← g.withContext <| mkAppM ``Spec.Ctx.Real.funds #[.fvar real]) `bound
      let some g ← simplify g h | return
      pure g
    else pure g
  exclude k row helps g [{state := s, valid, stored, limits, past}]

end Hence.Core.Verify

namespace Hence.Core.Exec

/-- The flow of a literal method as nested cases over arguments and tables. -/
macro "core_normal " m:ident : tactic => `(tactic|
  (simp -implicitDefEqProofs (maxSteps := 5000000) [-ite_not,-Classical.ite_not,-Fin.val_eq_zero_iff,-Fin.val_inj,-reduceCtorEq,Core.Tactic.distinct,$m:ident,Exec.called,Exec.supplied,Exec.behind,Exec.ctx_entry,Abi.received,Abi.values,Verify.value_bytes,Verify.value_plain,Abi.head,Abi.split,Abi.words,Abi.Wire.words,
     List.range,List.range.loop,Spec.Method.flow,core_flow,↓Spec.named_brief,↓Spec.given_first,↓Spec.pick_first,
     ↓Spec.namedAll_first,↓Spec.step_first,↓Spec.body_first,Spec.piece_known,Spec.line_choice,Spec.Frame.eval,Spec.Frame.evalAll,
     Spec.Frame.bind,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,Spec.Change.eval,Spec.Reason.eval,
     Spec.Ctx.get,Spec.accepts,Spec.flat,Spec.Slot.accepts,Spec.Ty.has,Spec.Ty.bound,
     Spec.Wire.carries]))

end Hence.Core.Exec
