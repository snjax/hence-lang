import FormalEVM.World.WriteSet

/-! A closed component has one journal. Check the actual code at every
    address, including direct nested calls, before exposing a joint frame.
    The topological order and proposed SSTORE keys are untrusted hints. -/
namespace FormalEVM.World.Execution.NetworkFrame
open Calls Coverage

abbrev Table := List (Address × Bytes)
abbrev Writes := List (Address × List Nat)
abbrev Storage := Address → Nat → Nat

def keys (slots : Writes) (a : Address) : List Nat := (slots.lookup a).getD []

def Allowed (root : Address) (localKeys : List Nat) (slots : Writes) (a : Address) (k : Nat) :=
  if a = root then k ∈ localKeys else k ∈ keys slots a

/-- Joint predicate over persistent storage. It may combine arbitrarily
    many words and accounts but must be insensitive to the declared writes. -/
def Independent (root : Address) (localKeys : List Nat) (slots : Writes) (I : Storage → Prop) :=
  ∀ x y : Storage, (∀ a k, ¬Allowed root localKeys slots a k → y a k = x a k) → I x → I y

def Preserved (root : Address) (localKeys : List Nat) (slots : Writes) (j q : State) : Prop :=
  (∀ a k, ¬Allowed root localKeys slots a k →
    q.ledger.state.current a k = j.ledger.state.current a k) ∧
  (∀ I, Independent root localKeys slots I → I j.ledger.state.current → I q.ledger.state.current)

/-- Even writable words and transient locks of every suspended ancestor
    keep their exact pre-call values until resumption. The balance is
    compared after CALL's provisional transfer of ETH. -/
def Suspended (k : State) (g : Frame) : Prop :=
  ∀ ⦃p t⦄, Reached (start k g) p → step p = .enter t →
    ∀ ⦃s h⦄, Descendant t.entry t.child s h → ∀ ⦃q⦄, Reached (start s h) q →
      Gate.Frozen g.owner p.journal.ledger q.journal.ledger ∧
      q.journal.ledger.balance g.owner = t.entry.ledger.balance g.owner

/-- Properties for an arbitrary entry, including prefixes for which
    an ancestor eventually reverts. -/
def SafeEntry (j : State) (f : Frame) (peers : Table) (localKeys : List Nat)
    (slots : Writes) : Prop :=
  ∀ {k g}, Descendant j f k g →
      (g.owner = f.owner ∨ g.owner ∈ peers.map Prod.fst) ∧ g.owner = g.codeAt ∧
      (∀ s h, ¬Reenters k g s h) ∧ Suspended k g ∧
      (∀ p, Reached (start k g) p → Preserved f.owner localKeys slots j p.journal) ∧
      ∃ a, run k g = some a ∧ (a.exit.success = false → a.pending = k) ∧
        a.pending.ledger.code = j.ledger.code ∧ Preserved f.owner localKeys slots j a.pending

/-- Cover both ordinary client calls and independent entry into any
    installed peer. The latter cannot invoke or modify the client. -/
def Guarantee (client : Bytes) (peers : Table) (localKeys : List Nat) (slots : Writes) : Prop :=
  ∀ {j : State} {f : Frame}, f.owner = f.codeAt → Direct.Installed peers j →
    (j.ledger.code f.codeAt = client → precompile f.codeAt = false → f.owner ∉ peers.map Prod.fst →
      SafeEntry j f peers localKeys slots) ∧
    (f.owner ∈ peers.map Prod.fst → SafeEntry j f peers (keys slots f.owner) slots)

def plan (code : Bytes) (writes : List Nat) : WriteSet.Plan :=
  ⟨writes, EVM.jumpdests code, 2 * code.length + 1⟩

private def plain (code : Bytes) := scan (fun op => op != 0xf4) 0 code

private def successors (peers : Table) (order : List Address) (a : Address) :=
  (peers.map Prod.fst).filter fun b => order.idxOf a < order.idxOf b

def valid (client : Bytes) (peers : Table) (localKeys : List Nat) (slots : Writes)
    (order : List Address) : Bool :=
  accepts client && Direct.graph client peers && WriteSet.valid client (plan client localKeys) &&
    peers.all fun (a, c) =>
      plain c && Direct.checks (successors peers order a) c &&
      WriteSet.valid c (plan c (keys slots a))

variable {j k s : State} {f g h : Frame} {p : Process} {t : Call}
  {client : Bytes} {peers : Table} {localKeys : List Nat} {slots : Writes}
  {order : List Address}

private structure Checked (j : State) (f : Frame) (peers : Table) (order : List Address) : Prop where
  owner : f.owner = f.codeAt
  root : accepts (j.ledger.code f.codeAt) = true ∧ plain (j.ledger.code f.codeAt) = true ∧
    Direct.checks (peers.map Prod.fst) (j.ledger.code f.codeAt) = true
  native : precompile f.codeAt = false
  installed : Direct.Installed peers j
  closed : Direct.closed peers = true
  others : ∀ a ∈ peers.map Prod.fst,
    plain (j.ledger.code a) = true ∧
    Direct.checks (successors peers order a) (j.ledger.code a) = true

private def Member (root : Address) (peers : Table) (g : Frame) :=
  g.owner = g.codeAt ∧ (g.owner = root ∨ g.owner ∈ peers.map Prod.fst)

private def rank (peers : Table) (order : List Address) (a : Address) :=
  if a ∈ peers.map Prod.fst then order.idxOf a + 1 else 0

private theorem edge (ok : Checked j f peers order)
    (mem : Member f.owner peers g) (images : k.ledger.code = j.ledger.code)
    (path : Reached (start k g) p) (move : step p = .enter t) :
    t.child.owner = t.child.codeAt ∧ t.child.owner ∈ peers.map Prod.fst ∧
      rank peers order g.owner < rank peers order t.child.owner := by
  have atPC : k.ledger.code g.codeAt = j.ledger.code g.owner := by rw [images, mem.1]
  have direct : plain (j.ledger.code g.owner) = true := by
    rcases mem.2 with eq|inside
    · rw [eq,ok.owner]; exact ok.root.2.1
    exact (ok.others _ inside).1
  have safe : (image p)[p.cpu.pc]?.getD 0 ≠ (0xf4 : UInt8) := by
    have pc := current (path.covered direct atPC) rfl
    rw [path.same.trans atPC]
    intro eq
    rw [eq] at pc
    contradiction
  have own : t.child.owner = t.child.codeAt := by
    by_cases same : p.env.owner = t.child.owner
    · exact (WriteSet.route move safe same rfl).symm
    exact (Gate.route (entered (entered_step move)).dispatch same rfl).symm
  have later : t.child.codeAt ∈ peers.map Prod.fst ∧
      (g.owner ∉ peers.map Prod.fst ∨ order.idxOf g.owner < order.idxOf t.child.codeAt) := by
    by_cases inside : g.owner ∈ peers.map Prod.fst
    case neg =>
      have eq := mem.2.resolve_right inside
      exact ⟨Direct.target (by rw [atPC,eq,ok.owner]; exact ok.root.2.2) path move, .inl inside⟩
    have dest := Direct.target (keys := successors peers order g.owner)
      (by rw [atPC]; exact (ok.others _ inside).2) path move
    obtain ⟨yes,lt⟩ := List.mem_filter.mp dest
    exact ⟨yes,.inr (of_decide_eq_true lt)⟩
  refine ⟨own,own.symm ▸ later.1,?_⟩
  simp only [own,rank,ite_eq_left later.1]
  split
  · exact Nat.succ_lt_succ (later.2.resolve_left (not_not_intro (by assumption)))
  · exact Nat.zero_lt_succ _

private theorem member (ok : Checked j f peers order) (node : Descendant j f k g) :
    Member f.owner peers g := by
  induction node with
  | root => exact ⟨ok.owner,.inl rfl⟩
  | enter parent path move ih =>
    have e := edge ok ih parent.images path move
    exact ⟨e.1,.inr e.2.1⟩

private theorem strict (ok : Checked j f peers order) (node : Descendant j f k g) :
    ¬Reenters k g s h := by
  rintro ⟨p,t,path,move,nested,back⟩
  have first := edge ok (member ok node) node.images path move
  suffices Descendant j f s h ∧ rank peers order g.owner < rank peers order h.owner from
    absurd (back ▸ this.2 : rank peers order g.owner < rank peers order g.owner) (Nat.lt_irrefl _)
  clear back
  induction nested with
  | root => exact ⟨node.enter path move, first.2.2⟩
  | enter _ location call ih =>
    exact ⟨ih.1.enter location call,
      Nat.lt_trans ih.2 (edge ok (member ok ih.1) ih.1.images location call).2.2⟩

private theorem covered (ok : Checked j f peers order) : Network j f := by
  intro k g node
  rw [node.images]
  have mem := member ok node
  rw [← mem.1]
  rcases mem.2 with eq|inside
  · rw [eq,ok.owner]; exact ⟨ok.root.1,ok.native⟩
  obtain ⟨⟨a,c⟩,m,eq⟩ := List.mem_map.mp inside
  change a = g.owner at eq
  rw [← eq,ok.installed _ m]
  have table := (Bool.and_eq_true_iff.mp ok.closed).1
  simpa only [Bool.and_eq_true,Bool.not_eq_true'] using List.all_eq_true.mp table _ m

/-- Exclusion from the whole subtree freezes its absent owner, including
    the balance at child entry. No success hypothesis for the parent. -/
private theorem foreignRun {a : Address} {b : Outcome}
    (net : Network j f) (absent : Excludes a j f) (ran : run j f = some b) :
    Gate.Intact a j.ledger b.pending.ledger := by
  have tree := (watchRun (protect:=Executed) (fun _ h => h) rfl ran).2.1
  have keep : ∀ {k g p b}, Descendant j f k g → Reached (start k g) p →
      Watched Executed k p b → Gate.Intact a j.ledger k.ledger →
      Gate.Intact a j.ledger p.journal.ledger → Gate.Intact a j.ledger b.pending.ledger := by
    intro k g p outcome node here proof saved now
    induction proof generalizing g with
    | halt stop =>
      simp only [close]
      split <;> assumption
    | next move _ ih =>
      exact ih node (.next here move) saved (now.trans ((Gate.localStep move).foreign _
        (Ne.symm (here.owner.symm ▸ absent node))))
    | @enter k p t x y move exe _ _ _ child ih =>
      have call := entered (entered_step move)
      have nested := node.enter here move
      have entry := Gate.entry_intact call now (here.owner.symm ▸ absent node) (absent nested)
      obtain ⟨_,actual⟩ := net.receipt nested
      refine ih node (.returned here move (a:=y) (by rwa [exe.eq_of_run actual])) saved ?_
      change Gate.Intact a j.ledger (y.finish t.suspended.journal).ledger
      unfold Attempt.finish
      split
      · exact child nested .start entry entry
      rw [call.touch]
      exact now
  exact keep .root .start tree (.refl ..) (.refl ..)

private theorem nested {i : State} {r : Frame} (parent : Descendant i r j f)
    (child : Descendant j f k g) : Descendant i r k g := by
  induction child with
  | root => exact parent
  | enter _ atPC call ih => exact ih.enter atPC call

private theorem foreignPrefix {a : Address} (net : Network j f)
    (absent : Excludes a j f) (node : Descendant j f k g)
    (path : Reached (start k g) p) : Gate.Intact a j.ledger p.journal.ledger := by
  have localFrame : ∀ {k g p}, Descendant j f k g → Reached (start k g) p →
      Gate.Intact a k.ledger p.journal.ledger := by
    intro k g p n r
    induction r with
    | start => exact .refl ..
    | next prior move ih =>
      exact ih.trans ((Gate.localStep move).foreign _ (Ne.symm (prior.owner.symm ▸ absent n)))
    | @returned p t b prior move ran ih =>
      have call := entered (entered_step move)
      have e := n.enter prior move
      have intact := Gate.entry_intact call ih (prior.owner.symm ▸ absent n) (absent e)
      change Gate.Intact a k.ledger (b.finish t.suspended.journal).ledger
      unfold Attempt.finish
      split
      · exact intact.trans (foreignRun (fun _ _ d => net (nested e d))
          (fun _ _ d => absent (nested e d)) ran)
      rw [call.touch]
      exact ih
  suffices Gate.Intact a j.ledger k.ledger from this.trans (localFrame node path)
  clear path
  induction node with
  | root => exact .refl ..
  | @enter k g p t parent reached move ih =>
    exact Gate.entry_intact (entered (entered_step move)) (ih.trans (localFrame parent reached))
      (reached.owner.symm ▸ absent parent) (absent (parent.enter reached move))

private theorem suspended (ok : Checked j f peers order) (node : Descendant j f k g) :
    Suspended k g := by
  intro p t path move s h child q reached
  have excluded : Excludes g.owner t.entry t.child :=
    fun _ _ d eq => strict ok node ⟨p,t,path,move,d,eq⟩
  have net : Network t.entry t.child := fun _ _ d =>
    covered ok (nested (node.enter path move) d)
  have intact := foreignPrefix net excluded child reached
  have entry := Gate.entry_frozen (entered (entered_step move))
    (Gate.Intact.refl g.owner _).toFrozen
  exact ⟨⟨intact.code.trans entry.code,intact.persistent.trans entry.persistent,
    intact.transient.trans entry.transient,intact.original.trans entry.original⟩,intact.balance⟩

/-- Relate the raw journal in the receipt to a reached machine state.
    This also identifies which checkpoint rolls back on failure. -/
private theorem finish (net : Network j f) (node : Descendant j f k g)
    {a : Outcome} (ran : run k g = some a) :
    (a.exit.success = false → a.pending = k) ∧
    ∃ p, Reached (start k g) p ∧ p.journal = a.pending := by
  have final : ∀ {p a}, Watched Executed k p a → Reached (start k g) p →
      (a.exit.success = false → a.pending = k) ∧
      ∃ q, Reached (start k g) q ∧ q.journal = a.pending := by
    intro p result tree path
    clear ran
    induction tree with
    | next move _ ih => exact ih node (.next path move)
    | halt stop =>
      simp only [close]
      split
      · exact ⟨by simp_all, _, path, rfl⟩
      · exact ⟨fun _ => rfl, _, .start, rfl⟩
    | @enter _ _ _ _ b move exe _ _ _ _ ih =>
      obtain ⟨_,actual⟩ := net.receipt (node.enter path move)
      exact ih node (.returned path move (a:=b) (by rwa [exe.eq_of_run actual]))
  exact final (watchRun (protect:=Executed) (fun _ h => h) rfl ran).2.1 .start

theorem sound (cert : valid client peers localKeys slots order = true) :
    Guarantee client peers localKeys slots := by
  intro j f owner installed
  simp only [valid,Direct.graph,Bool.and_eq_true] at cert
  obtain ⟨⟨⟨support,⟨⟨closed,plainClient⟩,targets⟩⟩,localPlan⟩,allPeers⟩ := cert
  have checked : ∀ a ∈ peers.map Prod.fst, plain (j.ledger.code a) = true ∧
      Direct.checks (successors peers order a) (j.ledger.code a) = true ∧
      WriteSet.valid (j.ledger.code a) (plan (j.ledger.code a) (keys slots a)) = true := by
    intro a mem
    obtain ⟨⟨x,code⟩,m,eq⟩ := List.mem_map.mp mem
    change x = a at eq
    rw [← eq,installed _ m]
    simpa only [Bool.and_eq_true,and_assoc] using List.all_eq_true.mp allPeers _ m
  suffices general : ∀ writes, Checked j f peers order →
      WriteSet.valid (j.ledger.code f.codeAt) (plan (j.ledger.code f.codeAt) writes) = true →
      SafeEntry j f peers writes slots by
    have edges := fun a m => And.intro (checked a m).1 (checked a m).2.1
    constructor
    · intro imageAt native _
      apply general _ ⟨owner,by rw [imageAt]; exact ⟨support,plainClient,targets⟩,native,
        installed,closed,edges⟩
      rw [imageAt]
      exact localPlan
    · intro inside
      have mem : f.codeAt ∈ peers.map Prod.fst := owner ▸ inside
      have fact := Direct.network closed installed mem .root
      have all : Direct.checks (peers.map Prod.fst) (j.ledger.code f.codeAt) = true := by
        obtain ⟨⟨x,c⟩,m,eq⟩ := List.mem_map.mp mem
        change x = f.codeAt at eq
        rw [← eq,installed _ m]
        exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 _ m
      apply general _ ⟨owner,⟨fact.1,(checked _ mem).1,all⟩,fact.2,installed,closed,edges⟩
      rw [owner]
      exact (checked _ mem).2.2
  intro writes ok rootPlan k g node
  have stable : ∀ p, Reached (start k g) p → Preserved f.owner writes slots j p.journal := by
    intro p path
    suffices frame : ∀ a key, ¬Allowed f.owner writes slots a key →
        p.journal.ledger.state.current a key = j.ledger.state.current a key from
      ⟨frame,fun _ indep => indep _ _ frame⟩
    intro a key unwritten
    unfold Allowed at unwritten
    by_cases self : a = f.owner
    · rw [ite_eq_left self] at unwritten
      exact WriteSet.prefixSound rootPlan (by rw [self,owner])
        (fun h => owner.symm.trans h) node path key unwritten
    rw [ite_eq_right self] at unwritten
    by_cases peer : a ∈ peers.map Prod.fst
    · exact WriteSet.prefixSound (checked a peer).2.2 rfl (fun h => owner.symm.trans h)
        node path key unwritten
    have absent : Excludes a j f := by
      intro y z sub eq
      exact (member ok sub).2.elim (fun h => self (eq.symm.trans h)) (fun m => peer (eq ▸ m))
    exact congrFun (foreignPrefix (covered ok) absent node path).persistent key
  have net := covered ok
  obtain ⟨a,ran⟩ := net.receipt node
  obtain ⟨rollback,p,reach,same⟩ := finish net node ran
  exact ⟨(member ok node).2,(member ok node).1,fun _ _ => strict ok node,suspended ok node,stable,
    a,ran,rollback,same ▸ reach.images.trans node.images,same ▸ stable p reach⟩

/-- The joint frame is relative to the initial deployment snapshot, even
    after switching entry points or starting a fresh transaction. -/
def Bound (root : Address) (localKeys : List Nat) (slots : Writes) (origin j : State) (_ : Unit) :=
  j.ledger.code = origin.ledger.code ∧ Preserved root localKeys slots origin j

def Entry (root : Address) (peers : Table) (f : Frame) :=
  f.owner = f.codeAt ∧ (f.owner = root ∨ f.owner ∈ peers.map Prod.fst)

def Transition (root : Address) (peers : Table) (localKeys : List Nat) (slots : Writes)
    (j : State) (_ : Unit) (f : Frame) (a : Outcome) (_ : Unit) :=
  SafeEntry j f peers (if f.owner = root then localKeys else keys slots f.owner) slots ∧
  (a.exit.success = false → a.pending = j)

def History (client : Bytes) (peers : Table) (localKeys : List Nat) (slots : Writes) :=
  ∀ (root : Address) (origin : State) (calls : List Invocation),
    origin.ledger.code root = client → precompile root = false → root ∉ peers.map Prod.fst →
    root ∉ slots.map Prod.fst → Direct.Installed peers origin → (∀ i ∈ calls, Entry root peers i.frame) →
    ∃ receipts final last, series calls origin = some (receipts,final) ∧
      Explains (Bound root localKeys slots origin) (Transition root peers localKeys slots)
        calls origin () receipts final last ∧ Bound root localKeys slots origin final last

theorem Guarantee.history (cert : Guarantee client peers localKeys slots) :
    History client peers localKeys slots := by
  intro root origin calls img native distinct disjoint installed validCalls
  refine explainSeries (allowed := Entry root peers) (fun h _ => h) ?_
    ⟨rfl,fun _ _ _ => rfl,fun _ _ h => h⟩ validCalls
  intro j z f bound entry
  have loaded : Direct.Installed peers j := by
    intro e mem
    rw [bound.1, installed e mem]
  have safe : SafeEntry j f peers (if f.owner = root then localKeys else keys slots f.owner) slots := by
    have both := cert entry.1 loaded
    unfold SafeEntry
    intro k g node
    split
    · next eq =>
      exact both.1 (by rw [← entry.1,eq,bound.1,img]) (by rw [← entry.1,eq]; exact native)
        (eq.symm ▸ distinct) node
    · next ne => exact both.2 (entry.2.resolve_left ne) node
  obtain ⟨a,run,failed,code,frame⟩ := (safe .root).2.2.2.2.2
  refine ⟨a,(),run,⟨safe,failed⟩,code.trans bound.1,?_⟩
  suffices stable : ∀ addr k, ¬Allowed root localKeys slots addr k →
      a.pending.ledger.state.current addr k = origin.ledger.state.current addr k from
    ⟨stable,fun _ indep => indep _ _ stable⟩
  intro addr key outside
  refine (frame.1 addr key ?_).trans (bound.2.1 addr key outside)
  by_cases eq : f.owner = root
  · simpa [eq] using outside
  have foreign : keys slots root = [] := by
    have none : slots.lookup root = none := by
      apply List.lookup_eq_none_iff.mpr
      intro pair hp
      simp only [bne_iff_ne]
      intro eq
      exact disjoint (List.mem_map.mpr ⟨pair,hp,by first | exact eq | exact eq.symm⟩)
    simp [keys,none]
  by_cases here : addr = root
  · subst addr
    simp [Allowed,Ne.symm eq,foreign]
  by_cases own : addr = f.owner <;> simpa [Allowed,here,eq,own] using outside

end FormalEVM.World.Execution.NetworkFrame
