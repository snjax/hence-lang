import FormalEVM.Stable.Paid

namespace FormalEVM.Stable.Batch
open World World.Execution World.Calls
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

/-- During the sequence of calls only the persistent storage of tokens
    already paid may have changed. The pool's lock is still held. -/
structure Flow (p q : Process) (targets : List Address) : Prop where
  code : q.journal.ledger.code = p.journal.ledger.code
  env : q.env = {p.env with gas := q.env.gas}
  original : q.journal.ledger.state.original = p.journal.ledger.state.original
  depth : q.journal.depth = p.journal.depth
  balance : q.journal.ledger.balance = p.journal.ledger.balance
  others : ∀ addr, addr ∉ targets →
    q.journal.ledger.state.current addr = p.journal.ledger.state.current addr ∧
    q.journal.warmSlot addr = p.journal.warmSlot addr
  transient : q.journal.ledger.state.transient =
    (writeTransient p.journal p.env.owner 0 1).ledger.state.transient
  gas : q.env.gas ≤ p.env.gas

structure One (t : Transfer) (k : Token.Scope) (s : DSL.State) (p q r : Process)
    (cost : Nat) : Prop where
  actual : ∃ out, t.site.Result k s (V1.spend q cost) out ∧ out.exit.success = true ∧
    r = t.after (V1.spend q cost) out
  cpu : r.cpu = t.done
  data : r.returnData = EVM.write 32 1
  kept : ∀ addr, addr ≠ t.target →
    r.journal.ledger.state.current addr = q.journal.ledger.state.current addr
  paid : ∀ final : State, final.ledger.state.current t.target =
      r.journal.ledger.state.current t.target →
    ∃ u events, t.Payment k s u p q.journal r.journal final events

variable {p q r : Process} {targets : List Address} {t : Transfer} {cost : Nat}
variable {k : Token.Scope} {s : DSL.State} {out : Outcome}

theorem initialSeed (p : Process) : Flow p (seedStart p) [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,rfl,
    Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)⟩

theorem initialSwap (p : Process) (m : Bytes) : Flow p (locked p 1129 m) [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,rfl,Nat.sub_le _ _⟩

theorem Flow.owner (h : Flow p q targets) : q.env.owner = p.env.owner :=
  by rw [h.env]

theorem Flow.mode (h : Flow p q targets) : q.env.readOnly = p.env.readOnly :=
  by rw [h.env]

theorem Flow.image (h : Flow p q targets) (installed : Execution.image p = Stable.code) :
    Execution.image q = Stable.code := by
  rw [Execution.image,h.code,h.env]
  exact installed

theorem Flow.enable (h : Flow p q targets) (cert : t.site.Enabled k s p)
    (fresh : t.target ∉ targets) : t.site.Enabled k s q := by
  refine ⟨cert.native,?_,cert.valid,?_,cert.fits,?_⟩
  · rw [h.code]; exact cert.installed
  · intro cell member
    exact (congrFun (h.others _ fresh).1 cell.slot).trans (cert.rep cell member)
  · have same : context q.journal (t.site.child q) = context p.journal (t.site.child p) := by
      simp only [context,V1.Site.child,h.original,h.owner,h.mode]
    rw [same]; exact cert.covers

theorem Flow.finish (h : Flow p r targets) (last : One t k s p q r cost)
    (off : p.env.owner ∉ targets) : Kept targets t.done p r := by
  refine ⟨h.code,h.env,h.original,h.depth,h.balance,h.others,h.others _ off,
    ?_,h.transient,last.cpu,last.data⟩
  rw [h.transient]
  simp [writeTransient]

theorem Flow.grow (h : Flow p q targets)
    (result : t.site.Result k s (V1.spend q cost) out) (yes : out.exit.success = true) :
    Flow p (t.after (V1.spend q cost) out) (targets ++ [t.target]) := by
  obtain ⟨same,lock,orig,depth,others⟩ := result.noninterference yes
  refine ⟨same.trans h.code,?_,orig.trans h.original,depth.trans h.depth,
    (result.balance yes).trans h.balance,?_,lock.trans h.transient,
    Nat.le_trans (Transfer.gasBound result) (Nat.le_trans (Nat.sub_le _ cost) h.gas)⟩
  · let g := (t.after (V1.spend q cost) out).env.gas
    have e := congrArg (fun e : Frame => {e with gas := g}) h.env
    exact e
  · intro addr fresh
    simp only [List.mem_append,List.mem_singleton,not_or] at fresh
    exact ⟨(others addr fresh.2).1.trans (h.others addr fresh.1).1,
      (others addr fresh.2).2.trans (h.others addr fresh.1).2⟩

theorem Flow.payment (h : Flow p q targets) (pool : p.env.owner.val = 257)
    (mutable : p.env.readOnly = false)
    (result : t.site.Result k s (V1.spend q cost) out) (yes : out.exit.success = true) :
    One t k s p q (t.after (V1.spend q cost) out) cost := by
  let start := V1.spend q cost
  let stop := t.after start out
  have solved := result.success yes
  have installed : stop.journal = {out.pending with depth := q.journal.depth} :=
    t.site.committed start yes
  refine ⟨⟨out,result,yes,rfl⟩,rfl,?_,fun a other => (result.noninterference yes).2.2.2.2 a other |>.1,?_⟩
  · change data out.exit = _
    rw [solved.data]; rfl
  intro final same
  obtain ⟨events,u,unique,_,rep,trace⟩ := solved.transition
  have spec := (unique ⟨.success 1,events⟩ u).mpr ⟨rfl,rfl⟩
  rw [Token.Admits,result.arguments] at spec
  have caller : (context (t.site.ticket start).entry (t.site.child start)).caller = 257 :=
    (congrArg Fin.val h.owner).trans pool
  have mode : (context (t.site.ticket start).entry (t.site.child start)).static = false :=
    h.mode.trans mutable
  rw [caller,mode] at spec
  refine ⟨u,events,⟨events,spec⟩,spec,?_,?_⟩
  · intro cell member
    change final.ledger.state.current t.target = stop.journal.ledger.state.current t.target at same
    rw [installed] at same
    exact (congrFun same cell.slot).trans (rep cell member)
  · rw [t.site.entry] at trace
    have ctx : context q.journal (t.site.child start) = context q.journal (t.site.child p) := by
      simp only [context,V1.Site.child,start,V1.spend,h.owner,h.mode]
    rw [←ctx,installed]
    exact trace

end FormalEVM.Stable.Batch
