import FormalEVM.Proof.StaticForward.Package
import FormalEVM.IR.Checked.Contract

namespace FormalEVM.Proof.StaticForward
open World World.Execution LibraryClient DSL.StaticForward
open DSL.Checked (Source)
open IR.Checked (Step)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

def externalSpec (src : List Nat) : Source :=
  (DSL.Checked.parse src).toOption.getD ⟨"","",[],.lit 0⟩

structure Matches (s : Spec) (peer : Source) : Prop where
  target : peer.contract = s.target
  method : peer.method = s.method
  count : peer.names.length = s.arity
  id : peer.selector = selector s

variable {s : Spec} {a : Address} {j : State} {f : Frame} {peer : Source}
  {plan : List Step} {server : Bytes}

private theorem indices (n off : Nat) (i : EVM.Input) :
    Surface.words i n off =
      (List.range n).map fun k => EVM.read 32 (i.data.drop (off + 32*k)) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [Surface.words,List.range_succ_eq_map,List.map_cons,List.map_map,ih (off+32)]
    simp only [Nat.mul_zero,Nat.add_zero,Function.comp_def]
    simp only [show ∀ k : Nat, off + 32*k.succ = off+32+32*k by intro; omega]

theorem childArgs (linked : Matches s peer) :
    IR.Checked.Entry.args peer.names.length (Pure.input (remote s.arity a j f).child) =
      (ctx s f).args := by
  simp only [IR.Checked.Entry.args,ctx,Surface.args,Spec.signature,List.length_replicate,
    indices,linked.count]
  apply List.map_congr_left
  intro k h
  have hk := List.mem_range.mp h
  change EVM.read 32 ((f.data.take (4+32*s.arity)).drop (4+32*k)) = EVM.read 32 (f.data.drop _)
  rw [List.drop_take,readTake (by omega)]

theorem childValid (linked : Matches s peer) (small : s.arity ≤ 7)
    (sent : Requested s.arity (selector s) a j f) :
    IR.Checked.Entry.valid peer.selector peer.names.length
      (Pure.input (remote s.arity a j f).child) := by
  have long : (widths s.arity).wire.toNat ≤ f.data.length := sent.1.1.2
  rw [wireSize small] at long
  rw [linked.count,linked.id]
  refine ⟨?_,rfl,?_⟩
  · change EVM.read 4 (f.data.take (4+32*s.arity)) = selector s
    rw [readTake (by omega)]
    exact sent.1.2
  · change 4+32*s.arity ≤ (f.data.take (4+32*s.arity)).length
    simp [long]

private theorem bounded (ok : IR.Checked.routed server peer plan = true) (i : EVM.Input)
    {v : Nat} (he : peer.result.eval (IR.Checked.Entry.args peer.names.length i) = some v) :
    v < 2^256 := by
  simp only [IR.Checked.routed,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,_⟩,reply⟩,_⟩,good⟩ := ok
  have count : (IR.Checked.Entry.args peer.names.length i).length = peer.names.length := by
    simp [IR.Checked.Entry.args]
  have path := IR.Checked.sound (i := i) (m := []) (tail := []) good count
    (IR.Checked.Entry.words _ _) (IR.Checked.label.valid (Bool.and_eq_true_iff.mp reply).1) (by simp)
  rw [he] at path
  exact path.1

def quoted (s : Spec) (a : Address) (peer : Source) (plan : List Step) (j : State) (f : Frame) :
    Outcome :=
  let t := remote s.arity a j f
  Pure.expected (IR.Checked.bill peer plan (Pure.input t.child)) t.entry t.child.gas

def Budget (s : Spec) (a : Address) (cost : Nat) (j : State) (f : Frame) : Prop :=
  let p := probe (widths s.arity) j f a
  cost ≤ (remote s.arity a j f).child.gas ∧
    cost + 30 ≤ p.env.gas - StaticRead.fee p a

private theorem quoteEq (linked : Matches s peer) (small : s.arity ≤ 7)
    (sent : Requested s.arity (selector s) a j f) (plan : List Step) :
    let t := remote s.arity a j f
    quoted s a peer plan j f =
      match peer.result.eval (ctx s f).args with
      | some x => Pure.expected ⟨IR.Checked.successFrame peer.names.length plan,false,EVM.write 32 x⟩
          t.entry t.child.gas
      | none => Pure.expected ⟨49 + (4 + 6*peer.names.length) +
          IR.Checked.gas 23 peer.result plan (ctx s f).args + 5,true,[]⟩ t.entry t.child.gas := by
  unfold quoted IR.Checked.bill
  dsimp only
  rw [ite_eq_left (childValid linked small sent),childArgs linked (a := a) (j := j) (f := f)]
  cases peer.result.eval (ctx s f).args <;> rfl

theorem resolved (routed : IR.Checked.routed server peer plan = true)
    (ordinary : Calls.precompile a = false) (installed : j.ledger.code a = server) :
    body s.arity a j f = some (quoted s a peer plan j f) :=
  run_pure (j := (remote s.arity a j f).entry) (f := (remote s.arity a j f).child)
    ordinary installed (IR.Checked.runtime routed)

/-- At a successful call the actual peer value, DSL value and wire word coincide.
    The bound follows from the verified peer IR, not a cast of a mathematical Nat. -/
theorem peerReturn (linked : Matches s peer) (small : s.arity ≤ 7)
    (routed : IR.Checked.routed server peer plan = true)
    (sent : Requested s.arity (selector s) a j f) (data : Bytes) :
    (afterChild s.arity a j f (quoted s a peer plan j f)).exit = .returned data ↔
      Budget s a (IR.Checked.successFrame peer.names.length plan) j f ∧
      ∃ v, peer.result.eval (ctx s f).args = some v ∧ v < 2^256 ∧ data = EVM.write 32 v := by
  let p := probe (widths s.arity) j f a
  let t := remote s.arity a j f
  have grant : t.child.gas ≤ p.env.gas - StaticRead.fee p a := Balance.grant_le p a
  rw [quoteEq linked small sent plan]
  cases eval : peer.result.eval (ctx s f).args with
  | none =>
    dsimp only
    unfold Pure.expected
    split <;> simp [afterChild,OracleClient.finish,Exit.success,refuse] <;> split <;> simp
  | some v =>
    have small := bounded routed (Pure.input t.child) (v := v) (by
      rw [childArgs (a := a) (j := j) (f := f) linked]; exact eval)
    simp only [Budget,Option.some.injEq,exists_eq_left',small,true_and]
    unfold Pure.expected
    split
    next low =>
      dsimp only at low
      simp [afterChild,OracleClient.finish,Exit.success,refuse,Nat.not_le.mpr low]
      split <;> simp
    next enough =>
      dsimp only at enough
      have ok := Nat.le_of_not_lt enough
      simp [afterChild,OracleClient.finish,Exit.success,Calls.data,ok]
      dsimp only [t,p] at grant
      split
      next short => simp; omega
      next yes =>
        have size : IR.Checked.successFrame peer.names.length plan + 30 ≤
            p.env.gas - StaticRead.fee p a := by unfold p; omega
        unfold p at size
        rw [and_iff_right size]
        simp [List.take_of_length_le (show (EVM.write 32 v).length ≤ 32 by simp),eq_comm]

/-- A checked peer gives totality at every budget and a necessary and
    sufficient condition for successful return. No foreign behavior axiom. -/
structure LinkedRun (s : Spec) (a : Address) (peer : Source) (plan : List Step)
    (j : State) (f : Frame) : Prop where
  abi : Refines s a j f
  child : body s.arity a j f = some (quoted s a peer plan j f)
  cost : run j f = result s.arity (selector s) a j f (some (quoted s a peer plan j f))
  total : ∃ out, run j f = some out
  success : ∀ data, (∃ out, run j f = some out ∧ out.exit = .returned data) ↔
    Requested s.arity (selector s) a j f ∧
    Budget s a (IR.Checked.successFrame peer.names.length plan) j f ∧
    ∃ v, peer.result.eval (ctx s f).args = some v ∧ v < 2^256 ∧ data = EVM.write 32 v

theorem refined (linked : Matches s peer) (small : s.arity ≤ 7)
    (routed : IR.Checked.routed server peer plan = true) (abi : Refines s a j f)
    (ordinary : Calls.precompile a = false) (installed : j.ledger.code a = server) :
    LinkedRun s a peer plan j f := by
  have child := resolved (s := s) (f := f) routed ordinary installed
  refine ⟨abi,child,by rw [abi.cost,child],?_,?_⟩
  · cases ran : run j f with
    | none => have bad := (abi.unsupported.mp ran).2; rw [child] at bad; contradiction
    | some b => exact ⟨b,rfl⟩
  · intro data
    constructor
    · rintro ⟨out,ran,value⟩
      obtain ⟨sent,b,actual,rfl⟩ := abi.called ran value
      rw [child] at actual
      cases actual
      exact ⟨sent,(peerReturn linked small routed sent data).mp value⟩
    · rintro ⟨sent,funds⟩
      exact ⟨_,(abi.entered sent _ child).1,(peerReturn linked small routed sent data).mpr funds⟩

structure Linked (raw : List Nat) (a : Address) (init rt : Bytes) (sig n base total : Nat)
    (src : List Nat) (boot server : Bytes) (intrinsic creation paid tag frame : Nat)
    (plan : List Step) : Prop where
  client : Delivery raw a init rt sig n base total 2
  peer : IR.Checked.Certified src boot server intrinsic creation paid tag frame plan
  ordinary : Calls.precompile a = false
  parsed : (DSL.Checked.parse src).toOption = some (externalSpec src)
  same : Matches (description raw) (externalSpec src)
  route : ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → j.ledger.code a = server →
    LinkedRun (description raw) a (externalSpec src) plan j f

theorem link {raw src : List Nat} {init rt boot : Bytes} {sig n base total intrinsic creation paid tag frame : Nat}
    (client : Delivery raw a init rt sig n base total 2)
    (peer : IR.Checked.Certified src boot server intrinsic creation paid tag frame plan)
    (ordinary : Calls.precompile a = false)
    (routed : IR.Checked.routed server (externalSpec src) plan = true)
    (same : Matches (description raw) (externalSpec src)) :
    Linked raw a init rt sig n base total src boot server intrinsic creation paid tag frame plan := by
  have parsed : (DSL.Checked.parse src).toOption = some (externalSpec src) := by
    obtain ⟨x,hx,_⟩ := peer.source
    rw [externalSpec,hx]
    rfl
  have small := client.arity.symm ▸ client.small
  exact ⟨client,peer,ordinary,parsed,same,fun j f native loaded =>
    refined same small routed (client.runtime j f native loaded) ordinary⟩

end FormalEVM.Proof.StaticForward
