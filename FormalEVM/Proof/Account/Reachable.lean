import FormalEVM.Proof.Account.Properties

namespace FormalEVM.Proof.Account
open World World.Execution EVM.Deployment
set_option maxHeartbeats 200000
set_option maxRecDepth 7000

/-- Direct ABI update with its own transaction opening. Out-of-range
    inputs are truncated by the wire format, so replay must also check
    equality of the committed stream to the requested stream. -/
def encoded (target : Address) (u : String) (gas : Nat) (p : Nat × Nat) : Invocation :=
  {opening := some {}
   frame :=
     {owner := target,codeAt := target,sender := Fin.ofNat _ p.1,
      gas,value := 0,readOnly := false,
      data := EVM.write 4 (EVM.methodID (u ++ "(uint256)")) ++ EVM.write 32 p.2}}

def Delivered (j : State) (target : Address) (u : String) (gas : Nat)
    (ys : List (Nat × Nat)) (rs : List Outcome) (final : State) : Prop :=
  series (ys.map (encoded target u gas)) j = some (rs,final) ∧
  (∀ a ∈ rs, a.exit.success = true) ∧ updates u (ys.map (encoded target u gas)) rs = ys

def Reachable (init : Bytes) (l : Calls.Ledger Accounts) (creator target : Address)
    (budget : Nat) (access : AccessList) (u : String) (gas : Nat) (ys : List (Nat × Nat)) : Prop :=
  ∃ j rs final, launch init l creator target budget access = some j ∧
    Delivered j target u gas ys rs final

variable {c : DSL.Contract} {init rt : Bytes} {bound sender y n gas : Nat}
    {slot v u : String} {target : Address} {j final : State} {z t start : DSL.State}
    {e : DSL.Expr} {g static : Bool} {ys : List (Nat × Nat)} {out : DSL.Outcome}

private theorem selected (target : Address) (u : String) (gas sender y : Nat) :
    EVM.read 4 (encoded target u gas (sender,y)).frame.data = EVM.methodID (u ++ "(uint256)") :=
  (EVM.read_write 4 _).trans (Nat.mod_eq_of_lt (EVM.methodID_lt _))

private theorem argument (target : Address) (u : String) (gas sender : Nat)
    (wire : y < 2^256) :
    EVM.read 32 ((encoded target u gas (sender,y)).frame.data.drop 4) = y :=
  (EVM.read_write 32 _).trans (Nat.mod_eq_of_lt wire)

private theorem execute (link : Linked target rt slot j z)
    (abi : Surface.Closed c rt) (model : Refines c slot rt bound)
    (shape : DSL.Account.Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (funds : bound ≤ gas) (input : y < 2^256)
    (step : c.admits u {args := [y],sender,read := z,static} [] out t)
    (success : out.result = .success n) :
    let i := encoded target u gas (sender,y)
    ∃ a, run (i.enter j) i.frame = some a ∧ a.exit.success = true ∧
      accepted u i.frame a = [(sender,y)] ∧ Linked target rt slot a.pending t := by
  let i := encoded target u gas (sender,y)
  have who : sender < 2^160 := of_decide_eq_true step.2.1
  have owner : i.frame.sender.val = sender := Nat.mod_eq_of_lt who
  have wire : DSL.Ty.uint.fits y = true := decide_eq_true input
  have openFrame : static = false := by
    obtain ⟨_,eq,_,value,_⟩ := shape.effect step success
    cases eq
    rw [((DSL.Account.update shape step.2.1 wire).mp step).1,DSL.Cell.success value] at success
    cases static
    · rfl
    · cases success
  subst static
  have sel : EVM.read 4 i.frame.data = EVM.methodID (u ++ "(uint256)") := selected _ _ _ _ _
  have arg : EVM.read 32 (i.frame.data.drop 4) = y := argument _ _ _ _ input
  have size : 36 ≤ i.frame.data.length := by simp [i,encoded]
  have valid := single shape diff (Pure.input i.frame) ⟨rfl,.inr ⟨size,sel⟩⟩
  have entry : Linked target rt slot (i.enter j) z := link.opening {}
  obtain ⟨a,next,exec,report,post⟩ := entry.step (f := i.frame) ⟨rfl,rfl⟩ abi model
  rcases report.2.2.2 with ⟨absurd,_⟩|⟨m,o,state,dec,adm,_,exit⟩
  · exact False.elim (absurd valid)
  obtain ⟨mem,_,_,id,_⟩ := dec
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · simp only [DSL.Account.getter,DSL.Signature.canonical,String.append_assoc] at id
    change EVM.read 4 i.frame.data = EVM.methodID (v ++ "(address)") at id
    exact False.elim (diff (id.symm.trans sel))
  change c.admits u
    {args := [EVM.read 32 (i.frame.data.drop 4)],sender := i.frame.sender.val,
     read := z,static := false} [] o state at adm
  rw [arg,owner] at adm
  obtain ⟨rfl,rfl⟩ := (DSL.Account.update shape step.2.1 wire).mp step
  obtain ⟨rfl,rfl⟩ := (DSL.Account.update shape step.2.1 wire).mp adm
  unfold Corresponds at exit
  cases halt : a.exit with
  | exception =>
    rw [halt] at exit
    have denial := exit.2.2.2.resolve_left (Nat.not_lt_of_ge funds)
    rw [success] at denial
    cases denial
  | reverted =>
    rw [halt] at exit
    have denial := exit.2.2.2
    rw [success] at denial
    cases denial
  | refused => rw [halt] at exit; exact False.elim exit
  | returned =>
    rw [halt] at exit
    rw [exit.1] at post
    refine ⟨a,exec,by rw [halt]; rfl,?_,post⟩
    change accepted u i.frame a = _
    rw [accepted,ite_eq_left ⟨by rw [halt]; rfl,sel⟩,owner,arg]

private theorem extend {calls : List Invocation} {rs : List Outcome}
    {i : Invocation} {a : Outcome}
    (done : series calls j = some (rs,final)) (step : run (i.enter final) i.frame = some a) :
    series (calls ++ [i]) j = some (rs ++ [a],a.pending) ∧
    updates u (calls ++ [i]) (rs ++ [a]) = updates u calls rs ++ accepted u i.frame a := by
  induction calls generalizing j rs with
  | nil =>
    simp [series] at done
    obtain ⟨rfl,rfl⟩ := done
    simp [series,step,updates]
  | cons h tail ih =>
    cases first : run (h.enter j) h.frame with
    | none => simp [series,first] at done
    | some b =>
      cases rest : series tail b.pending with
      | none => simp [series,first,rest] at done
      | some pair =>
        obtain ⟨outcomes,last⟩ := pair
        simp [series,first,rest] at done
        obtain ⟨rfl,rfl⟩ := done
        obtain ⟨runTail,eq⟩ := ih rest
        simp [series,first,runTail,updates,eq]

theorem Linked.replay (link : Linked target rt slot j start)
    (abi : Surface.Closed c rt) (model : Refines c slot rt bound)
    (shape : DSL.Account.Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (funds : bound ≤ gas)
    (history : DSL.Account.Committed c u start ys t) :
    ∃ rs final, Delivered j target u gas ys rs final ∧ Linked target rt slot final t := by
  induction history with
  | nil => exact ⟨[],j,⟨rfl,by simp,rfl⟩,link⟩
  | @write s t ys sender y n static out prior input step success ih =>
    obtain ⟨rs,final,⟨done,complete,eq⟩,post⟩ := ih
    obtain ⟨a,exec,paid,record,after⟩ := execute post abi model shape diff funds input step success
    obtain ⟨runAll,all⟩ := extend (u := u) (i := encoded target u gas (sender,y)) done exec
    refine ⟨rs ++ [a],_,⟨?_,?_,?_⟩,after⟩
    · rw [List.map_append,List.map_singleton]
      exact runAll
    · intro b mem
      rcases List.mem_append.mp mem with before|here
      · exact complete b before
      · obtain rfl := List.mem_singleton.mp here
        exact paid
    · rw [List.map_append,List.map_singleton,all,eq,record]

variable {prices : Prices} {intrinsic paid fee budget : Nat} {l : Calls.Ledger Accounts}
    {access : AccessList}

/-- A list of updates is realizable after deployment if and only if
    the DSL has a committed history for that exact list. Every witness
    uses a fixed per-frame gas budget, a cold journal and canonical ABI. -/
theorem Package.reachable (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Account.Shape c slot v u e g)
    (native : Calls.precompile target = false) (free : vacant l target)
    (deploy : max intrinsic paid + accessFee access ≤ budget)
    (funds : 22113+prices.updateCost+fee ≤ gas)
    (creator : Address) (ys : List (Nat × Nat)) :
    Reachable init l creator target budget access u gas ys ↔
      ∃ t, DSL.Account.Committed c u DSL.empty ys t := by
  obtain ⟨_,_,j,placed,_,audit⟩ := cert.history shape native free deploy creator
  have atTarget : ∀ i ∈ ys.map (encoded target u gas), Direct target i.frame := by
    intro i mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩
  obtain ⟨rs,final,last,h⟩ := audit _ atTarget
  constructor
  · rintro ⟨j',rs',final',deployment,run,_,records⟩
    obtain rfl := Option.some.inj (deployment.symm.trans placed)
    have same := Option.some.inj (run.symm.trans h.ran)
    cases same
    refine ⟨last,?_⟩
    exact records ▸ h.committed
  · rintro ⟨t,committed⟩
    obtain ⟨diff,model⟩ := cert.proofs shape
    obtain ⟨rs',final',delivery,_⟩ := (Timeline.initialLink h.history).replay cert.closedABI
      model shape diff funds committed
    exact ⟨_,_,_,placed,delivery⟩

end FormalEVM.Proof.Account
