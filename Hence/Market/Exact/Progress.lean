import Hence.Market.Exact
import Hence.Market.Exact.Read
import Hence.Market.Exact.Send
import Hence.Market.Exact.Registry
import Hence.IR.Auto.ReadBranch
import Hence.World.GateFinish
import Hence.World.CodeEmpty

/-! Definite outcomes for exact call blocks with local children. The
    check reads bytecode and known calldata. A continuation may inspect the actual
    reply and journal without another check of the child code. -/
namespace Hence.Market.Exact
open World World.Execution World.Calls
attribute [local irreducible] run project
set_option maxRecDepth 30000

def leaf (code : Address → Bytes) (addr : Address) : Bool :=
  !Calls.precompile addr && Coverage.localOnly (code addr)

/-- Only the ETH payment block guarantees empty calldata. -/
def receiver (code : Address → Bytes) (addr : Address) : Bool :=
  !Calls.precompile addr && Coverage.emptyInput (code addr)

/-- On a callback the gate determines the exit before the fallback can
    run. Check the jump as well as the target bytes, including PUSH data. -/
def rejectsCallback (c : Bytes) :=
  let pc := EVM.read 1 (c.drop 3)
  IR.Region.sees c 0 [.op 0x5f,.op 0x5c,.lit 1 pc,.op 0x57] && IR.Region.reject c pc

theorem rejectsCallback.installed {c : Bytes} (pass : rejectsCallback c = true) :
    Gate.Installed c (EVM.read 1 (c.drop 3)) := by
  simp only [rejectsCallback,IR.Region.sees,IR.Region.reject,Bool.and_eq_true,
    decide_eq_true_eq] at pass
  obtain ⟨⟨a,b,⟨u,_⟩,v,_⟩,⟨x,y,z,r,_⟩,dest⟩ := pass
  exact ⟨⟨a,b,u,rfl,v,dest⟩,⟨x,y,z,r⟩⟩

/-- A definite exit can be a refusal. A nonzero transient word only suffices
    for code with the exact gate at entry and a verified rejection arm. -/
def paymentTarget (j : State) (x : Address) :=
  receiver j.ledger.code x ||
    (!Calls.precompile x && j.ledger.state.transient x 0 != 0 && rejectsCallback (j.ledger.code x))

theorem paymentTarget.keep {j q : State} {x : Address} (ok : paymentTarget j x = true)
    (img : q.ledger.code x = j.ledger.code x)
    (slot : q.ledger.state.transient x 0 = j.ledger.state.transient x 0) :
    paymentTarget q x = true := by
  simpa only [paymentTarget,receiver,img,slot] using ok

theorem paymentTarget.acquire {j : State} {x : Address} (ok : paymentTarget j x = true)
    (owner : Address) : paymentTarget (writeTransient j owner 0 1) x = true := by
  by_cases same : x = owner
  · simp only [paymentTarget,receiver,writeTransient,same,eq_self,and_self,↓reduceIte,
      Bool.or_eq_true,Bool.and_eq_true] at ok ⊢
    exact ok.imp_right fun h => ⟨⟨h.1.1,rfl⟩,h.2⟩
  exact paymentTarget.keep ok rfl (by simp [writeTransient,same])

/-- The lookup argument is fixed before the STATICCALL. The branch taken
    by a successful read may differ between tokens. A single storage read
    can be covered even when another branch deploys a contract. -/
def factoryRead (code : Address → Bytes) (target asset : Address) : Bool :=
  !Calls.precompile target && Coverage.staticRead (code target) (Exchange.Factory.query asset)

private theorem runLeaf {j : State} {f : Frame} {code : Address → Bytes}
    (ok : leaf code f.codeAt = true) (installed : j.ledger.code = code) :
    ∃ a, run j f = some a := by
  obtain ⟨native,localCode⟩ := Bool.and_eq_true_iff.mp ok
  exact Coverage.local_total localCode (congrFun installed _) (by simpa using native)

/-- Failures discard all child effects at this frame boundary.
    Fee settlement takes place outside the frame. -/
def Terminal (j : State) (a : Outcome) : Prop :=
  (∃ bs, a.exit = .returned bs) ∨
    (a.pending = j ∧ (a.exit = .reverted [] ∨ (a.exit = .exception ∧ a.gasLeft = 0)))

def Closed (j : State) (r : Option Outcome) : Prop :=
  ∃ a, r = some a ∧ Terminal j a

namespace Closed
variable {j : State} {p : Process} {fee : Nat} {r : Option Outcome}
    {k : Process → Option Outcome} {asset : Address} {ret : Nat} {tail : List Nat}

theorem exception {obs} : Closed j (some ⟨j,.exception,0,obs⟩) :=
  ⟨_,rfl,.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem rejected : Closed j (Gate.rejected j p fee) := by
  unfold Gate.rejected
  split
  · exact exception
  · exact ⟨_,rfl,.inr ⟨rfl,.inl rfl⟩⟩

theorem returned {endState data} :
    Closed j (Gate.finalResult j p fee endState (.returned data)) := by
  unfold Gate.finalResult
  split
  · exact exception
  · exact ⟨_,rfl,.inl ⟨_,rfl⟩⟩

theorem low (ok : Closed j r) : Closed j (Exact.low j p fee r) := by
  unfold Exact.low
  split
  · exact exception
  · exact ok

theorem transfer {req : Transfer.Request} (ok : leaf p.journal.ledger.code asset = true)
    (done : ∀ q, Closed j (k q)) : Closed j (token j p asset req ret tail k) := by
  let q := Token.ready p asset req ret tail
  obtain ⟨a,ran⟩ := runLeaf (j:=Transfer.entry q asset)
    (f:=Transfer.child q asset req) ok rfl
  unfold token
  dsimp only
  split
  · exact exception
  split
  · exact exception
  split
  · exact rejected
  rw [ran,Option.bind_some]
  split
  · exact low (done _)
  · exact rejected

theorem queryLedger {x : Nat} (ok : leaf p.journal.ledger.code asset = true)
    (done : ∀ q, q.journal.ledger = p.journal.ledger → q.env.sender = p.env.sender →
      Closed j (k q)) : Closed j (Exact.query j p asset x ret tail k) := by
  obtain ⟨a,ran⟩ := runLeaf (j:=Query.entry p asset) (f:=Query.child p asset)
    ok rfl
  unfold Exact.query
  dsimp only
  split
  · exact exception
  split
  · exact rejected
  rw [ran,Option.bind_some]
  split
  next result =>
    obtain ⟨n,val⟩ := Option.isSome_iff_exists.mp result
    exact low (done _ (Query.preserved ran val x ret tail).ledger rfl)
  · exact rejected

theorem query {x : Nat} (ok : leaf p.journal.ledger.code asset = true)
    (done : ∀ q, q.journal.ledger.code = p.journal.ledger.code → q.env.sender = p.env.sender →
      Closed j (k q)) : Closed j (Exact.query j p asset x ret tail k) :=
  queryLedger ok fun q ledger sender => done q (congrArg Ledger.code ledger) sender

theorem registry {target : Address} {cont : Process → Nat → Option Outcome}
    (ok : factoryRead p.journal.ledger.code target asset = true)
    (done : ∀ q x, q.journal.ledger.code = p.journal.ledger.code → Closed j (cont q x)) :
    Closed j (Exact.registry j p target asset ret tail cont) := by
  let q := Find.ready p asset ret tail
  obtain ⟨native,path⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,ran⟩ := Coverage.staticRead_total (j:=StaticRead.entry q target)
    (f:=StaticRead.child q target (Exchange.Factory.query asset)) path rfl rfl
      (by simpa [StaticRead.child] using native)
  unfold Exact.registry
  dsimp only
  apply low
  split
  · exact exception
  split
  · exact rejected
  rw [ran,Option.bind_some]
  split
  · have eq := congrArg Ledger.code (StaticRead.ledger ran (ret::tail))
    exact low (done _ _ eq)
  all_goals exact rejected

theorem sendTo {n : Nat} (ok : paymentTarget p.journal asset = true)
    (done : ∀ q, q.journal.ledger.code = p.journal.ledger.code → Closed j (k q)) :
    Closed j (Exact.send j p asset n tail k) := by
  have installed : (Send.entry p asset n).ledger.code = p.journal.ledger.code := by
    simp only [Send.entry,Ledger.transfer]
    split <;> rfl
  have defined : ∃ a, run (Send.entry p asset n) (Send.child p asset n) = some a := by
    rcases Bool.or_eq_true_iff.mp ok with old | held
    · obtain ⟨native,covered⟩ := Bool.and_eq_true_iff.mp old
      exact Coverage.emptyInput_total covered rfl (congrFun installed asset)
        (by simpa [Send.child] using native)
    simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at held
    obtain ⟨⟨native,busy⟩,gate⟩ := held
    have g := rejectsCallback.installed gate
    rw [← installed] at g
    exact ⟨_,g.run_locked native (by
      change (Send.entry p asset n).ledger.state.transient asset 0 ≠ 0
      simp only [Send.entry,Ledger.transfer]
      split <;> exact busy)⟩
  obtain ⟨a,ran⟩ := defined
  unfold Exact.send
  split
  · exact exception
  split
  · exact rejected
  rw [ran,Option.bind_some]
  split
  next success =>
    have same := (Send.effects ran tail).code
    rw [ite_eq_left success,installed] at same
    exact low (done _ same)
  · exact rejected

theorem send {n : Nat} (ok : receiver p.journal.ledger.code asset = true)
    (done : ∀ q, q.journal.ledger.code = p.journal.ledger.code → Closed j (k q)) :
    Closed j (Exact.send j p asset n tail k) :=
  sendTo (Bool.or_eq_true_iff.mpr (.inl ok)) done

end Closed
end Hence.Market.Exact
