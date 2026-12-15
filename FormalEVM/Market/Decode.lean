import FormalEVM.Market.Dispatch
import FormalEVM.Market.Binding
import FormalEVM.Exchange.Decode

namespace FormalEVM.Market
open EVM IR
open Exchange (Method method Decodes dirty wellTyped stack)
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

def origin : Frame := ⟨5,[],[]⟩

def arm (m : Method) : Bucket.Method :=
  (plan.methods.find? fun a => a.tag == (Exchange.entry m).tag).getD ⟨0,0⟩

def body (m : Method) := Bucket.body (arm m).pc (StaticABI.size (method m))

theorem listed (m : Method) : arm m ∈ plan.methods ∧
    (arm m).tag = (Exchange.entry m).tag := by cases m <;> decide +kernel

theorem guards (m : Method) :
    Bucket.gate code (arm m).pc (StaticABI.size (method m)) reject = true := by
  cases m <;> decide +kernel

theorem deny : Region.reject code reject = true := GatedBucket.deny checked

def resume : Method → Nat
  | .setup => 952
  | .balanceOf => fragment.owner
  | .allowance => fragment.pair
  | .approve => fragment.spender
  | .transfer => fragment.receiver
  | .transferFrom => fragment.fromPair
  | m => body m


variable {m : Method} {i : Input} {e : Storage.Env} {s : Storage.State}

theorem tagHit (ok : Decodes m i) : Region.sig i = (arm m).tag :=
  ok.1.trans ((Exchange.selectors m).trans (listed m).2.symm)

theorem guarded (hit : Region.sig i = (arm m).tag) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e origin s (Bucket.cost plan i + Bucket.gateCost (StaticABI.size (method m)))
      ⟨if Region.allowed (StaticABI.size (method m)) i then body m else reject,[],[]⟩ s := by
  have member := (listed m).1
  have full := GatedBucket.longEnough checked ((GatedBucket.selected checked).mpr ⟨member,hit⟩)
  exact Storage.Path.ofPure ((GatedBucket.enter checked member hit).trans
    (Bucket.guarded (guards m) deny full))

theorem guardBound (m : Method) (i : Input) :
    Bucket.cost plan i + Bucket.gateCost (StaticABI.size (method m)) ≤ 235 := by
  have h : Bucket.cost plan i ≤ 74 + 22*3 := GatedBucket.cost_bound checked bounded i
  unfold Bucket.gateCost
  split <;> omega

private theorem guardPath (p : ReachedFrom origin code i e s 235 ⟨body m,[],[]⟩ s) :
    ReachedFrom origin code i e s 278 ⟨if dirty m i = 0 then resume m else reject,stack m i,[]⟩ s := by
  cases m with
  | setup => exact (p.fixed (Paths.asset i e s)).relax (by decide)
  | balanceOf => exact (p.fixed (Paths.checkBalance i e s)).relax (by decide)
  | allowance => exact (p.fixed (Paths.checkPair i e s)).relax (by decide)
  | approve => exact (p.fixed (Paths.checkSpender i e s)).relax (by decide)
  | transfer => exact (p.fixed (Paths.checkReceiver i e s)).relax (by decide)
  | transferFrom => exact p.fixed (Paths.checkFrom i e s)
  | _ => exact p.relax (by decide)

theorem decode (ok : Decodes m i) (e : Storage.Env) (s : Storage.State) :
    ReachedFrom origin code i e s 512 ⟨resume m,stack m i,[]⟩ s := by
  have start := guarded (tagHit ok) e s
  rw [ite_eq_left ok.2.1] at start
  have p := guardPath (m := m) (ReachedFrom.start start (guardBound m i))
  rw [ite_eq_left ((wellTyped m i).mp ok.2.2)] at p
  exact p.relax (by decide)

theorem malformed (hit : Region.sig i = (arm m).tag) (bad : ¬ Decodes m i)
    (e : Storage.Env) (s : Storage.State) :
    FinishedFrom origin code i e s 300 true [] s := by
  have q := ReachedFrom.start (guarded hit e s) (guardBound m i)
  by_cases good : Region.allowed (StaticABI.size (method m)) i
  · rw [ite_eq_left good] at q
    have p := guardPath (m := m) q
    have fail : dirty m i ≠ 0 := fun clean =>
      bad ⟨hit.trans ((listed m).2.trans (Exchange.selectors m).symm),good,(wellTyped m i).mpr clean⟩
    rw [ite_eq_right fail] at p
    exact p.abort deny (by cases m <;> simp [Exchange.stack]) (by decide)
  rw [ite_eq_right good] at q
  exact q.abort deny (by simp) (by decide)

end FormalEVM.Market
