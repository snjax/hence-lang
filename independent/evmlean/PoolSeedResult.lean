import PoolSeed

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (StorageRep Custody Committed arg)
open FormalEVM.DSL.Examples.V1 (seedPlan seeded seed_iff)
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

variable {ka kb : Token.Scope} {s t : State} {z a b : DSL.State}
  {data : ByteArray} {st : Storage.State}

variable {v : State} {a' b' : DSL.State}

theorem seed.effects
    (paid : Payments (collect s (amount s)) (collect s (limit s)) 30 40 ka kb
      a b a' b' (journal s) v) :
    Committed (seedPlan (sender s) (amount s) (limit s)).toOutcome a b a' b' ∧
    Children (seedPlan (sender s) (amount s) (limit s)).toOutcome a b a' b' (journal s) (journal v) := by
  obtain ⟨middle,paidA,paidB⟩ := paid.logs
  exact ⟨⟨paidA.child,paidB.child⟩,⟨middle,paidA,paidB⟩⟩

theorem seed.logs (hist : Slots.Mirror t
      (initialStore (Slots.env v) (Slots.project v) (amount s) (limit s)))
    (self : (Slots.env v).self = 256) (caller : (Slots.env v).caller = sender s) :
    journal t = journal v ++ [V1.seedLog 256 (sender s) (amount s) (limit s)] := by
  have hh := hist.logs.symm
  change journal t = journal v ++ [V1.seedLog (Slots.env v).self (Slots.env v).caller
    (amount s) (limit s)] at hh
  rwa [self,caller] at hh

theorem initialRep {x y lp : Nat} {e : Storage.Env}
    (valid : Custody (seeded lp x y) a' b') (bound : lp < 2^160) (caller : e.caller = lp) :
    StorageRep (initialStore e st x y) (seeded lp x y) := by
  obtain ⟨ha,hb⟩ := valid.seed_bounds
  have word := seedPacked (Nat.lt_of_le_of_lt ha (by decide)) (Nat.lt_of_le_of_lt hb (by decide))
  exact StorageRep.seed valid bound word word caller

theorem seed.storage (hist : Slots.Mirror t
      (initialStore (Slots.env v) (Slots.project v) (amount s) (limit s)))
    (valid : Custody (seeded (sender s) (amount s) (limit s)) a' b')
    (caller : (Slots.env v).caller = sender s) :
    StorageRep (Slots.project t) (seeded (sender s) (amount s) (limit s)) :=
  finalRep hist (initialRep valid (user s) caller)

theorem seed.finish (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (step : Step s .seed z (seedPlan (sender s) (amount s) (limit s)).toOutcome
      (seeded (sender s) (amount s) (limit s)))
    (env : v.executionEnv = s.executionEnv)
    (paid : Payments (collect s (amount s)) (collect s (limit s)) 30 40 ka kb
      a b a' b' (journal s) v)
    (bytes : data.data.toList = []) (hist : Slots.Mirror t
      (initialStore (Slots.env v) (Slots.project v) (amount s) (limit s)))
    (same : t.executionEnv = v.executionEnv)
    (other : ∀ c, c ≠ v.executionEnv.codeOwner → t.accountMap.get? c = v.accountMap.get? c) :
    Receipt ka kb s z a b .seed t data := by
  obtain ⟨approved,logs⟩ := seed.effects paid
  obtain ⟨valid,surplus⟩ := model.valid.call step approved
  have self : (Slots.env v).self = 256 := by rw [Slots.env,env,mounted.self];rfl
  have caller : (Slots.env v).caller = sender s := by rw [Slots.env,env];rfl
  refine ⟨_,_,a',b',0,journal v,_,step,rfl,bytes,approved,logs,
    V1.seed_logs 256 (user s) (amount_lt s) (limit_lt s),seed.logs hist self caller,same.trans env,
    ⟨valid,seed.storage hist valid caller,?_,?_⟩,surplus⟩
  · exact paid.first.same (other 30 (by rw [env,mounted.self];decide))
  · exact paid.second.same (other 40 (by rw [env,mounted.self];decide))

theorem seed.sound (h : seed s (Slots.project s) (.ok (.success t data)))
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (left : Tracks ka (sender s)) (right : Tracks kb (sender s)) :
    Receipt ka kb s z a b .seed t data := by
  dsimp only [seed] at h
  split at h
  case isFalse => exact False.elim h.impossible
  rename_i empty
  split at h
  case isFalse => exact False.elim h.impossible
  rename_i good
  unfold seedRun at h
  obtain ⟨v,a',b',rw,env,_,paid,_,last⟩ := h.succeeds (model.rep.stable rfl rfl rfl)
    model.valid.left model.valid.right model.first model.second left right (by decide) (by decide)
  obtain ⟨bytes,hist,same,other⟩ := last.result
  exact seed.finish model mounted (model.seed mounted empty good rw) env paid bytes hist same other

end FormalEVM.Bridge.ERC20.Pool
