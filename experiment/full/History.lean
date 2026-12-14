import full.Total

namespace Proof.V1
open AMM
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

-- Local CALL model for a collection of exchange contracts and their peers.
-- Static reads have the same synchronous oracle as AMM.Frame.
structure World where
  eth : Store
  stores : Nat → Store
  events : List (Nat × Log)

def World.save (w : World) (who : Nat) (s : Store) : World :=
  { w with stores := fun i => if i = who then s else w.stores i }

structure Message where
  sender : Nat
  target : Nat
  data : Dispatch.Input
  static : Bool

abbrev Engine := Frame → Store → Result

structure Environment where
  pool : Nat → Bool
  viewAt : World → Nat → Frame
  peer : Engine
  supported : ∀ e s, Complete (peer e s)

def credit (w : World) (c : Message) : World :=
  let n := c.data.value
  let t := put w.eth c.sender (w.eth c.sender - n)
  { w with eth := put t c.target (t c.target + n) }

def localFrame (env : Environment) (w : World) (c : Message) : Frame :=
  { env.viewAt w c.target with
    caller := c.sender, self := c.target, d := c.data, static := c.static, eth := w.eth c.target }

def nested (e : Frame) (q : Request) : Message :=
  let calldata := match q.selector with
    | none => Dispatch.calldata [] q.value
    | some sig =>
      let bytes := fun (n len : Nat) =>
        (List.range len).map fun i => UInt8.ofNat (n >>> (8*(len-1-i)))
      Dispatch.calldata (bytes sig 4 ++ q.args.flatMap (bytes · 32)) q.value
  ⟨e.self,q.target,calldata,e.static || q.static⟩

-- The request exposes the last committed writes of the suspended caller.
-- On a failed child, resume observes that same snapshot. A failed parent
-- discards the effects of successful grandchildren as well.
inductive Task
  | enter (world : World) (msg : Message)
  | resume (initial current : World) (e : Frame) (tree : Result)

inductive Outcome
  | done (world : World) (success : Bool) (output : List Nat)
  | exhausted
  | unsupported

def beginCall (env : Environment) (engine : Engine) (w : World) (c : Message) :=
  let e := localFrame env w c
  let contract := if env.pool c.target then engine else env.peer
  contract e (w.stores c.target)

def drive (env : Environment) (engine : Engine) : Nat → Task → Outcome
  | 0, _ => .exhausted
  | fuel+1, .enter w c =>
    if w.eth c.sender < c.data.value ∨ (c.static ∧ c.data.value ≠ 0) then .done w false []
    else
      let now := credit w c
      drive env engine fuel (.resume w now (localFrame env now c) (beginCall env engine now c))
  | fuel+1, .resume w now e tree =>
    match tree with
    | .revert | .fault => .done w false []
    | .unsupported => .unsupported
    | .ok s out logs =>
      if e.static then .done w true out
      else .done { now.save e.self s with events := now.events ++ logs.map (e.self,·) } true out
    | .call q k =>
      match drive env engine fuel (.enter (now.save e.self q.visible) (nested e q)) with
      | .exhausted => .exhausted
      | .unsupported => .unsupported
      | .done t success ret =>
        drive env engine fuel (.resume w t e (k ⟨success,ret.headD 0,t.stores e.self⟩))

def admissible : Task → Prop
  | .enter .. => True
  | .resume _ _ _ r => Complete r

def snapshot : Task → World
  | .enter w _ | .resume w .. => w

def compiled (mem : Frame → Store) : Engine := fun e s => IR.V1.invoke e s (mem e)

theorem engines (mem : Frame → Store) : compiled mem = reaction :=
  funext fun e => funext fun s => allInputs e s (mem e)

theorem completeEntry (env : Environment) (mem : Frame → Store) (w : World) (c : Message) :
    Complete (beginCall env (compiled mem) w c) := by
  unfold beginCall
  dsimp only
  split
  · apply noHoles
  · apply env.supported

theorem safety (env : Environment) (mem : Frame → Store) (fuel : Nat) (task : Task)
    (h : admissible task) :
    let r := drive env (compiled mem) fuel task
    r ≠ .unsupported ∧ ∀ t data, r = .done t false data → t = snapshot task ∧ data = [] := by
  induction fuel generalizing task with
  | zero => simp [drive]
  | succ n ih =>
    cases task with
    | enter w c =>
      rw [drive]
      split
      · simp [snapshot]
      · exact ih _ (completeEntry env mem _ _)
    | resume w now e tree =>
      change Complete tree at h
      cases h with
      | ok s out logs => simp only [drive]; split <;> simp
      | revert | fault => simp [drive,snapshot]
      | call q k ok =>
        have child := ih (.enter (now.save e.self q.visible) (nested e q)) trivial
        rw [drive]
        cases eq : drive env (compiled mem) n (.enter (now.save e.self q.visible) (nested e q)) with
        | unsupported => exact False.elim (child.1 eq)
        | exhausted => simp
        | done t success ret =>
          exact ih (.resume w t e _) (ok ⟨success,ret.headD 0,t.stores e.self⟩)

theorem readonly (env : Environment) (engine : Engine) (fuel : Nat) (w now : World)
    (e : Frame) (tree : Result) (fixed : e.static) (t : World) (success : Bool) (out : List Nat)
    (h : drive env engine fuel (.resume w now e tree) = .done t success out) : t = w := by
  induction fuel generalizing now tree with
  | zero => contradiction
  | succ n ih =>
    rw [drive.eq_def] at h
    cases tree with
    | ok | revert | fault => simp [fixed] at h; exact h.1.symm
    | unsupported => contradiction
    | call q k =>
      dsimp only at h
      split at h <;> first | contradiction | exact ih _ _ h

inductive Transcript
  | endAt (world : World)
  | more (success : Bool) (out : List Nat) (rest : Transcript)
  | exhausted
  | unsupported

def history (env : Environment) (engine : Engine) (fuel : Nat) :
    World → List Message → Transcript
  | w, [] => .endAt w
  | w, c::cs =>
    match drive env engine fuel (.enter w c) with
    | .done t yes out => .more yes out (history env engine fuel t cs)
    | .exhausted => .exhausted
    | .unsupported => .unsupported

def covered : Transcript → Prop
  | .endAt _ | .exhausted => True
  | .unsupported => False
  | .more _ _ r => covered r

theorem histories (env : Environment) (mem : Frame → Store) (fuel : Nat) (w : World)
    (calls : List Message) :
    history env (compiled mem) fuel w calls = history env reaction fuel w calls ∧
    covered (history env (compiled mem) fuel w calls) := by
  refine ⟨by rw [engines],?_⟩
  induction calls generalizing w with
  | nil => trivial
  | cons c cs ih =>
    rw [history]
    cases eq : drive env (compiled mem) fuel (.enter w c) with
    | exhausted => trivial
    | unsupported => exact False.elim ((safety env mem fuel (.enter w c) trivial).1 eq)
    | done t _ _ => exact ih t

theorem callbackSees (env : Environment) (w : World) (e : Frame) (q : Request)
    (f : q.target = e.self) :
    let m := nested e q
    let t := credit (w.save e.self q.visible) m
    (localFrame env t m).caller = e.self ∧ t.stores m.target = q.visible := by
  simp [nested,credit,World.save,localFrame,f]

end Proof.V1
