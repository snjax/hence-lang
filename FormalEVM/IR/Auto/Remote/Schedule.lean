import FormalEVM.IR.Auto.Remote.Path
import FormalEVM.IR.Auto.Remote.Call

/-! Metered STATICCALL traces. A tariff covers one uninterrupted local
region. Once the parent forwards gas, subsequent prices may depend on the
child's exact run, including the child's GAS and access list effects. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 800000

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {p : Process} {pc d : Nat} {ret : StaticRead.Resume} {xs ws scratch : List Nat} {t : Storage.State} {req : Request}
  {resume : Reply → DSL.Fixed.Flow (Result σ)} {prog : DSL.Fixed.Flow (Result σ)}
  {target : Address} {obs : List Observation} {pay : Payment} {cost need : Nat}

/-- The EIP-150 grant, run, and returned gas are taken from the actual
World execution. `none` at a child is propagated, never counted as OOG. -/
def readBill (j : State) (p : Process) (target : Address) (req : Request) (ret : StaticRead.Resume)
    (xs : List Nat) : Payment := fun gas =>
  let q := fund p gas
  if gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then Gate.rejected j (StaticRead.declined q target (ret.rest xs)) ret.failed
  else (run (StaticRead.entry q target) (StaticRead.child q target (calldata req))).bind
    fun a => ret.strict j (StaticRead.finish q target (calldata req) (ret.rest xs) a) xs a.exit

structure Checkpoint (j : State) (f : World.Frame) (held : Bool)
    (p : Process) (target : Address) (req : Request) (ret : StaticRead.Resume) (xs : List Nat) : Prop where
  abi : readOK req
  address : req.target = target.val
  parent : p.env = {f with gas := p.env.gas}
  depth : p.journal.depth = j.depth
  state : if held then Gate.locked p.journal f.owner else p.journal.ledger = j.ledger
  site : StaticRead.Site p target (calldata req) (ret.rest xs) 28
  small : ret.fits p.cpu.memory.length
  guard : ∃ d, ret.check (image p) (jumpdests (image p)) p.cpu.pc d = true

theorem Checkpoint.bill (h : Checkpoint j f held p target req ret xs) (init : State) :
    payment init p = readBill init p target req ret xs := by
  obtain ⟨d,ok⟩ := h.guard
  funext gas
  have hp : StaticRead.Site (fund p gas) target (calldata req) (ret.rest xs) 28 :=
    ⟨h.site.op,h.site.call,h.site.stack,h.site.payload,h.site.room,h.site.width⟩
  exact StaticRead.Site.resume ret hp (d:=d) ok h.small init

theorem Checkpoint.eq (h : Checkpoint j f held p target req ret xs) :
    payment j p = readBill j p target req ret xs := h.bill j

/-- Every region begins at the call entry or directly after a decoded
single-word reply. The budget equations apply before choosing the gas. -/
inductive Schedule (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ) :
    List Observation → DSL.Fixed.Flow (Result σ) → Payment → Prop where
  | returned {obs : List Observation} {cost need : Nat} {post : State}
      {r : Result σ} {t : Storage.State} {raw : EVM.Bytes} (price : cost ≤ need) (value : Q r t raw) :
      Schedule j f held Q obs (.done r)
        (debit j obs cost need (fun gas => some ⟨post,.returned raw,gas,obs⟩))
  | denied {obs : List Observation} {cost need : Nat} (price : cost ≤ need) :
      Schedule j f held Q obs .fail (debit j obs cost need (fun gas => some ⟨j,.reverted [],gas,obs⟩))
  | invoke {cost need : Nat} {p : Process} {target : Address} {req : Request}
      {ret : StaticRead.Resume} {xs : List Nat} {resume : Reply → DSL.Fixed.Flow (Result σ)} (price : cost ≤ need)
      (point : Checkpoint j f held p target req ret xs)
      (denied : resume .reverted = .fail) (bad : resume .malformed = .fail)
      (tail : ∀ gas a, let q := fund p gas
        run (StaticRead.entry q target) (StaticRead.child q target (calldata req)) = some a →
        a.exit.success = true → (Calls.data a.exit).length = 32 →
        let n := EVM.read 32 (Calls.data a.exit)
        let u := ret.back (StaticRead.finish q target (calldata req) (ret.rest xs) a) n xs
        Schedule j f held Q u.observations (resume (.returned [n])) (payment j u)) :
      Schedule j f held Q p.observations (.call req resume)
        (debit j p.observations cost need (readBill j p target req ret xs))

theorem Schedule.prepend (ok : cost ≤ need) (h : Schedule j f held Q obs prog pay) :
    Schedule j f held Q obs prog (debit j obs cost need pay) := by
  cases h with
  | returned _ value => rw [debit.join ok]; exact .returned (by omega) value
  | denied => rw [debit.join ok]; exact .denied (by omega)
  | invoke _ point denied bad tail =>
    rw [debit.join ok]
    exact .invoke (by omega) point denied bad tail

/-- Compute both judgements in one induction over the untrusted trace. -/
def priced (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Relay where
  entry := j
  holds p := Handles j f held Q p.observations prog (eval j p) ∧
    Schedule j f held Q p.observations prog (payment j p)
  prepend := by
    intro p q cost need ok gas obs eq h
    refine ⟨(pending j f held Q prog).relay.prepend ok gas obs eq h.1,?_⟩
    rw [eq,←obs]
    exact h.2.prepend ok

abbrev Priced (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (pc : Nat) (xs ws : List Nat) (t : Storage.State) (prog : DSL.Fixed.Flow (Result σ)) :=
  Through j f held (priced j f held Q prog) pc xs ws t

theorem forgetPrice (h : Priced j f held Q pc xs ws t prog) : At j f held Q pc xs ws t prog :=
  fun p pt stage => (h p pt stage).1

theorem pricedInvoke (ready : Ready j f held) (abi : readOK req)
    (ok : checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (reverted : resume .reverted = .fail) (malformed : resume .malformed = .fail)
    (cont : ∀ n, n < 2^256 → ∀ warm,
      Priced j f held Q ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} (resume (.returned [n]))) :
    Priced j f held Q pc (argsFor req ret xs) (encoded req ++ scratch) t (.call req resume) := by
  intro p h staged
  refine ⟨At.invokeScratch ready abi ok small room reverted malformed
    (fun n hn w => forgetPrice (cont n hn w)) p h staged,?_⟩
  obtain ⟨instructions,guard⟩ := Bool.and_eq_true_iff.mp ok
  let target : Address := ⟨req.target,abi.2.2.2⟩
  have point : Checkpoint j f held p target req ret xs := by
    refine ⟨abi,rfl,h.env,h.depth,?_,h.callSite instructions abi.2.2.2 room,?_,d,?_⟩
    · split
      next busy => rw [←h.owner]; exact (h.protected ready busy).1
      next free => exact staged (Bool.eq_false_iff.mpr free)
    · rw [h.cpu];simp only [payload_size]; exact small
    · rw [h.code,h.cpu]; exact guard
  rw [point.eq,← debit.zero (pay:=readBill j p target req ret xs) (entry:=j) (obs:=p.observations)]
  refine .invoke (Nat.le_refl _) point reverted malformed ?_
  intro gas a q ran _ full
  obtain ⟨_,pt,stage⟩ := (h.fund gas).resumed staged ran full
  exact (cont _ (EVM.read_lt 32 _) _ _ pt stage).2

end FormalEVM.IR.Auto.FrameProof.Remote
