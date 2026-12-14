import FormalEVM.Stable.Scope
import FormalEVM.Stable.SwapLogs
import FormalEVM.DSL.Examples.StableCycle

namespace FormalEVM.Stable.Cycle
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

/- Reconstruct the two payments from actual Transfer logs. Check the sender,
   direction, coin addresses, quantities and the pool's Exchange event together.
   A four-log seed receipt is kept separate from exchange volume. -/
def decode (sender : Nat) : List EVM.Storage.Log → Option (List DSL.Effect)
  | [] => some []
  | [a,b,c,e] =>
    let lots := EVM.read 32 b.data
    if a = transferLog 30 sender 257 (lots * 10^12) ∧
        b = transferLog 40 sender 257 lots ∧ c = transferLog 50 sender 257 lots ∧
        e = seedLog 257 sender (3 * (10^12 * lots)) then some []
    else none
  | [a,b,e] => do
    let x := EVM.read 32 a.data
    let y := EVM.read 32 b.data
    let fee := EVM.read 32 (e.data.drop 64)
    if a = transferLog a.address sender 257 x ∧ b = transferLog b.address 257 sender y ∧
        e = swapLog 257 sender a.address b.address x y fee then
      return [.call a.address Terms.pull [sender,257,x] (.certified "Token") .closed (.returned 1),
        .call b.address Terms.push [sender,y] (.certified "Token") .closed (.returned 1),
        .log "Exchange" [sender,a.address,b.address,x,y,fee]]
    else none
  | _ => none

def extract (j : State) (f : Frame) (r : Outcome) : Option (List DSL.Effect) :=
  if f.owner = 257 then
    decode f.sender.val (r.pending.ledger.state.logs.drop j.ledger.state.logs.length)
  else some []

/-- The old logs of a continuation are skipped. A fresh transaction clears
    the log buffer before its first call. Direct token calls do not count
    as payments from a pool exchange. -/
def statement : List Invocation → State → List Outcome → Option (List DSL.Effect)
  | [],_,[] => some []
  | i::rest,j,r::rs => do
    let now ← extract (i.enter j) i.frame r
    let later ← statement rest r.pending rs
    return now ++ later
  | _,_,_ => none

variable {s t u : DSL.State} {log more : List DSL.Effect} {d : Route}
    {amount minimum r v n : Nat} {k : Scopes} {j final : State} {z last : System}
    {f : Frame} {out : Outcome} {calls : List Invocation} {receipts : List Outcome}

private theorem word (h : n < 2^256) : EVM.read 32 (EVM.write 32 n) = n :=
  (EVM.read_write ..).trans (Nat.mod_eq_of_lt h)

private theorem lastWord (a b : Nat) (h : n < 2^256) :
    EVM.read 32 ((EVM.write 32 a ++ EVM.write 32 b ++ EVM.write 32 n).drop 64) = n := by
  have len : (EVM.write 32 a ++ EVM.write 32 b).length = 64 := by simp
  rw [← len,List.drop_left]
  exact word h

theorem decode_seed (sender : Nat) (size : n < 2^256) :
    decode sender [transferLog 30 sender 257 (n * 10^12),
      transferLog 40 sender 257 n, transferLog 50 sender 257 n,
      seedLog 257 sender (3 * (10^12 * n))] = some [] := by
  simp only [decode,transferLog,word size,eq_self,and_self,ite_true]

theorem decode_swap (price : Priced d s amount minimum r v) (sender : Nat) :
    decode sender [transferLog d.input sender 257 amount,
      transferLog d.output 257 sender (Setup.output d s v),
      swapLog 257 sender d.input d.output amount (Setup.output d s v) (Setup.charge d s v)] =
    some (plan d sender amount (d.y s-v)).trace := by
  have paid : Setup.output d s v < 2^256 := price.fit
  have admin : Setup.charge d s v < 2^256 := price.fees
  simp only [decode,transferLog,swapLog,word price.wire,word paid,lastWord _ _ admin,
    eq_self,and_self,ite_true,Option.pure_def]
  rfl

/-- A projection either leaves the pool unchanged or explains the whole
    exchange journal starting immediately after the optional seed. -/
inductive Window : DSL.State → List DSL.Effect → DSL.State → Prop
  | idle (s : DSL.State) : Window s [] s
  | active {s first t : DSL.State} {log : List DSL.Effect}
      (origin : first = s ∨ (s = DSL.empty ∧ ∃ lp lots, first = seeded lp lots))
      (issued : 0 < first (.scalar "shares")) (certificate : Journal first log t) :
      Window s log t

private theorem append (before : Journal s log t) (after : Journal t more u) :
    Journal s (log ++ more) u := by
  induction after with
  | start => simpa using before
  | call _ next ih =>
    rw [← List.append_assoc]
    exact ih.call next

theorem Window.trans (before : Window s log t) (after : Window t more u) :
    Window s (log ++ more) u := by
  cases before with
  | idle => exact after
  | active origin issued certificate =>
    cases after with
    | idle => rw [List.append_nil]; exact .active origin issued certificate
    | active next live tail =>
      rcases next with same|⟨empty,_⟩
      · subst_vars
        exact .active origin issued (append certificate tail)
      · have shares := (certificate.accounting issued).shares
        rw [empty] at shares
        exact False.elim (Nat.ne_of_gt issued shares.symm)

def Loss (log : List DSL.Effect) : Prop :=
  received log 30 < sent log 30 ∨ received log 40 < sent log 40 ∨
  received log 50 < sent log 50

theorem Window.loss (h : Window s log t) (traded : log ≠ []) : Loss log := by
  cases h with
  | idle => contradiction
  | active _ issued certificate => exact certificate.noRoundTrip issued traded

private theorem successful {lp lots : Nat} {static : Bool} (valid : Valid s)
    (ok : DSL.Examples.Stable.admits "seed"
      {args := [lots],sender := lp, read := s,static} seedReplies
      (seedPlan lp lots).toOutcome (seeded lp lots)) :
    s = DSL.empty ∧ 0 < seeded lp lots (.scalar "shares") := by
  have user : lp < 2^160 := by simpa [DSL.Ty.fits] using ok.2.1
  have run := ok.2.2.2
  rw [seed_lookup] at run
  obtain ⟨actual,exec,same,_⟩ := run
  have returned : actual.result = .success 0 := congrArg DSL.Outcome.result same.symm
  obtain ⟨zero,_,pos,_⟩ := seed_required exec returned user
  refine ⟨valid.2.resolve_right (Nat.not_lt.mpr (Nat.le_of_eq zero)),?_⟩
  simp [seeded, reserve, pos]

private theorem seededState {p q : Process} {a b c : DSL.State}
    (proof : Seed.Success k z p q a b c out) (valid : Valid z.pool) :
    z.pool = DSL.empty ∧ 0 < (Seed.next z p a b c).pool (.scalar "shares") :=
  successful (lp := p.env.sender.val) (lots := Batch.n p) (static := p.env.readOnly)
    valid ((proof.spec _ _).mpr ⟨rfl,rfl⟩)

private theorem extract_logs (loc : AtPool f) {ls}
    (logs : out.pending.ledger.state.logs = j.ledger.state.logs ++ ls) :
    extract j f out = decode f.sender.val ls := by
  rw [extract,ite_eq_left loc.owner,logs,List.drop_left]

private theorem unchanged (loc : AtPool f) (same : out.pending.ledger = j.ledger) :
    extract j f out = some [] := by
  simp [extract,loc.owner,same,decode]

theorem project {t : System} (valid : Valid z.pool) (h : Step k j z f out t) :
    ∃ log, extract j f out = some log ∧ Window z.pool log t.pool := by
  cases h with
  | rejected loc _ _ same =>
    exact ⟨[],unchanged loc (congrArg (fun st : State => st.ledger) same),.idle _⟩
  | token li visit _ =>
    exact ⟨[],by simp [extract,visit.owner,listed_other li],.idle _⟩
  | decoded loc _ _ _ effect =>
    cases effect with
    | unchanged same => exact ⟨[],unchanged loc same,.idle _⟩
    | seed proof =>
      have receipt : Seed.Receipt k z (Seed.prepared j f) out := ⟨_,_,_,_,proof⟩
      have logs := receipt.exactLogs ⟨loc.owner,loc.target⟩
      obtain ⟨initial,issued⟩ := seededState proof valid
      refine ⟨[],?_,.active (Or.inr ⟨initial,_,_,rfl⟩) issued (.start _)⟩
      rw [extract_logs loc (j := j) logs]
      exact decode_seed _ (EVM.read_lt 32 _)
    | @trade d q u w r v g dl tail price proof =>
      have receipt : Trade.Receipt k z d (Trade.stage j f d z.pool v g dl tail) v
          (Trade.mem d z.pool (Trade.dx f) v dl tail) out := ⟨_,_,_,proof⟩
      have logs := receipt.exactLogs ⟨loc.owner,loc.target⟩
      have active := valid.2.resolve_left (by
        intro equal
        have pos := price.hx
        simp [Route.x,equal,DSL.empty] at pos)
      have ok := (proof.spec _ _).mpr ⟨rfl,rfl⟩
      have next := (Journal.start _).call ((DSL.Contract.enter_free ..).mpr ok)
      refine ⟨_,?_,.active (Or.inl rfl) active next⟩
      rw [extract_logs loc (j := j) logs]
      exact decode_swap price f.sender.val

theorem projectSeries (trace : Explains (Linked k) (Step k) calls j z receipts final last) :
    ∃ log, statement calls j receipts = some log ∧ Window z.pool log last.pool := by
  induction trace with
  | nil => exact ⟨[],rfl,.idle _⟩
  | cons _ entry _ proof _ ih =>
    obtain ⟨now,extracted,before⟩ := project entry.valid.valid proof
    obtain ⟨later,rest,after⟩ := ih
    exact ⟨now++later,by simp [statement,extracted,rest],before.trans after⟩

/-- Actual pending state after at most `i` receipts. Opening the next
    transaction, if necessary, is handled by `statement`. -/
def atIndex : State → List Outcome → Nat → State
  | j,[],_ => j
  | j,_,0 => j
  | _,r::rs,i+1 => atIndex r.pending rs i

/-- Replay only the accounting, over a contiguous slice of the receipts. -/
def slice (calls : List Invocation) (j : State) (receipts : List Outcome)
    (i n : Nat) : Option (List DSL.Effect) :=
  statement ((calls.drop i).take n) (atIndex j receipts i) ((receipts.drop i).take n)

private theorem cut (trace : Explains (Linked k) (Step k) calls j z receipts final last) :
    ∀ i, ∃ mid,
      Explains (Linked k) (Step k) (calls.take i) j z (receipts.take i) (atIndex j receipts i) mid ∧
      Explains (Linked k) (Step k) (calls.drop i) (atIndex j receipts i) mid (receipts.drop i)
        final last := by
  induction trace with
  | nil h =>
    intro i
    exact ⟨_,by simpa [atIndex] using Explains.nil (step := Step k) h,
      by simpa [atIndex] using Explains.nil (step := Step k) h⟩
  | cons pre entry exec proof tail ih =>
    intro i
    cases i with
    | zero => exact ⟨_,.nil pre,.cons pre entry exec proof tail⟩
    | succ i =>
      obtain ⟨mid,l,r⟩ := ih i
      exact ⟨mid,.cons pre entry exec proof l,r⟩

/-- Every contiguous interval of an execution has an exact DSL projection.
    Amounts come from the log bytes, including both ERC-20 Transfer events.
    Timing, callers and transaction boundaries are arbitrary. -/
theorem interval (trace : Explains (Linked k) (Step k) calls j z receipts final last)
    (i n : Nat) :
    ∃ s t log, slice calls j receipts i n = some log ∧ Window s log t ∧
      (log ≠ [] → Loss log) := by
  obtain ⟨a,_,tail⟩ := cut trace i
  obtain ⟨b,part,_⟩ := cut tail n
  obtain ⟨log,eq,projection⟩ := projectSeries part
  exact ⟨a.pool,b.pool,log,eq,projection,projection.loss⟩

/-- The no-round-trip bound is for the aggregate of all exchanges in
    the interval. It does not constrain an individual trader interleaved
    with other traders, or prices paid elsewhere. -/
theorem noRoundTrip (h : Linked k j z) (ok : ∀ i ∈ calls, Supported k i.frame)
    (ran : series calls j = some (receipts,final)) {i n : Nat}
    (recorded : slice calls j receipts i n = some log) (traded : log ≠ []) :
    received log 30 < sent log 30 ∨ received log 40 < sent log 40 ∨
    received log 50 < sent log 50 := by
  obtain ⟨rs,finish,t,run,trace,_⟩ := history h ok
  cases Option.some.inj (run.symm.trans ran)
  obtain ⟨_,_,_,eq,_,debt⟩ := interval trace i n
  cases Option.some.inj (eq.symm.trans recorded)
  exact debt traded

open Creation

/-- Deploy the four images, execute the full series and check the
    accounting on all subintervals of the same receipts. -/
theorem checkedLifetime (pool one two three : Request)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : one.assetPrice 30 ≤ one.gas) (fundsB : two.assetPrice 40 ≤ two.gas)
    (fundsC : three.assetPrice 50 ≤ three.gas)
    (calls : List Invocation) (targets : ∀ i ∈ calls, Target i.frame)
    (h : check one two three calls = true) :
    let k := scopes one two three calls
    ∃ j receipts final last,
      activate (pool.deploy init 257) (one.deploy Token.init 30)
        (two.deploy Token.init 40) (three.deploy Token.init 50) = some j ∧
      series calls j = some (receipts,final) ∧
      Linked k final last ∧
      (∀ i n, ∃ log, slice calls j receipts i n = some log ∧ (log ≠ [] → Loss log)) := by
  obtain ⟨j,receipts,final,last,boot,run,trace,linked⟩ :=
    Creation.checkedLifetime pool one two three nzA nzB nzC funds fundsA fundsB fundsC
      calls targets h
  refine ⟨j,receipts,final,last,boot,run,linked,?_⟩
  intro i n
  obtain ⟨_,_,log,eq,_,debt⟩ := interval trace i n
  exact ⟨log,eq,debt⟩

end FormalEVM.Stable.Cycle
