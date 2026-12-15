import FormalEVM.IR.Auto.Batch.RoleHistory

/-!
A balance projection of the real request/reply stream. Successful reads see
every preceding payment in the frame. The tentative balance only crosses a
frame boundary when the frame commits. No transcript or reserve arithmetic
is assumed by the projection.
-/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof
open DSL.Examples.Token (bal)

namespace Calls

/-- A returned balance is a fact about this point in the stream, even if
the parent subsequently rolls back. Other getters impose no equation. -/
def observedBalance (token : World.Address) (who : Nat) (entry : Request × Reply)
    (current : Nat) : Prop :=
  if entry.1.method.view ∧ entry.1.target = token.val ∧
      entry.1.method = TokenPeer.interface .balanceOf ∧ entry.1.args = [who] then
    ∀ n, entry.2 = .returned [n] → n = current
  else True

/-- Count a payment only on a successful acknowledgement. Approval and
read-only replies have no effect on this balance. -/
def acknowledged (entry : Request × Reply) : Bool :=
  !entry.1.method.view && match entry.2 with
    | .returned [1] => true
    | _ => false

def shift (caller token : World.Address) (who : Nat) (entry : Request × Reply) :=
  if acknowledged entry then movement caller token who entry.1 else (0,0)

/-- The equation with addition on both sides also handles self-transfers and
never uses truncated subtraction. All amounts in this projection are Nat. -/
def FlowBalance (caller token : World.Address) (who : Nat) :
    Transcript → Nat → Nat → Prop
  | [], start, closing => closing = start
  | head :: tail, start, closing =>
    observedBalance token who head start ∧
      ∃ next, next + (shift caller token who head).1 = start + (shift caller token who head).2 ∧
        FlowBalance caller token who tail next closing

variable {caller token : World.Address} {who : Nat} {start closing : Nat}
    {tr : Transcript} {head : Request × Reply}

/-- Eliminate the intermediate witness before arithmetic simplification.
The side condition prevents any loss from saturated Nat subtraction. -/
theorem flowCons :
    FlowBalance caller token who (head :: tr) start closing ↔
      observedBalance token who head start ∧
        (shift caller token who head).1 ≤ start + (shift caller token who head).2 ∧
        FlowBalance caller token who tr
          (start + (shift caller token who head).2 - (shift caller token who head).1) closing := by
  rw [FlowBalance]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨next,eq,tail⟩
    refine ⟨by omega,?_⟩
    rw [←eq,Nat.add_sub_cancel]
    exact tail
  · rintro ⟨bound,tail⟩
    exact ⟨_,Nat.sub_add_cancel bound,tail⟩

def payments (tr : Transcript) : List Request :=
  (tr.filter acknowledged).map Prod.fst

theorem FlowBalance.net (h : FlowBalance caller token who tr start closing) :
    closing + debits caller token who (payments tr) =
      start + credits caller token who (payments tr) := by
  induction tr generalizing start with
  | nil => simp [FlowBalance] at h; simp [h,payments,debits,credits]
  | cons head tr ih =>
    obtain ⟨_,next,eq,tail⟩ := h
    have rest := ih tail
    cases ack : acknowledged head <;>
      simp only [payments,List.filter_cons,ack,shift,debits,credits,List.map_cons,List.sum_cons,
        Bool.false_eq_true,ite_false,ite_true] at rest eq ⊢ <;> omega

variable {images : Remote.Images} {j : State} {front : List Observation} {o : Outcome}
    {peers : Peers} {keys : Keys} {v : Visit} {vs : List Visit} {book next last : Books}

theorem Change.balance (h : Change keys v book next)
    (child : Remote.Child images caller v.request v.entry v.frame)
    (installed : images token = Token.code) (tracked : keys token (.balance who)) :
    observedBalance token who v.entryValue (book token (bal who)) ∧
      next token (bal who) + (shift caller token who v.entryValue).1 =
        book token (bal who) + (shift caller token who v.entryValue).2 := by
  have addr : v.request.target = v.frame.owner.val := by rw [child.target,child.direct]
  cases h with
  | getter other isView =>
    have distinct : v.request.target ≠ token.val := by
      intro same
      exact other (by rw [child.imagesEq,Fin.ext (child.target.symm.trans same),installed])
    simp [observedBalance,shift,acknowledged,Visit.entryValue,isView,distinct]
  | read tok isView reply =>
    obtain ⟨n,value,_,_,_,_,dec⟩ := reply
    simp only [observedBalance,shift,acknowledged,Visit.entryValue,isView,dec]
    simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,and_true]
    split
    · rename_i given
      obtain ⟨_,same,method,args⟩ := given
      have target : token = v.frame.owner := Fin.ext (same.symm.trans addr)
      simp [readValue,args,method] at value
      simp only [ite_true]
      split <;> simp [target,value]
    · trivial
  | refused tok write failed summary =>
    simp [observedBalance,shift,acknowledged,Visit.entryValue,write,Remote.Token.decode,failed]
  | @paid t m tok write success pay =>
    have truth : Remote.Token.decode (.returned (EVM.write 32 1)) = .returned [1] := by
      decide +kernel
    simp only [observedBalance,shift,acknowledged,Visit.entryValue,write,pay.success.data,truth]
    simp only [Bool.false_eq_true, false_and,ite_false,true_and,Bool.not_false,Bool.true_and,ite_true]
    by_cases same : token = v.frame.owner
    · subst token
      have eq := pay.net addr write who tracked
      have pre : Calls.balance v.entry v.frame.owner who = book v.frame.owner (bal who) :=
        pay.before (.balance who) tracked
      have post : Calls.balance v.outcome.pending v.frame.owner who = t (bal who) :=
        pay.rep (.balance who) tracked
      rw [pre,post,child.sender] at eq
      simpa [put] using eq
    · have distinct : v.request.target ≠ token.val :=
        fun e => same (Fin.ext (e.symm.trans addr))
      simp [movement,put,same,distinct]

theorem Replay.balances (h : Replay peers keys caller vs book last)
    (path : Visits images caller o j front vs)
    (installed : images token = Token.code) (tracked : keys token (.balance who)) :
    FlowBalance caller token who (vs.map Visit.entryValue)
      (book token (bal who)) (last token (bal who)) := by
  induction h generalizing j front with
  | done => exact rfl
  | step start change post tail ih =>
    obtain ⟨child,rest⟩ := path.first
    obtain ⟨read,move⟩ := change.balance child installed tracked
    exact ⟨read,_,move,ih rest⟩

variable {calls : List Invocation} {receipts : List Outcome} {chunks : List (List Visit)}
    {final : State}

/-- Any address selected by tokenCalls carries the certified image throughout
the series. In particular a read-only non-token peer cannot masquerade as a
balance query on that address. -/
private theorem Visits.installed (path : Visits images caller o j front vs)
    {req : Request} (mem : req ∈ tokenCalls vs) (address : req.target = token.val) :
    images token = Token.code := by
  induction path with
  | done => simp [tokenCalls] at mem
  | @step _ _ r j f a rest current child valid ran kind tail ih =>
    simp only [tokenCalls] at mem
    split at mem
    · rename_i loaded
      rcases List.mem_cons.mp mem with rfl | later
      · rw [←child.imagesEq,show token = f.codeAt from Fin.ext (address.symm.trans child.target)]
        exact loaded
      · exact ih later
    · exact ih mem

private theorem enterCode (i : Invocation) (j : State) :
    (i.enter j).ledger.code = j.ledger.code := by
  unfold Invocation.enter
  split <;> rfl

theorem Sessions.installed (history : Sessions caller calls j receipts final chunks)
    (mem : listed ((chunks.flatMap tokenCalls).map Request.target) token) :
    j.ledger.code token = Token.code := by
  obtain ⟨req,use,address⟩ := List.mem_map.mp mem
  clear mem
  induction history with
  | nil => simp at use
  | @cons i rest j o outs final vs chunks direct ran visits rollback tail ih =>
    rw [enterCode] at visits
    rcases List.mem_append.mp (List.flatMap_cons .. ▸ use) with first | later
    · exact Visits.installed visits first address
    · rw [←(watchRun (protect := Executed) (fun _ h => h) (enterCode i j) ran).2.2]
      exact ih later

/-- A pinned address in a mixed catalog can be selected by its row. -/
theorem pinnedAt {ns : List Nat} {codes : List Bytes} {code : Bytes}
    (pins : Remote.pins images ns codes = true)
    (mem : (token.val,code) ∈ ns.zip codes) : images token = code := by
  induction ns generalizing codes with
  | nil => simp at mem
  | cons n ns ih =>
    cases codes with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨here,rest⟩ := (Bool.and_eq_true _ _).mp pins
      rcases List.mem_cons.mp mem with eq | tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp [Remote.registered,token.isLt] at here
        exact here.2
      · exact ih rest tail

/-- For a uniform ERC-20 catalog the relative index is immaterial. -/
theorem pinnedToken {ns : List Nat} {codes : List Bytes}
    (pins : Remote.pins images ns codes = true)
    (tokens : ∀ c ∈ codes, c = Token.code) (mem : token.val ∈ ns) :
    images token = Token.code := by
  apply pinnedAt pins
  induction ns generalizing codes with
  | nil => contradiction
  | cons n ns ih =>
    cases codes with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨_,rest⟩ := (Bool.and_eq_true _ _).mp pins
      rcases List.mem_cons.mp mem with same | later
      · exact List.mem_cons.mpr (.inl (Prod.ext same (tokens c List.mem_cons_self).symm))
      · exact List.mem_cons_of_mem _ (ih rest
          (fun _ h => tokens _ (List.mem_cons_of_mem _ h)) later)

/-- In a token-only catalog the original deployment input suffices, even
before identifying the bytecode returned by the client's constructor. -/
theorem pinnedAtActivation {ns : List Nat} {codes : List Bytes} {rt code : Bytes}
    {peers : World.Calls.Ledger Accounts} {s : Storage.State} {op : Opening}
    (pins : Remote.pins (fun b => if b = caller then rt else peers.code b) ns codes = true)
    (tokens : ∀ c ∈ codes, c = Token.code) (mem : token.val ∈ ns)
    (other : token ≠ caller) :
    (Creation.activate caller code s peers op).ledger.code token = Token.code := by
  rw [(Creation.others other).1]
  simpa only [ite_eq_right other] using pinnedToken pins tokens mem

/-- A known transcript provides both registration and scope evidence. A
caller need not supply an extra key for a balance the program already reads
or touches, even when that access belonged to an abandoned frame. -/
def Tracks (caller token : World.Address) (who : Nat) (tr : Transcript) :=
  ∃ e ∈ tr, e.1.target = token.val ∧
    (Token.Cell.balance who ∈ readCells e.1 ∨ Token.Cell.balance who ∈ touched caller e.1)

private theorem Visits.recorded (path : Visits images caller o j front vs)
    (installed : images token = Token.code) (occurs : v ∈ vs)
    (target : v.request.target = token.val) : v.request ∈ tokenCalls vs := by
  induction path with
  | done => contradiction
  | @step _ _ r j f a rest current child valid ran kind tail ih =>
    rcases List.mem_cons.mp occurs with rfl | later
    · have eq : f.codeAt = token := Fin.ext (child.target.symm.trans target)
      simp [tokenCalls,child.imagesEq,eq,installed]
    · simp only [tokenCalls]
      split <;> simp [ih later]

theorem Sessions.tracked (history : Sessions caller calls j receipts final chunks)
    (installed : j.ledger.code token = Token.code) (part : vs ∈ chunks)
    (access : Tracks caller token who (vs.map Visit.entryValue)) (extra : Keys) :
    let rs := chunks.flatMap tokenCalls
    listed (rs.map Request.target) token ∧
      scope caller rs (observers rs extra) token (.balance who) := by
  obtain ⟨e,mem,addr,cell⟩ := access
  obtain ⟨v,use,rfl⟩ := List.mem_map.mp mem
  change v.request.target = token.val at addr
  have recorded : v.request ∈ tokenCalls vs := by
    induction history with
    | nil => contradiction
    | @cons i rest j o outs final block blocks direct ran visits rollback tail ih =>
      rcases List.mem_cons.mp part with rfl | later
      · rw [enterCode] at visits
        exact Visits.recorded visits installed use addr
      · have stable := (watchRun (protect := Executed) (fun _ h => h) (enterCode i j) ran).2.2
        exact ih (stable ▸ installed) later
  have req : v.request ∈ chunks.flatMap tokenCalls := List.mem_flatMap.mpr ⟨_,part,recorded⟩
  refine ⟨List.mem_map.mpr ⟨_,req,addr⟩,?_⟩
  rcases cell with read | write
  · exact .inr (.inl ⟨_,req,addr,read⟩)
  · exact .inl (List.mem_flatMap.mpr ⟨_,req,by rw [ite_eq_left addr]; exact write⟩)

/-- Every frame is related to the physical state of its own receipt, not
just the final book. Failed frames keep their tentative reads and payments
as observations while their effects roll back at the frame boundary. -/
inductive BalanceSeries (caller token : World.Address) (who : Nat) :
    Nat → List Outcome → List (List Visit) → Nat → Prop
  | nil {n} : BalanceSeries caller token who n [] [] n
  | step {o vs receipts chunks n tentative closing}
      (during : FlowBalance caller token who (vs.map Visit.entryValue) n tentative)
      (post : balance o.pending token who = settle o n tentative)
      (tail : BalanceSeries caller token who (balance o.pending token who) receipts chunks closing) :
      BalanceSeries caller token who n (o :: receipts) (vs :: chunks) closing

theorem BalanceSeries.committed
    (line : BalanceSeries caller token who start (o :: receipts) (vs :: chunks) closing)
    (ok : o.exit.success = true) :
    FlowBalance caller token who (vs.map Visit.entryValue) start (balance o.pending token who) := by
  cases line with
  | step during post _ => rw [post,settle,ite_eq_left ok]; exact during

theorem BalanceSeries.reverted
    (line : BalanceSeries caller token who start (o :: receipts) (vs :: chunks) closing)
    (fail : o.exit.success = false) : balance o.pending token who = start := by
  cases line with
  | step _ post _ => simpa [settle,fail] using post

theorem BalanceSeries.tail
    (line : BalanceSeries caller token who start (o :: receipts) (vs :: chunks) closing) :
    BalanceSeries caller token who (balance o.pending token who) receipts chunks closing := by
  cases line with | step _ _ tail => exact tail

theorem Statements.balances (steps : Statements peers keys caller receipts chunks book last)
    (history : Sessions caller calls j receipts final chunks)
    (installed : j.ledger.code token = Token.code)
    (mem : peers token) (tracked : keys token (.balance who)) :
    BalanceSeries caller token who (book token (bal who)) receipts chunks (last token (bal who)) := by
  induction history generalizing book with
  | nil => cases steps; exact .nil
  | @cons i rest j o outs final vs chunks direct ran visits rollback tail ih =>
    cases steps with
    | @cons _ _ _ _ _ tentative _ within post remaining =>
      rw [enterCode] at visits
      refine .step (Replay.balances within visits installed tracked) ?_ ?_
      · have endEq : balance o.pending token who = settle o book tentative token (bal who) :=
          (post token mem).2.2 (.balance who) tracked
        rw [endEq]
        unfold settle
        split <;> rfl
      · have stable := (watchRun (protect := Executed) (fun _ h => h) (enterCode i j) ran).2.2
        have endEq : balance o.pending token who = settle o book tentative token (bal who) :=
          (post token mem).2.2 (.balance who) tracked
        rw [endEq]
        exact ih remaining (stable ▸ installed)

/-- The physical balance before activation is the starting point. All later
states and all read values are derived from exactly the same child lists as
the statements. No additional premise about the transcript is required. -/
def BalancedAt (caller : World.Address) (base : World.Calls.Ledger Accounts)
    (receipts : List Outcome) (final : State) (chunks : List (List Visit)) :=
    let rs := chunks.flatMap tokenCalls
    let addrs := rs.map Request.target
    ∀ extra book,
      let observed := observers rs extra
      let keys := scope caller rs observed
      Aligned (listed addrs) keys caller {ledger := base} book →
      Separated addrs caller rs observed →
      ∃ last, Statements (listed addrs) keys caller receipts chunks book last ∧
        Aligned (listed addrs) keys caller final last ∧
        ∀ token, listed addrs token → ∀ who, keys token (.balance who) →
          BalanceSeries caller token who (balance {ledger := base} token who) receipts chunks
            (balance final token who)

def Balanced (caller : World.Address) (base : World.Calls.Ledger Accounts)
    (entry : State) (calls : List Invocation) (receipts : List Outcome) (final : State) :=
  ∃ chunks, Sessions caller calls entry receipts final chunks ∧
    BalancedAt caller base receipts final chunks

theorem Sessions.balancesAt {base} (sessions : Sessions caller calls j receipts final chunks)
    (cert : AccountedAt caller base receipts final chunks) :
    BalancedAt caller base receipts final chunks := by
  unfold BalancedAt
  intro rs addrs extra book observed keys pre sep
  obtain ⟨last,steps,post⟩ := cert extra book pre sep
  refine ⟨last,steps,post,?_⟩
  intro token mem who tracked
  have initial : balance {ledger := base} token who = book token (bal who) :=
    (pre token mem).2.2 (.balance who) tracked
  have closing : balance final token who = last token (bal who) :=
    (post token mem).2.2 (.balance who) tracked
  rw [initial,closing]
  exact steps.balances sessions (sessions.installed mem) mem tracked

theorem Accounted.balances {base} (h : Accounted caller base j calls receipts final) :
    Balanced caller base j calls receipts final := by
  obtain ⟨chunks,sessions,cert⟩ := h
  exact ⟨chunks,sessions,sessions.balancesAt cert⟩

/-- Specialize the final component of Balanced using one matching access
anywhere in the series. No user-supplied key membership proofs are needed. -/
theorem Sessions.select {extra : Keys} {opening : State}
    (history : Sessions caller calls j receipts final chunks)
    (facts : ∀ token, listed ((chunks.flatMap tokenCalls).map Request.target) token → ∀ who,
      scope caller (chunks.flatMap tokenCalls) (observers (chunks.flatMap tokenCalls) extra)
        token (.balance who) →
        BalanceSeries caller token who (balance opening token who) receipts chunks
          (balance final token who))
    (installed : j.ledger.code token = Token.code) (part : vs ∈ chunks)
    (access : Tracks caller token who (vs.map Visit.entryValue)) :
    BalanceSeries caller token who (balance opening token who) receipts chunks
      (balance final token who) := by
  have hit := history.tracked installed part access extra
  exact facts token hit.1 who hit.2

/-- The request list is inferred from observed children. A proved equality
to its successful DSL transcript can be supplied among the extra rules. -/
macro "track_balance " "[" hints:term,* "]" : tactic =>
  `(tactic| simp (config := {decide := true})
    [Tracks,readCells,touched,Sends.ack,Fin.val_inj,$[$hints:term],*])

/-- Normalize observations and payments on a known transcript, keeping the
inferred constraints as hypotheses for arithmetic or protocol properties.
The extra rules can unfold transcript definitions and resolve aliases. -/
macro "normalize_balances " "[" hints:term,* "]" " at " rows:ident,+ : tactic =>
  `(tactic| simp (config := {decide := true}) [flowCons,FlowBalance.eq_1,
    observedBalance,shift,acknowledged,movement,Sends.ack,Fin.val_inj,$[$hints:term],*] at $[$rows:ident]*)

end Calls

theorem TokenHistory.balances {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {targets : σ → List Nat} {codes : List Bytes}
    (h : TokenHistory init rt plan ctor targets codes) :
    PeerHistory init rt plan ctor targets codes Calls.Balanced := by
  intro r data code s fee peers op calls deployed native direct installed
  obtain ⟨receipts,final,ran,accounted⟩ := h peers op calls deployed native direct installed
  exact ⟨receipts,final,ran,accounted.balances⟩

end FormalEVM.IR.Auto.Batch.Timed
