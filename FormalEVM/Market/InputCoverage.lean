import FormalEVM.Market.StateHistory
import FormalEVM.World.CodeLocal
import FormalEVM.World.CodeReceipts

/-! Discharge the child obligation from the actual selector, storage owner
    and token image. A leaf check proves execution, including rollback and
    exceptions. It certifies neither a successful call nor a truthful quote. -/
namespace FormalEVM.IR.Auto.ServiceQuotes
open World World.Execution Market QuoteReplay
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run

/-- The query never enters a child on insufficient gas or excess depth.
    In the remaining case, check exactly the address sent to STATICCALL. -/
def assessmentCovered (p : Process) (token : Address) : Bool :=
  let q := Query.ready p
  if p.env.gas < Query.fee p then true
  else if q.env.gas < StaticRead.fee q token then true
  else if q.journal.depth+1 > 1024 then true
  else !Calls.precompile token && Coverage.localOnly (p.journal.ledger.code token)

def quoteCovered (j : State) (f : World.Frame) (plan : Bucket.Plan) (token : Address)
    (r : Route) (pc reply : Nat) : Bool :=
  if EVM.read 32 (f.data.drop 4) = 0 then true
  else if f.gas < prefixFee plan f + 43 then true
  else assessmentCovered (asking j f plan r pc reply) token

private theorem priceTotal {j : State} {p : Process} {r : Route} {reject exit eth n x : Nat} :
    ∃ o, priced j p r reject exit eth n x = some o := by
  unfold priced
  dsimp only
  cases DSL.Exchange.ordered r.direction r.exact eth n x <;>
    simp only [Gate.rejected, Gate.finalResult] <;> split <;> exact ⟨_,rfl⟩

private theorem assessmentTotal {j : State} {p : Process} {token : Address} {r : Route}
    {x reply exit reject : Nat} (cert : assessmentCovered p token = true) :
    ∃ o, assessment j p token r x reply exit reject = some o := by
  unfold assessmentCovered at cert
  unfold assessment
  dsimp only at cert ⊢
  split at cert <;> rename_i gas
  · rw [ite_eq_left gas]; exact ⟨_,rfl⟩
  rw [ite_eq_right gas]
  split at cert <;> rename_i paid
  · rw [ite_eq_left paid]; exact ⟨_,rfl⟩
  rw [ite_eq_right paid]
  split at cert <;> rename_i depth
  · rw [ite_eq_left depth, Gate.rejected]; split <;> exact ⟨_,rfl⟩
  rw [ite_eq_right depth]
  obtain ⟨native,ok⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨a,ran⟩ := Coverage.local_total (j:=Query.entry p token) (f:=Query.child p token)
    ok rfl (show Calls.precompile token = false from by simpa using native)
  rw [ran]
  simp only [Option.bind_some]
  split
  · unfold Gate.rejected; split <;> exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  exact priceTotal

theorem quoteTotal {j : State} {f : World.Frame} {plan : Bucket.Plan} {token : Address}
    {r : Route} {pc reply exit : Nat} (cert : quoteCovered j f plan token r pc reply = true) :
    ∃ o, receipt j f plan token r pc reply exit = some o := by
  unfold quoteCovered at cert
  unfold receipt
  split
  case isFalse => exact ⟨_,rfl⟩
  split
  case isFalse => unfold Gate.rejected; split <;> exact ⟨_,rfl⟩
  split at cert <;> rename_i amount
  · rw [ite_eq_left amount, Gate.rejected]; split <;> exact ⟨_,rfl⟩
  rw [ite_eq_right amount]
  split at cert <;> rename_i gas
  · rw [ite_eq_left gas]; exact ⟨_,rfl⟩
  rw [ite_eq_right gas]
  exact assessmentTotal cert

end FormalEVM.IR.Auto.ServiceQuotes

namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project

private instance (prog : DSL.Service.Program) (i : EVM.Input) :
    Decidable (ServiceReplay.denied prog i) := by
  unfold ServiceReplay.denied
  cases (ServiceRoute.route prog i).1 <;> infer_instance

def inputToken (j : State) (f : Frame) : Address :=
  Fin.ofNat _ ((project j f.owner).current 0)

def roleCovered (plan : Bucket.Plan) (pc reply : Nat) (j : State) (f : Frame) :
    Option Role → Bool
  | some (.getter _) | some (.update _) => true
  | some (.quote r) => ServiceQuotes.quoteCovered j f plan (inputToken j f) r pc reply
  | _ => false

/-- Sufficient coverage, independent of the outcomes of this or any other
    frame. A failed test leaves the ordinary network obligation available. -/
def Witness.closedInput (w : Witness) (p : DSL.Service.Program) (j : State) (f : Frame) : Bool :=
  if j.ledger.state.transient f.owner 0 ≠ 0 then true
  else if ServiceReplay.denied p (Pure.input f) then true
  else roleCovered w.plan w.query w.reply j f (w.selected f)

def Witness.inputPolicy (w : Witness) (p : DSL.Service.Program)
    (other : State → Frame → Prop) (j : State) (f : Frame) : Prop :=
  w.closedInput p j f = true ∨ other j f

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}

private theorem localTotal {cap rev data st} (bill : LocalReceipt j f cap rev data st) :
    ∃ o, run j f = some o := by
  obtain ⟨_,_,_,_,eq⟩ := bill
  exact ⟨_,eq⟩

theorem Checked.inputTotal (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live)
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (st : StateAt p live (project j f.owner) s) (test : w.closedInput p j f = true) :
    ∃ o, run j f = some o := by
  unfold Witness.closedInput at test
  split at test
  · rename_i locked
    exact ⟨_,h.safety.locked img.image img.native locked⟩
  rename_i free
  split at test
  · rename_i denied
    obtain ⟨_,eq⟩ := (h.safety.abi src img.image img.native denied).1
    rw [eq]; split <;> exact ⟨_,rfl⟩
  rename_i allowed
  rcases h.selected src allowed with ⟨_,row⟩ | ⟨r,mem,c,row⟩
  · rw [row] at test; contradiction
  rw [row] at test
  cases r with
  | getter m =>
    have mbr := Witness.member mem
    have dec := h.decodeGetter src allowed mbr c
    obtain ⟨_,_,bill⟩ := h.views.run mbr img.image img.native (Decidable.of_not_not free)
      dec st.represented st.valid (fit.2 _ dec)
    exact localTotal bill.current
  | update m =>
    have mbr := Witness.member mem
    have dec := h.decodeUpdate src allowed mbr c
    obtain ⟨out,t,_,effect⟩ := h.updates.run mbr img.image img.native (Decidable.of_not_not free)
      dec st.represented st.valid sep (fit.2 _ dec)
    generalize (out,t) = result at effect
    cases effect with
    | success _ _ _ _ _ bill | failure bill => exact localTotal bill
    | staticViolation _ eq => exact ⟨_,eq⟩
  | quote r =>
    let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
    rw [h.quotes.quotes r (Witness.member mem) j f token img.image img.native c.hit
      st.represented.token fit.1.balance]
    have same : inputToken j f = token := by
      apply Fin.ext
      change (project j f.owner).current 0 % (2^160) = DSL.Exchange.token s
      rw [st.represented.token,Nat.mod_eq_of_lt st.valid.metadata.token]
    rw [← same]
    exact ServiceQuotes.quoteTotal test
  | direct _ | routed _ | liquidity _ => contradiction

theorem Checked.inputChildren (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live)
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (st : StateAt p live (project j f.owner) s) (test : w.closedInput p j f = true) :
    Coverage.Children j f := by
  obtain ⟨o,ran⟩ := h.inputTotal src sep img fit st test
  exact (Coverage.Receipts.of_spec (post:=fun _ => True) ⟨o,ran,trivial⟩).children

theorem Checked.policyChildren (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live)
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (st : StateAt p live (project j f.owner) s) {other : State → Frame → Prop}
    (test : w.inputPolicy p other j f) (rest : other j f → Coverage.Children j f) :
    Coverage.Children j f :=
  test.elim (h.inputChildren src sep img fit st) rest

end FormalEVM.Market.Replay
