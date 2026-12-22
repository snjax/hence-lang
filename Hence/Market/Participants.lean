import Hence.Market.Book
import Hence.Market.Frame
import Hence.IR.Auto.ServiceLocalInputs
import Hence.IR.Auto.ServicePrefixes

/-! One finite set of balance and allowance keys can cover arbitrarily many
    histories. For paid local inputs, check each sender's budget once.
    For interactions use the actual entered frames, including failed and
    discarded subtrees. -/
namespace Hence.Market.Replay.Book
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay AddressBook
open ServiceRoots.LocalInputs (Silent)
attribute [local irreducible] run project
set_option maxRecDepth 30000

/-- Check actual observations without running the machine a second time. -/
def covers (who : List Nat) (roots : List Bundle.Item) (tokens : List Address)
    (qs : List RecordedCall) : Bool :=
  let ps := pairs who
  roots.all (fun d => (ServiceRoots.Checks.footprint d.target qs).all (pairsIn ps)) &&
    tokens.all fun x => AddressBook.covers who x qs

private def permits (who : List Nat) (roots : List Bundle.Item) (tokens : List Address)
    (f : Frame) :=
  (!(Bundle.sites roots).contains f.owner || (localInput f && pairsIn (pairs who) f)) &&
    (!tokens.contains f.owner || (TokenPeers.boundary f).message.touched.all (cells who).contains)

/-- No journal, initial ledger, gas simulation, child or outcome is an argument. -/
def preflight (who : List Nat) (roots plan : List Bundle.Item) (tokens : List Address)
    (xs : List Request) :=
  ServiceRoots.LocalInputs.preflight roots plan (permits who roots tokens) xs

/-- Same local endpoints, now with a conservative per-sender budget for fees
    and attached ETH. The post-CREATE ledger is independent of the requests. -/
def budgeted (who : List Nat) (roots plan : List Bundle.Item) (tokens : List Address)
    (j : State) (xs : List Request) :=
  ServiceRoots.LocalInputs.budgeted roots plan (permits who roots tokens) j xs

def Audited (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) (who : List Nat) (xs : List Request) (qs : List RecordedCall) (k : State) :=
  (rules result who).Projected roots plan j xs qs k ∧
    ∀ x ∈ tokens, TokenPeers.AccountedOn (cells who) x creator j qs k

/-- Separation of the whole book is independent of the history. The first
    two checks use the requests, the last also needs the observed journal. -/
def Participants (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) :=
  ∀ who, ready who creator = true →
    let executes := fun xs => ∃ qs k, driveJournal j xs = some (qs,k) ∧
      Audited result roots plan creator tokens j who xs qs k
    (∀ xs, preflight who roots plan tokens xs = true → executes xs) ∧
    (∀ xs, budgeted who roots plan tokens j xs = true → executes xs) ∧
    (∀ xs qs k, driveJournal j xs = some (qs,k) → xs.all (ServiceRoots.inPlan plan) = true →
      covers who roots tokens qs = true → Audited result roots plan creator tokens j who xs qs k)

variable {result : HistoryResult} {roots plan : List Bundle.Item} {creator : Address}
  {tokens : List Address} {j k : State} {who : List Nat} {xs : List Request}
  {qs : List RecordedCall}

private theorem quietCovers (quiet : Silent (permits who roots tokens) qs) :
    covers who roots tokens qs = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro d hd
    apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp hf
    obtain ⟨nil,pass⟩ := quiet q hq
    obtain ⟨seen,own⟩ := List.mem_filter.mp hit
    simp only [nil,List.map_nil,List.mem_singleton] at seen
    subst f
    have here : q.frame.owner ∈ Bundle.sites roots := List.mem_map.mpr ⟨d,hd,(eq_of_beq own).symm⟩
    simp only [permits,List.contains_iff_mem.mpr here,Bool.not_true,Bool.false_or,
      Bool.and_eq_true] at pass
    exact pass.1.2
  · intro x hx
    apply AddressBook.covers.iff.mpr
    intro b hb
    obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp hb
    obtain ⟨nil,pass⟩ := quiet q hq
    simp only [nil,List.filter_nil,List.map_nil,List.append_nil] at hit
    split at hit
    · next own =>
      cases List.mem_singleton.mp hit
      have here : q.frame.owner ∈ tokens := (eq_of_beq own).symm ▸ hx
      simp only [permits,List.contains_iff_mem.mpr here,Bool.not_true,Bool.false_or,
        Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
      exact pass.2
    · contradiction

private theorem audit (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan) (models : ∀ d ∈ roots, (historyInterface result).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (small : Funds.total j.ledger.balance < EVM.modulus)
    (safe : ∀ a, Funds.noDelegate (j.ledger.code a) = true)
    (ok : ready who creator = true) (played : driveJournal j xs = some (qs,k))
    (fit : ServiceRoots.Admits plan (fun _ _ => True) Coverage.Ordinary j xs)
    (pass : covers who roots tokens qs = true) :
    Audited result roots plan creator tokens j who xs qs k := by
  simp only [ready,Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨pool,peers⟩ := Bool.and_eq_true_iff.mp pass
  let c := rules result who
  let policy : ServiceRoots.Checks.DomainRule c :=
    ⟨fun u f => Inputs (fun a b => (a,b) ∈ pairs who) u f,fun _ h => h⟩
  have seen := ServiceNetwork.observe installed played
  have dom : ServiceRoots.Admits plan (c.ReachableDomain policy roots) Coverage.Ordinary j xs := by
    refine (ServiceRoots.Checks.entries fit played ?_).1
    intro q mem u f node root
    obtain ⟨d,hd,own⟩ := List.mem_map.mp root
    have entered := ServiceRoots.Checks.member mem (seen.2 _ mem).2 own.symm node
    obtain ⟨paid,bound⟩ := (Funds.history small safe played).2 q mem node
    exact ⟨⟨f.owner.isLt,bound,u.ledger.state.timestamp.isLt,paid⟩,
      pairsIn.sound (List.all_eq_true.mp (List.all_eq_true.mp pool d hd) f entered) u⟩
  obtain ⟨_,_,ran,_,_,_,all,projected⟩ := c.universal policy installed linked subset models dom
  cases Option.some.inj (ran.symm.trans played)
  refine ⟨projected (fun _ _ => uniqueKeys.sound ok.1.2),?_⟩
  intro x hx
  exact TokenPeers.fromOriginOn (origins x hx) played (fun q h => (all _ h).1)
    (TokenPeers.separate.sound ok.2) (List.mem_append_left _ (List.mem_map_of_mem ok.1.1))
    (AddressBook.covers.iff.mp (List.all_eq_true.mp peers x hx))

private theorem receipt {f : Frame} {cap rev data st} (h : LocalReceipt j f cap rev data st) :
    ∃ o, run j f = some o ∧ o.observed = [] := by
  obtain ⟨_,_,_,_,eq⟩ := h
  exact ⟨_,eq,by split <;> rfl⟩

/-- The single local-frame rule includes all local endpoints at every
    gas budget, including static violations and calls to a locked pool. -/
private theorem poolStep {f : Frame} {s : DSL.State}
    (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (v : DSL.Exchange.Valid s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ pairs who) (project j f.owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ pairs who))
    (input : localInput f = true) (fit : pairsIn (pairs who) f = true) :
    ∃ o, run j f = some o ∧ o.observed = [] := by
  by_cases busy : Gate.locked j f.owner
  · have gate : Gate.Installed (j.ledger.code f.codeAt) reject := by rw [img]; exact installed
    exact ⟨_,gate.run_locked native busy,Gate.refusal_empty ..⟩
  obtain ⟨m,internal,ok⟩ := localInput.sound input
  obtain ⟨out,t,_,eff⟩ := localFrame native img (Decidable.of_not_not busy) internal ok v rep sep
    (pairsIn.sound fit j m ok)
  generalize (out,t) = r at eff
  cases eff with
  | success _ _ _ _ _ h | failure h => exact receipt h
  | staticViolation _ eq => exact ⟨_,eq,rfl⟩

theorem participants (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan) (models : ∀ d ∈ roots, (historyInterface result).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (images : ∀ d ∈ roots, d.image = code)
    (state : ∀ {scope d calls last}, result scope d calls last →
      ∃ s, DSL.Exchange.Valid s ∧ Exchange.Represents scope last s)
    (small : Funds.total j.ledger.balance < EVM.modulus)
    (safe : ∀ a, Funds.noDelegate (j.ledger.code a) = true) :
    Participants result roots plan creator tokens j := by
  intro who ok
  have funded : ∀ xs, budgeted who roots plan tokens j xs = true →
      ∃ qs k, driveJournal j xs = some (qs,k) ∧
        Audited result roots plan creator tokens j who xs qs k := by
    intro xs pass
    suffices executed : ∃ qs k, driveJournal j xs = some (qs,k) ∧
        ServiceRoots.Admits plan (fun _ _ => True) Coverage.Ordinary j xs ∧
        Silent (permits who roots tokens) qs by
      obtain ⟨qs,k,ran,fit,quiet⟩ := executed
      exact ⟨_,_,ran,audit installed linked subset models origins small safe ok ran fit
        (quietCovers quiet)⟩
    refine ServiceRoots.LocalInputs.executeBudgeted installed linked subset ?_ pass
    intro past qs k ran fit quiet d mem i own direct entry
    have certified := audit installed linked subset models origins small safe ok ran fit
      (quietCovers quiet)
    obtain ⟨_,_,_,_,model,slots⟩ := certified.1.2.2 d mem
    obtain ⟨s,v,rep⟩ := state model
    have here : i.frame.owner ∈ Bundle.sites roots := List.mem_map.mpr ⟨d,mem,own.symm⟩
    simp only [permits,List.contains_iff_mem.mpr here,Bool.not_true,Bool.false_or,
      Bool.and_eq_true] at entry
    have current := (ServiceNetwork.observe installed ran).1 d (subset mem)
    refine poolStep (who := who) ?_ ?_ v (rep.same ?_)
      (certified.1.1.valid d mem) entry.1.1 entry.1.2
    · rw [i.images,direct,own,current,images d mem]
    · rw [direct,own]; exact (linked d (subset mem)).native
    · simpa only [project,i.slots,own] using slots
  refine ⟨fun xs h => funded xs (ServiceRoots.LocalInputs.of_free h),funded,?_⟩
  intro xs qs k ran sites pass
  refine audit installed linked subset models origins small safe ok ran (ServiceRoots.Admits.of_run ran ?_) pass
  simpa only [ServiceRoots.inPlan,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem] using sites

end Hence.Market.Replay.Book
