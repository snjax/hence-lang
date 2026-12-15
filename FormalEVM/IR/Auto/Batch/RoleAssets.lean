import FormalEVM.IR.Auto.Batch.RoleHistory

/-!
Mixed mutable roles. A verified local service (e.g. an LP minter) and the
certified token may both write. The client chooses addresses at creation and
the installed image, not the requested selector, chooses the interpretation
of a book. The same account may occur arbitrarily many times.
-/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed Coverage FrameProof

/-- The representation sees only persistent slots. Warmth, gas refunds
and the journal can change between calls. -/
def Leaf.Profile.Persistent {Scope : Type} (p : Leaf.Profile Scope) : Prop :=
  ∀ ⦃live b j k⦄, p.repr live b j → k.current = j.current → p.repr live b k

namespace Timed.Calls
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {Scope : Type} {p : Leaf.Profile Scope} {live : World.Address → Scope}
    {images : Remote.Images} {peers : Peers} {keys : Keys} {caller x : World.Address}
    {j k : State} {book next : Books} {v : Visit}

/-- Roles allow the full certified token catalog and a second stateful
implementation. The disjunction comes from checks on the actual image and
the whole header. The precompile restriction follows from the pins. -/
def assets (p : Leaf.Profile Scope) : Remote.EffectLaw :=
  fun caller r j f o => p.law caller r j f o ∨ TokenPeer.law Token.code caller r j f o

def ordinary (P : Remote.EffectLaw) : Remote.EffectLaw :=
  fun caller r j f o => World.Calls.precompile f.codeAt = false ∧ P caller r j f o

theorem ordinaryServices {P : Remote.EffectLaw} {hs cs} (h : Remote.Services P hs cs) :
    Remote.Services (ordinary P) hs cs := by
  induction hs generalizing cs with
  | nil => cases cs <;> exact h
  | cons ms rest ih =>
    cases cs with
    | nil => contradiction
    | cons code cs =>
      obtain ⟨current,tail⟩ := h
      exact ⟨fun _ _ _ _ _ _ used child native loaded valid ran =>
        ⟨native,current used child native loaded valid ran⟩,ih tail⟩

def Holds (p : Leaf.Profile Scope) (live : World.Address → Scope)
    (images : Remote.Images) (keys : Keys) (x : World.Address) (j : State) (s : DSL.State) : Prop :=
  if images x = Token.code then
    DSL.Examples.Token.Reachable s ∧ Token.Represents (keys x) (project j x) s
  else p.repr (live x) s (project j x)

def Backed (p : Leaf.Profile Scope) (live : World.Address → Scope)
    (images : Remote.Images) (peers : Peers) (keys : Keys) (caller : World.Address)
    (j : State) (book : Books) : Prop :=
  ∀ x, peers x → x ≠ caller ∧ Holds p live images keys x j (book x)

theorem Holds.frame {s : DSL.State} (h : Holds p live images keys x j s)
    (stable : p.Persistent) {owner} (eq : Remote.Off owner j k) (ne : x ≠ owner) :
    Holds p live images keys x k s := by
  unfold Holds at *
  split at h <;> rename_i tag
  · rw [ite_eq_left tag]
    exact ⟨h.1,eq.token ne h.2⟩
  · rw [ite_eq_right tag]
    exact stable h (eq x ne)

theorem Backed.frame (h : Backed p live images peers keys caller j book)
    (stable : p.Persistent) (eq : Remote.Off caller j k) :
    Backed p live images peers keys caller k book :=
  fun x hx => ⟨(h x hx).1,(h x hx).2.frame stable eq (h x hx).1⟩

theorem Backed.advance (h : Backed p live images peers keys caller j book)
    (stable : p.Persistent) (localOnly : Remote.Off x j k)
    (same : ∀ a, a ≠ x → next a = book a)
    (post : Holds p live images keys x k (next x)) :
    Backed p live images peers keys caller k next := by
  intro a mem
  obtain ⟨ne,prior⟩ := h a mem
  refine ⟨ne,?_⟩
  by_cases eq : a = x
  · exact eq.symm ▸ post
  · rw [same _ eq]
    exact prior.frame stable localOnly eq

/-- Every leaf receipt retains both the DSL answer and its physical
realization. An exceptional frame cannot publish a tentative DSL state. -/
inductive Movement (p : Leaf.Profile Scope) (live : World.Address → Scope)
    (keys : Keys) (caller : World.Address) (v : Visit) (book : Books) : Books → Prop
  | coin {next : Books} (code : v.entry.ledger.code v.frame.codeAt = Token.code)
      (change : Change keys v book next) : Movement p live keys caller v book next
  | leaf {ans : Leaf.Result} (code : v.entry.ledger.code v.frame.codeAt = p.code)
      (accepted : p.spec.admits v.request.method.name
        {sender := caller.val, args := v.request.args, read := book v.frame.owner,
         static := v.frame.readOnly} [] ans.1 ans.2)
      (bill : Leaf.Summary (p.repr (live v.frame.owner))
        (p.events (context v.entry v.frame) (project v.entry v.frame.owner))
        p.output p.cap v.entry v.frame (book v.frame.owner) ans v.outcome) :
      Movement p live keys caller v book
        (settle v.outcome book (put book v.frame.owner ans.2))

private theorem Change.frame (h : Change keys v book next)
    (ran : World.Execution.run v.entry v.frame = some v.outcome)
    (code : v.entry.ledger.code v.frame.codeAt = Token.code) :
    Remote.Off v.frame.owner v.entry v.outcome.pending ∧
    ∀ a, a ≠ v.frame.owner → next a = book a := by
  cases h with
  | getter ne _ => contradiction
  | read _ _ ans =>
    obtain ⟨_,_,_,leaf,_⟩ := ans
    exact ⟨Remote.Off.unobserved ran leaf,fun _ _ => rfl⟩
  | refused _ _ failed summary =>
    rw [summary.rollback failed]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | paid _ _ _ pay =>
    exact ⟨Remote.Off.patched (congrArg (fun z : State => z.ledger) pay.summary.isolated),
      fun _ ne => ite_eq_right ne⟩

/-- Each token visit contributes exactly its own read and write footprint.
Leaf visits carry no token separation assumptions. -/
def Included (peers : Peers) (keys : Keys) (caller : World.Address) (v : Visit) :=
  peers v.frame.owner ∧ Enough (fun _ => True) keys caller (tokenCalls [v])

theorem assetRules (stable : p.Persistent) (distinct : p.code ≠ Token.code) :
    BookRules (ordinary (assets p)) caller images (Backed p live images peers keys caller)
      (Movement p live keys caller) (Included peers keys caller) := by
  refine ⟨fun _ _ _ h off => h.frame stable off,?_⟩
  intro req j f o b child valid ran mode start included
  obtain ⟨native,law⟩ := mode
  have pre := (start f.owner included.1).2
  have installed : images f.owner = j.ledger.code f.codeAt := by rw [child.imagesEq,child.direct]
  unfold Holds at pre
  rcases law with ⟨code,real⟩ | ⟨code,m,mem,tag,_⟩
  · have other : images f.owner ≠ Token.code := (installed.trans code).symm ▸ distinct
    rw [ite_eq_right other] at pre
    obtain ⟨ans,accepted,summary⟩ := real (live f.owner) _ pre
    refine ⟨_,.leaf code accepted summary,start.advance stable
      (Remote.Off.patched (congrArg (fun z : State => z.ledger) summary.isolated)) ?_ ?_⟩
    · intro a ne; cases yes : o.exit.success <;> simp [settle,yes,put,ne]
    · unfold Holds
      rw [ite_eq_right other]
      cases yes : o.exit.success <;> simpa [settle,put,yes] using summary.post
  · have hit := installed.trans code
    rw [ite_eq_left hit] at pre
    have coin : readOrToken caller req j f o := by
      refine ⟨native,?_⟩
      rw [ite_eq_left code]
      exact List.all_eq_true.mpr fun _ h => by
        cases List.mem_singleton.mp h
        exact decide_eq_true (List.mem_map.mpr ⟨m,mem,tag.symm⟩)
    have aligned : Aligned (· = f.owner) keys caller j b := by
      intro a eq
      cases eq
      exact ⟨(start f.owner included.1).1,pre⟩
    have covered : Enough (· = f.owner) keys caller (tokenCalls [⟨req,j,f,o⟩]) := by
      intro r used t eq
      have needed := included.2 r used t eq
      simp only [tokenCalls,ite_eq_left code,List.mem_singleton] at used
      subst r
      exact ⟨Fin.ext (eq.symm.trans (child.target.trans (congrArg Fin.val child.direct))),needed.2⟩
    obtain ⟨next,change,post⟩ := tokenRules.step child valid ran coin aligned covered
    obtain ⟨localOnly,off⟩ := change.frame ran code
    refine ⟨_,.coin code change,start.advance stable localOnly off ?_⟩
    unfold Holds
    rw [ite_eq_left hit]
    exact (post f.owner rfl).2

/-- The footprint includes all entered children, even those of a rolled-back
transaction and those whose result is never decoded. -/
def reached (chunks : List (List Visit)) : Peers :=
  fun x => ∃ vs ∈ chunks, ∃ v ∈ vs, v.frame.owner = x

/-- One representation before activation suffices. Quantifying over additional
observations after collecting the calls lets the client include other cells in
the frame guarantee. Only the token write footprint needs separation. -/
def AssetsAccounted (p : Leaf.Profile Scope) (caller : World.Address)
    (base : World.Calls.Ledger Accounts) (entry : State) (calls : List Invocation)
    (receipts : List Outcome) (final : State) :=
  ∃ chunks, Timeline (ordinary (assets p)) caller calls entry receipts final chunks ∧
    let rs := chunks.flatMap tokenCalls
    let addrs := rs.map Request.target
    ∀ (live : World.Address → Scope) (extra : Keys) (book : Books),
      let observed := observers rs extra
      let keys := scope caller rs observed
      let backed := Backed p live entry.ledger.code (reached chunks) keys caller
      backed {ledger := base} book →
      Separated addrs caller rs observed →
      ∃ last, StatementsBy backed (Movement p live keys caller) receipts chunks book last ∧
        backed final last

end Timed.Calls
namespace Timed

variable {Scope : Type} {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}

abbrev AssetHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (p : Leaf.Profile Scope) :=
  PeerHistory init rt plan ctor targets codes (Calls.AssetsAccounted p)

theorem Certified.assetHistory {p : Leaf.Profile Scope}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (services : Remote.Services (Calls.assets p) roles codes)
    (stable : p.Persistent) (distinct : p.code ≠ Token.code) :
    AssetHistory init rt plan ctor targets codes p := by
  apply cert.peerHistory fixed routes serves (Calls.ordinaryServices services)
  intro caller base entry calls receipts final chunks sessions untouched
  refine ⟨chunks,sessions,?_⟩
  intro rs addrs live extra book observed keys backed start sep
  apply sessions.replayBy (Calls.assetRules stable distinct)
    (Calls.Backed.frame start stable untouched) rfl
  intro vs h v hv
  refine ⟨⟨vs,h,v,hv,rfl⟩,?_⟩
  intro r mem x eq
  exact ⟨trivial,((Calls.enough sep).chunk vs h v hv r mem x eq).2⟩

end Timed
end FormalEVM.IR.Auto.Batch
