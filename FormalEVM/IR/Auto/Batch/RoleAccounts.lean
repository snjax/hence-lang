import FormalEVM.IR.Auto.Batch.RoleAssets
import FormalEVM.IR.Auto.Batch.AccountRole

/-!
Heterogeneous histories. Each visited address with the Accounts image has
its own typed state. Other mutable addresses use the certified ERC-20.
All permissions are scoped to actual child visits plus optional observations.
Neither balances nor approvals are assumed anew between calls.
-/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {σ : Type} {cols : Accounts.Columns σ} {rt : Bytes}
    {ds : List (Endpoint σ)} {hs : List Header}

namespace Timed.Calls

def accountOrToken (rt : Bytes) (cols : Accounts.Columns σ) (ds : List (Endpoint σ)) :
    Remote.EffectLaw := fun caller req j f o =>
  AccountPeer.law rt cols ds caller req j f o ∨
    (readOrToken caller req j f o ∧
      (j.ledger.code f.codeAt = Token.code ∨ j.ledger.code f.codeAt ≠ rt))

theorem historyGetter {image : Bytes} (other : image ≠ rt)
    (ok : checkRoles [hs] [image] = true) : Remote.Service (accountOrToken rt cols ds) hs image := by
  intro images caller req j f o used child native installed valid ran
  exact .inr ⟨(checkedServices ok).1 used child native installed valid ran,
    .inr (by rw [child.imagesEq,installed]; exact other)⟩

theorem historyToken (proof : TokenPeer.Effects hs Token.code) :
    Remote.Service (accountOrToken rt cols ds) hs Token.code := by
  intro images caller req j f o used child native installed _ _
  have code : j.ledger.code f.codeAt = Token.code := by rw [child.imagesEq,installed]
  obtain ⟨m,mem,tag,_⟩ := proof _ used
  refine .inr ⟨⟨native,?_⟩,.inl code⟩
  rw [ite_eq_left code]
  exact List.all_eq_true.mpr fun _ h => by
    cases List.mem_singleton.mp h
    exact decide_eq_true (List.mem_map.mpr ⟨m,mem,tag.symm⟩)

end Timed.Calls

theorem AccountPeer.Role.historyService (role : AccountPeer.Role hs rt cols ds) :
    Remote.Service (Timed.Calls.accountOrToken rt cols ds) hs rt :=
  role.service.weaken (fun _ _ _ _ _ h => .inl h)

namespace Timed.Calls

variable {caller x : World.Address} {j k : State} {f : World.Frame} {req : Request}
    {o : Outcome} {a : σ} {live : LP.Scope} {d : Endpoint σ} {v : Visit}
    {s t : Storage.State}

def Current (cols : Accounts.Columns σ) (live : LP.Scope) (a : σ) (s : Storage.State) :=
  Accounts.Funded cols a s ∧ Accounts.Aligned cols live a s

theorem Current.reframe (h : Current cols live a s) (eq : t.current = s.current) :
    Current cols live a t := by
  have ready := h.1.1
  refine ⟨⟨⟨?_,?_,ready.fits,ready.widths⟩,h.1.2⟩,?_⟩
  · rw [eq]; exact ready.shares
  · rw [eq]; exact ready.funds
  · unfold Accounts.Aligned
    rw [eq]
    exact h.2

/-- Conservative permission footprint from the actual ABI. Only two-key
reads, potential grants and delegated spends contribute pairs. -/
def Access (caller : World.Address) (v : Visit) (x y : Nat) : Prop :=
  let req := v.request
  let w := WP.words (World.Pure.input v.frame)
  if req.method.view then req.method.inputs.length = 2 ∧ x = w 4 ∧ y = w 36
  else (x = caller.val ∧ Accounts.recipient req.method req.args = some y) ∨
    (Accounts.spends req.method ∧ x = w 4 ∧ y = caller.val)

def AccountStep (cols : Accounts.Columns σ) (caller : World.Address) (d : Endpoint σ)
    (v : Visit) (a b : σ) :=
  (v.outcome.exit.success = false ∧ v.outcome.pending = v.entry ∧ b = a) ∨
  (v.outcome.exit = .returned (successBytes true) ∧ ∃ r,
   d.admit a ⟨caller.val,v.frame.owner.val,v.entry.ledger.state.timestamp.val⟩ v.request.args = .done r ∧
   r.state = b ∧ Accounts.applied cols d.header caller.val v.frame.owner.val
     (Accounts.recipient d.header v.request.args)
     (Accounts.route d.header (WP.words (World.Pure.input v.frame))) a
     (project v.entry v.frame.owner) (project v.outcome.pending v.frame.owner) (.done r))

private theorem accountStep
    (ran : World.Execution.run j f = some o)
    (receipt : AccountPeer.ActionOutcome cols caller req d a j f)
    (tag : d.header = req.method) (write : req.method.view ≠ true)
    (start : Current cols live a (project j f.owner)) (sep : LP.Separate live)
    (used : ∀ x y, Access caller ⟨req,j,f,o⟩ x y → live x y) :
    Remote.Off f.owner j o.pending ∧
      ∃ b, AccountStep cols caller d ⟨req,j,f,o⟩ a b ∧ Current cols live b (project o.pending f.owner) := by
  have fail (bad : o.exit.success = false) (eq : o.pending = j) :
      Remote.Off f.owner j o.pending ∧
      ∃ b, AccountStep cols caller d ⟨req,j,f,o⟩ a b ∧ Current cols live b (project o.pending f.owner) := by
    refine ⟨?_,a,.inl ⟨bad,eq,rfl⟩,?_⟩ <;> rw [eq]
    · exact fun _ _ => rfl
    · exact start
  by_cases lock : Gate.locked j f.owner
  · have eq := Option.some.inj (ran.symm.trans (receipt.1 lock))
    subst o
    unfold Gate.refusal at fail ⊢
    split at fail <;> rename_i h <;> simp only [h,↓reduceIte] <;> exact fail rfl rfl
  have paid := receipt.2 lock
  split at paid
  · have eq := Option.some.inj (ran.symm.trans paid)
    subst o
    exact fail rfl rfl
  obtain ⟨_,_,rev,t,_,post,bill⟩ := paid
  have eq := ran.symm.trans (bill f.gas)
  unfold FrameProof.result at eq
  have eq := Option.some.inj eq
  split at eq
  · subst o
    exact fail rfl rfl
  subst o
  dsimp only at post
  cases rev
  · obtain ⟨r,ok,pre,change⟩ := post
    refine ⟨Remote.Off.patched (t := t) rfl,r.state,.inr ⟨rfl,r,ok,rfl,?_⟩,?_⟩
    · change Accounts.applied _ _ _ _ _ _ _ _ (project (patch j f.owner t) f.owner) _
      rw [project_patch]
      exact change
    · change Current _ _ _ (project (patch j f.owner t) f.owner)
      rw [project_patch]
      refine ⟨pre.1, Accounts.Mutation.aligned change.2.2 caller.isLt (Accounts.admittedWidth ok)
        ?_ ?_ sep start.2⟩
      · intro z hz
        apply used
        dsimp only [Access]
        rw [ite_eq_right write,←tag]
        exact .inl ⟨rfl,hz⟩
      · intro via
        apply used
        dsimp only [Access]
        rw [ite_eq_right write,←tag]
        exact .inr ⟨via,rfl,rfl⟩
  · exact fail rfl (by change patch j f.owner t = j; rw [post.1,patch_project])

abbrev Portfolio (σ : Type) := Books × (World.Address → σ)

variable {access : World.Address → LP.Scope} {images : Remote.Images} {peers : Peers}
    {keys : Keys} {book : Portfolio σ}

def SupportedBooks (rt : Bytes) (cols : Accounts.Columns σ) (access : World.Address → LP.Scope)
    (images : Remote.Images) (peers : Peers) (keys : Keys) (caller : World.Address)
    (j : State) (book : Portfolio σ) : Prop :=
  Aligned (fun x => peers x ∧ images x = Token.code) keys caller j book.1 ∧
  ∀ x, peers x → images x = rt → x ≠ caller ∧ Current cols (access x) (book.2 x) (project j x)

theorem SupportedBooks.reframe (h : SupportedBooks rt cols access images peers keys caller j book)
    (off : Remote.Off caller j k) : SupportedBooks rt cols access images peers keys caller k book := by
  refine ⟨h.1.reframe off,?_⟩
  intro x isPeer typed
  obtain ⟨ne,pre⟩ := h.2 x isPeer typed
  exact ⟨ne,pre.reframe (off x ne)⟩

private theorem SupportedBooks.advance (h : SupportedBooks rt cols access images peers keys caller j book)
    (distinct : rt ≠ Token.code)
    (code : images x = rt) (off : Remote.Off x j k)
    {b : σ} (post : Current cols (access x) b (project k x)) :
    SupportedBooks rt cols access images peers keys caller k
      (book.1, fun u => if u = x then b else book.2 u) := by
  constructor
  · intro y used
    obtain ⟨ne,reachable,rep⟩ := h.1 y used
    have other : y ≠ x := fun eq => distinct (code.symm.trans (eq ▸ used.2))
    exact ⟨ne,reachable,off.token other rep⟩
  intro y hy typed
  obtain ⟨ne,before⟩ := h.2 y hy typed
  refine ⟨ne,?_⟩
  by_cases same : y = x
  · subst y
    simpa only [ite_true] using post
  · simpa only [ite_eq_right same] using before.reframe (t := project k y) (off y same)

inductive MixedStep (rt : Bytes) (cols : Accounts.Columns σ) (ds : List (Endpoint σ))
    (keys : Keys) (caller : World.Address) (v : Visit) (book : Portfolio σ) :
    Portfolio σ → Prop
  | other {next} (code : v.entry.ledger.code v.frame.codeAt ≠ rt)
      (change : Change keys v book.1 next) : MixedStep rt cols ds keys caller v book (next,book.2)
  | read {d : Endpoint σ} (code : v.entry.ledger.code v.frame.codeAt = rt)
      (mem : d ∈ ds) (tag : d.header = v.request.method)
      (isView : v.request.method.view = true)
      (reply : Local.GetterOutcome d (book.2 v.frame.owner) v.entry v.frame) :
      MixedStep rt cols ds keys caller v book book
  | write {d : Endpoint σ} {b : σ} (code : v.entry.ledger.code v.frame.codeAt = rt)
      (mem : d ∈ ds) (tag : d.header = v.request.method)
      (writeOnly : v.request.method.view ≠ true)
      (bill : AccountPeer.ActionOutcome cols caller v.request d (book.2 v.frame.owner) v.entry v.frame)
      (step : AccountStep cols caller d v (book.2 v.frame.owner) b) :
      MixedStep rt cols ds keys caller v book
        (book.1, fun x => if x = v.frame.owner then b else book.2 x)

def AccountObserved (rt : Bytes) (access : World.Address → LP.Scope)
    (peers : Peers) (keys : Keys) (caller : World.Address) (v : Visit) : Prop :=
  Included peers keys caller v ∧
  (v.entry.ledger.code v.frame.codeAt = rt →
    ∀ x y, Access caller v x y → access v.frame.owner x y)

theorem accountRules (distinct : rt ≠ Token.code)
    (separate : ∀ x, LP.Separate (access x)) :
    BookRules (accountOrToken rt cols ds) caller images
      (SupportedBooks rt cols access images peers keys caller)
      (MixedStep rt cols ds keys caller) (AccountObserved rt access peers keys caller) := by
  refine ⟨fun _ _ _ h eq _ => h.reframe eq,?_⟩
  intro req j f o b child valid ran mode start included
  have installed : images f.owner = j.ledger.code f.codeAt := by rw [child.imagesEq,child.direct]
  rcases mode with ⟨code,d,mem,tag,proof⟩ | ⟨kind,choice⟩
  · have used := included.2 code
    have hit := installed.trans code
    have pre := (start.2 f.owner included.1.1 hit).2
    split at proof
    · rename_i isView
      have key : AccountPeer.AtRead cols req.method (b.2 f.owner) j f := by
        refine ⟨pre.1.1,fun two => pre.2 _ _ (used _ _ ?_)⟩
        dsimp only [Access]
        rw [ite_eq_left isView]
        exact ⟨two,rfl,rfl⟩
      refine ⟨_,.read code mem tag isView (proof _ key),start.reframe ?_⟩
      intro addr _
      rw [(World.Execution.readOnly ran (child.static isView)).1]
    · rename_i write
      have key : AccountPeer.AtCall cols caller req (b.2 f.owner) (project j f.owner) := by
        refine ⟨pre.1,fun via => pre.2 _ _ (used _ _ ?_)⟩
        have args := Local.childParams child valid
        rw [←tag] at args via
        dsimp only [Access]
        rw [ite_eq_right write,←tag]
        exact .inr ⟨via,(AccountPeer.ownerOf via args).symm,rfl⟩
      have receipt := proof _ key
      obtain ⟨off,t,step,post⟩ := accountStep ran receipt tag write pre (separate _) used
      exact ⟨_,.write code mem tag write receipt step,start.advance distinct hit off post⟩
  · have other : j.ledger.code f.codeAt ≠ rt :=
      choice.elim (fun token eq => distinct (eq.symm.trans token)) id
    have covered : Enough (fun x => peers x ∧ images x = Token.code)
        keys caller (tokenCalls [⟨req,j,f,o⟩]) := by
      intro r used t eq
      have needed := included.1.2 r used t eq
      simp only [tokenCalls] at used
      split at used
      · rename_i code
        obtain rfl := List.mem_singleton.mp used
        have same : t = f.owner :=
          Fin.ext (eq.symm.trans (child.target.trans (congrArg Fin.val child.direct)))
        subst t
        exact ⟨⟨included.1.1,installed.trans code⟩,needed.2⟩
      · contradiction
    obtain ⟨next,change,post⟩ := tokenRules.step child valid ran kind start.1 covered
    refine ⟨_,.other other change,post,?_⟩
    intro x member typed
    obtain ⟨ne,pre⟩ := start.2 x member typed
    refine ⟨ne,pre.reframe ?_⟩
    by_cases code : j.ledger.code f.codeAt = Token.code
    · have outside : x ≠ f.owner := by
        intro same; subst x
        exact other (installed.symm.trans typed)
      exact (change.frame ran code).1 x outside
    · have yes := kind.2
      rw [ite_eq_right code] at yes
      exact congrArg (fun z => z.state.current x) (World.Execution.readOnly ran (child.static yes)).1

def permissions (rt : Bytes) (caller : World.Address) (chunks : List (List Visit))
    (extra : World.Address → LP.Scope) (addr : World.Address) : LP.Scope := fun x y =>
  (∃ vs ∈ chunks, ∃ v ∈ vs, v.frame.owner = addr ∧
    v.entry.ledger.code v.frame.codeAt = rt ∧ Access caller v x y) ∨ extra addr x y

def AccountsAccounted (rt : Bytes) (cols : Accounts.Columns σ) (ds : List (Endpoint σ))
    (caller : World.Address) (base : World.Calls.Ledger Accounts) (entry : State)
    (calls : List Invocation) (receipts : List Outcome) (final : State) :=
  ∃ chunks, Timeline (accountOrToken rt cols ds) caller calls entry receipts final chunks ∧
    let rs := chunks.flatMap tokenCalls
    ∀ (extra : Keys) (pairs : World.Address → LP.Scope) (book : Portfolio σ),
      let observed := observers rs extra
      let keys := scope caller rs observed
      let access := permissions rt caller chunks pairs
      let ready := SupportedBooks rt cols access entry.ledger.code (reached chunks) keys caller
      ready {ledger := base} book →
      Separated (rs.map Request.target) caller rs observed →
      (∀ addr, LP.Separate (access addr)) →
      ∃ last, StatementsBy ready (MixedStep rt cols ds keys caller) receipts chunks book last ∧
        ready final last

end Timed.Calls

namespace Timed

variable {τ : Type} {init code : Bytes} {plan : Plan} {ctor : Constructor τ}
    {encode targets : τ → List Nat} {inv : τ → Prop} {router : Bucket.Plan}
    {events : List Event} {methods : List (Endpoint τ)} {groups : List (Group τ)}
    {ready : τ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}

abbrev AccountHistory (init code : Bytes) (plan : Plan) (ctor : Constructor τ)
    (targets : τ → List Nat) (codes : List Bytes) (rt : Bytes) (cols : Accounts.Columns σ)
    (ds : List (Endpoint σ)) :=
  PeerHistory init code plan ctor targets codes (Calls.AccountsAccounted rt cols ds)

theorem Certified.accountHistory
    (cert : Certified init code plan ctor encode inv router events methods groups ready)
    (fixed : FixedPeers targets methods) (routes : Routes roles targets methods)
    (serves : Remote.Supplies roles codes)
    (services : Remote.Services (Calls.accountOrToken rt cols ds) roles codes)
    (distinct : rt ≠ Token.code) :
    AccountHistory init code plan ctor targets codes rt cols ds := by
  apply cert.peerHistory fixed routes serves services
  intro caller base entry calls receipts final chunks sessions untouched
  refine ⟨chunks,sessions,?_⟩
  intro rs extra pairs book observed keys access ready start sep separate
  apply sessions.replayBy (Calls.accountRules distinct separate)
    (Calls.SupportedBooks.reframe start untouched) rfl
  intro vs h v hv
  refine ⟨⟨⟨vs,h,v,hv,rfl⟩,?_⟩,?_⟩
  · intro r mem x eq
    exact ⟨trivial,((Calls.enough sep).chunk vs h v hv r mem x eq).2⟩
  · intro code x y used
    exact .inl ⟨vs,h,v,hv,rfl,code,used⟩

end Timed
end FormalEVM.IR.Auto.Batch
