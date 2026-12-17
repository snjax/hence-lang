import FormalEVM.IR.Auto.Batch.Activation
import FormalEVM.IR.Auto.TokenPeers

/-! Compose a certified leaf with a mixed series. A root transaction may
    itself enter the leaf, or contain arbitrarily many calls to it. The
    same source state threads both paths, including reverted ancestors. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution

def frames : List Invocation → List Outcome → List Frame
  | i :: rest, o :: os => i.frame :: (o.observed.map (·.frame) ++ frames rest os)
  | _, _ => []

def RootEffect {α : Type} (l : LeafSpec α) (j : State) (s : α) (f : Frame) (o : Outcome) (t : α) :=
  if f.owner = l.target then f.codeAt = l.target ∧ o.observed = [] ∧ l.post j f o s t
  else Watched l.inspect j (start j f) o ∧ l.Flow j (start j f) o s s t

theorem accountSeries {α : Type} (l : LeafSpec α) {calls : List Invocation}
    {j final : State} {rs : List Outcome} {s : α}
    (ran : series calls j = some (rs,final))
    (direct : ∀ i ∈ calls, i.frame.codeAt = i.frame.owner) (initial : l.ready j s)
    (covered : ∀ f ∈ frames calls rs, f.owner = l.target → l.accepts f)
    (permit : ∀ k f, l.permit k f := by intros; trivial) :
    ∃ t, Explains l.ready (RootEffect l) calls j s rs final t ∧ l.ready final t := by
  induction calls generalizing j rs s with
  | nil =>
    cases Option.some.inj ran
    exact ⟨s,.nil initial,initial⟩
  | cons i rest ih =>
    rw [series] at ran
    obtain ⟨o,actual,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨os,k⟩,next,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    have entered : l.ready (i.enter j) s := by
      unfold Invocation.enter
      split
      · exact initial
      · exact l.transport initial rfl rfl
    obtain ⟨exec,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl actual
    have step : ∃ t, RootEffect l (i.enter j) s i.frame o t ∧ l.ready o.pending t := by
      unfold RootEffect
      split
      next own =>
        have same := (direct i (.head _)).trans own
        obtain ⟨quiet,t,change,post⟩ := l.certify entered own same (covered _ (.head _) own) (permit _ _) exec
        exact ⟨t,⟨same,quiet,change⟩,post⟩
      next away =>
        have accepted : l.acceptsAll o.observed := fun x hx =>
          covered _ (.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))
        obtain ⟨watched,t,flow,post⟩ := l.watch tree entered entered away accepted (fun _ _ _ _ _ => permit _ _)
        exact ⟨t,⟨watched,flow⟩,post⟩
    obtain ⟨t,effect,settled⟩ := step
    obtain ⟨u,more,last⟩ := ih next (fun m h => direct _ (.tail _ h)) settled
      (fun f h => covered _ (.tail _ (List.mem_append_right _ h)))
    exact ⟨u,.cons initial entered actual effect more,last⟩

structure Book where
  token : Address
  creator : Address

open DSL.Examples.Token (deployed)
attribute [local irreducible] Token.Cell.slot Token.Cell.key Token.code

/-- A trace selects keys, never the amounts, ordering, or gas of future calls. -/
def samples (txs : List Transaction) : List Frame :=
  txs.flatMap fun tx =>
    (if tx.deploy.isNone then [⟨tx.target,tx.target,tx.sender,0,tx.input,0,false⟩] else []) ++
    tx.children.map fun c =>
      ⟨c.target,c.target,c.sender,match c.kind with | .call n => n | _ => 0,c.input,0,false⟩

def domain (b : Book) (fs : List Frame) (extra : List Token.Cell := []) :=
  Token.cells b.creator.val ((fs.filter (fun f => decide (f.owner = b.token))).map
    TokenPeers.boundary) extra

def Includes (b : Book) (fs : List Frame) (ks : List Token.Cell) :=
  ∀ f ∈ fs, f.owner = b.token → ∀ c ∈ (TokenPeers.boundary f).message.touched, c ∈ ks

theorem included (b : Book) (fs : List Frame) (extra : List Token.Cell) :
    Includes b fs (domain b fs extra) := by
  intro f hf own c hc
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true own⟩,rfl⟩,hc⟩)

def prepared (b : Book) (ledger : Calls.Ledger Accounts) (ks : List Token.Cell) :=
  TokenPeers.separate ks && ks.all fun c =>
    decide (ledger.state.current b.token c.slot = deployed b.creator.val c.key)

def checkBooks (init rt : Bytes) (peers : Images) (txs : List Transaction) (books : List Book) :=
  (locate ((init,rt) :: peers) txs).any fun d =>
    books.all fun b => decide (b.token ≠ d.request.addr ∧ b.creator.val ≠ 0 ∧
      d.peers.code b.token = Token.code) && prepared b d.peers (domain b (samples txs))

def BalanceHistory (b : Book) (entry : State) (calls : List Invocation) (rs : List Outcome)
    (final : State) (ks : List Token.Cell) :=
  let l := TokenPeers.peer b.token (Token.tracked ks)
  let s := deployed b.creator.val
  Token.separated ks = true ∧ ∃ t,
    Explains l.ready (RootEffect l) calls entry s rs final t ∧ l.ready final t

theorem accountToken {b : Book} {d : Start} {rt : Bytes} {s : EVM.Storage.State}
    {op : Opening} {calls : List Invocation} {rs : List Outcome} {final : State} {ks : List Token.Cell}
    (image : b.token ≠ d.request.addr ∧ b.creator.val ≠ 0 ∧ d.peers.code b.token = Token.code)
    (ran : series calls (Creation.activate d.request.addr rt s d.peers op) = some (rs,final))
    (direct : ∀ i ∈ calls, i.frame.codeAt = i.frame.owner)
    (covered : Includes b (frames calls rs) ks) (ok : prepared b d.peers ks = true) :
    BalanceHistory b (Creation.activate d.request.addr rt s d.peers op) calls rs final ks := by
  obtain ⟨apart,rep⟩ := Bool.and_eq_true _ _ |>.mp ok
  have sep := TokenPeers.separate.sound apart
  obtain ⟨code,slots,_⟩ := Creation.others (code := rt) (s := s)
    (peers := d.peers) (opening := op) image.1
  refine ⟨sep,accountSeries _ ran direct ⟨code.trans image.2.2,
    DSL.Examples.Token.initial b.creator.isLt image.2.1,?_⟩ ?_⟩
  · intro c hc
    exact (congrFun slots c.slot).trans (decide_eq_true_eq.mp (List.all_eq_true.mp rep c hc))
  · intro f hf own j m dec
    have covers := (Token.supportedBy (a := (TokenPeers.boundary f).message) sep
      (covered f hf own) f.sender.isLt).2 m dec
    cases m <;> exact covers

/-- All admitted mixed series have token accounting on the checked domain.
    To extend it, check only the larger domain against the original ledger.
    Both cases use the actual entered frames, including rolled-back calls. -/
def TokenAccounting (init rt : Bytes) (peers : Images) (txs : List Transaction)
    (roots : List Root) (books : List Book) :=
  ∃ d s fee, locate ((init,rt) :: peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    ∀ (op : Opening) (calls : List Invocation),
      (∀ i ∈ calls, Allowed roots d.request.addr i.frame) →
      let entry := Creation.activate d.request.addr rt s d.peers op
      ∃ rs final, series calls entry = some (rs,final) ∧
        ∀ b ∈ books,
          (Includes b (frames calls rs) (domain b (samples txs)) →
            BalanceHistory b entry calls rs final (domain b (samples txs))) ∧
          ∀ extra, let ks := domain b (frames calls rs) extra
                   prepared b d.peers ks = true → BalanceHistory b entry calls rs final ks

theorem tokenAccounting {σ : Type} {init rt : Bytes} {plan : Timed.Plan}
    {ctor : DSL.Fixed.Constructor σ} {encode targets : σ → List Nat} {inv : σ → Prop}
    {router : Bucket.Plan} {ds : List (DSL.Fixed.Endpoint σ)}
    {groups : List (Coverage.Group σ)} {ready : σ → EVM.Storage.State → Prop}
    {codes : List Bytes} {P : FrameProof.Remote.EffectLaw} {peers : Images}
    {txs : List Transaction} {roots : List Root} {books : List Book}
    (base : MixedFromActivation init rt plan ctor encode inv router ds groups ready targets codes P peers txs roots)
    (checked : checkBooks init rt peers txs books = true) :
    TokenAccounting init rt peers txs roots books := by
  obtain ⟨d,s,fee,a,found,created,_,_,seriesOk⟩ := base
  rw [checkBooks,found] at checked
  refine ⟨d,s,fee,found,created,?_⟩
  intro op calls allowed
  obtain ⟨rs,final,_,ran,_⟩ := seriesOk op calls allowed
  refine ⟨rs,final,ran,?_⟩
  intro b hb
  simp only [Option.any,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨image,ok⟩ := checked b hb
  have direct := fun i hi => (allowed i hi).1
  exact ⟨fun covered => accountToken image ran direct covered ok,
    fun extra => accountToken image ran direct (included b _ extra)⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay
