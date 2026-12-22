import Hence.EVM.CreateAddress
import Hence.IR.Auto.Batch.ValueReplay
import Hence.IR.Auto.TokenOrigins
import Hence.IR.Auto.ServiceFunds
import Hence.Token.Deployment

/-! Check token deployments followed by the deployment of a live factory.
    The continuation receives the actual settled ledger. The factory code
    is supplied by the next checker and its behavior is verified separately.
    No finite storage sample is used to recover the initial token books. -/
namespace Hence.IR.Auto.FactoryStart
open Batch Batch.ValueReplay World World.Execution ServiceReplay

/-- A role check in addition to the full transaction and receipt validation.
    The image table may assign any indices to these deployments. -/
def launch (images : Images) (creator factory : Address) (code : Bytes) (t : Transaction) : Bool :=
  t.sender == creator && !Calls.precompile t.target && t.input.isEmpty && t.value == 0 &&
    t.deploy.any fun i => images[i]?.any fun pair =>
      if t.target = factory then pair.2 == code else
        pair == (Token.init,Token.code) &&
          decide (Token.Creation.deployGas creator.val t.target.val t.access ≤ t.limit)

variable {images : Images} {creator factory : Address} {code : Bytes} {j k : State}
    {t : Transaction} {accounts : List Address} {root : Option FrameReplay.Node}

private def atSite (creator factory : Address) (code : Bytes) (x : Address) (j : State) : Prop :=
  if x = factory then j.ledger.code x = code else TokenPeers.Origin x creator j

private theorem placed (nonzero : creator.val ≠ 0) (row : launch images creator factory code t = true)
    (ok : checkTx images accounts j t = .ok (k,root)) :
    atSite creator factory code t.target k ∧
    (∀ x, x ≠ t.target → atSite creator factory code x j → atSite creator factory code x k) ∧
    ∀ x, k.ledger.balance x ≤ j.ledger.balance x := by
  simp only [launch,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_iff,Option.any_eq_true] at row
  obtain ⟨⟨⟨⟨sender,native⟩,empty⟩,free⟩,n,kind,⟨boot,image⟩,sel,role⟩ := row
  obtain ⟨post,gas,ran,img,slots,others,lower⟩ := createEffect kind sel ok
  refine ⟨?_,?_,lower free⟩
  · unfold atSite
    split
    next same => exact img.trans (by simpa [same] using role)
    next away =>
      simp [away] at role
      obtain ⟨⟨rfl,rfl⟩,funded⟩ := role
      rw [empty,List.append_nil,sender,free,
        (Token.Creation.ready creator.val t.target.val t.limit t.access
          (fun _ => False) nonzero creator.isLt funded).1] at ran
      cases ran
      exact ⟨nonzero,native,img,slots⟩
  · intro x away
    obtain ⟨same,store⟩ := others x away
    simp only [atSite,TokenPeers.Origin,same,store,imp_self]

private def step (images : Images) (accounts : List Address) (j : State) (t : Transaction) :=
  (checkTx images accounts j t).toOption.map Prod.fst

/-- A fresh allocation, followed by the actual settled state of every transaction. -/
def replay (images : Images) (initial : Balances) (launches : List Transaction) : Option State := do
  let j ← openLedger initial
  launches.foldlM (step images (initial.map Prod.fst)) j

variable {initial : Balances} {launches : List Transaction} {tokens : List Address}

private theorem sites (nonzero : creator.val ≠ 0)
    (roles : ∀ t ∈ launches, launch images creator factory code t = true)
    (ok : launches.foldlM (step images accounts) j = some k) :
    (∀ x, x ∈ launches.map Transaction.target ∨ atSite creator factory code x j →
      atSite creator factory code x k) ∧
    ∀ x, k.ledger.balance x ≤ j.ledger.balance x := by
  induction launches generalizing j with
  | nil =>
    cases ok
    exact ⟨fun _ known => known.resolve_left (by simp),fun _ => Nat.le_refl _⟩
  | cons t ts ih =>
    rw [List.foldlM_cons] at ok
    change (step images accounts j t).bind _ = _ at ok
    obtain ⟨u,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases ran : checkTx images accounts j t with
    | error e => simp [step,ran,Except.toOption] at h
    | ok p =>
      obtain ⟨v,root⟩ := p
      simp [step,ran,Except.toOption] at h
      subst u
      obtain ⟨created,kept,lower⟩ := placed nonzero (roles _ (.head _)) ran
      obtain ⟨later,le⟩ := ih (fun _ m => roles _ (.tail _ m)) tail
      refine ⟨?_,fun x => Nat.le_trans (le x) (lower x)⟩
      intro x known
      apply later
      by_cases same : x = t.target
      · exact .inr (same.symm ▸ created)
      · simp only [List.map_cons,List.mem_cons,same,false_or] at known
        exact known.imp_right (kept x same)

/-- Every transaction is a deployment by one creator with consecutive nonces
    starting at zero. Each token uses the verified constructor, and the final
    deployment must reproduce the requested factory runtime. -/
def Plan (images : Images) (launches : List Transaction) (creator : Address)
    (tokens : List Address) (factory : Address) (code : Bytes) : Prop :=
  creator.val ≠ 0 ∧ code ≠ [] ∧ (creator :: factory :: tokens).Nodup ∧
  launches.length < 2^64 ∧ launches.map Transaction.target = tokens ++ [factory] ∧
  launches.map Transaction.target = (List.range launches.length).map (EVM.Create.address creator) ∧
  launches.all (launch images creator factory code) = true

instance (images : Images) (launches : List Transaction) (creator : Address)
    (tokens : List Address) (factory : Address) (code : Bytes) :
    Decidable (Plan images launches creator tokens factory code) := by
  unfold Plan
  infer_instance

def run (images : Images) (initial : Balances) (launches : List Transaction)
    (creator : Address) (tokens : List Address) (factory : Address) (code : Bytes) : Option State :=
  if Plan images launches creator tokens factory code then replay images initial launches else none

structure Ready (images : Images) (initial : Balances) (launches : List Transaction)
    (creator : Address) (tokens : List Address) (factory : Address) (code : Bytes) (j : State) : Prop where
  plan : Plan images launches creator tokens factory code
  replayed : replay images initial launches = some j
  origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j
  image : j.ledger.code factory = code
  apart : factory ∉ tokens
  small : Funds.total j.ledger.balance < EVM.modulus

theorem Ready.live (r : Ready images initial launches creator tokens factory code j)
    (x : Address) (hx : x ∈ tokens) : j.ledger.code x ≠ [] := by
  rw [(r.origins x hx).2.2.1]
  exact List.ne_nil_of_length_pos (by rw [Token.Creation.prices.2.1]; decide)

theorem sound (ok : run images initial launches creator tokens factory code = some j) :
    Ready images initial launches creator tokens factory code j := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i plan
  have ⟨nonzero,_,unique,_,targets,_,roles⟩ := plan
  have apart := (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1
  have replayed := ok
  unfold replay at ok
  obtain ⟨s,opened,ran⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨place,lower⟩ := sites nonzero (List.all_eq_true.mp roles) ran
  refine ⟨plan,replayed,?_,?_,apart,?_⟩
  · intro x mem
    have sep : x ≠ factory := fun same => apart (same ▸ mem)
    simpa only [atSite,ite_eq_right sep] using place x (.inl (targets ▸ List.mem_append_left _ mem))
  · simpa only [atSite,↓reduceIte] using place factory (.inl (by simp [targets]))
  · apply Nat.lt_of_le_of_lt (Funds.total_mono lower)
    simp only [openLedger,Bool.or_eq_true,decide_eq_true_eq] at opened
    split at opened <;> try contradiction
    rename_i bounded
    cases opened
    apply Nat.lt_of_le_of_lt (Funds.total_lookup_le initial)
    rw [List.sum_eq_foldl_nat,List.foldl_map]
    exact Nat.lt_of_not_ge (fun h => bounded (.inr h))

/-- Pass the computed initial state into a registration or journal check,
    so one closed decision covers the entire sequence of transactions. -/
def check (images : Images) (initial : Balances) (launches : List Transaction)
    (creator : Address) (tokens : List Address) (factory : Address) (code : Bytes)
    (next : State → Bool) : Bool :=
  match run images initial launches creator tokens factory code with
  | none => false
  | some j => next j

theorem certify {next : State → Bool}
    (ok : check images initial launches creator tokens factory code next = true) :
    ∃ j, run images initial launches creator tokens factory code = some j ∧
      Ready images initial launches creator tokens factory code j ∧ next j = true := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i j ran
  exact ⟨j,ran,sound ran,ok⟩

end Hence.IR.Auto.FactoryStart
