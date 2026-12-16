import FormalEVM.IR.Auto.Batch.PairService
import FormalEVM.IR.Auto.Batch.TokenPeer
import FormalEVM.DSL.Fixed.Transfer

/-! Infer exact balance laws from the providers' own successful paths.
The table selected for settlement is the same projection that encodes storage. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open DSL.Fixed EVM FrameProof Coverage

variable {σ : Type}

/-- One equation per account, including aliases and untouched accounts. -/
def Moves (before after : Nat → Nat) (src dst n : Nat) : Prop :=
  n ≤ before src ∧ ∀ k, after k + (if k = src then n else 0) =
    before k + (if k = dst then n else 0)

theorem move {before : Nat → Nat} {src dst n : Nat} :
    Optional (fun after => Moves before after src dst n) (transferUnits before src dst n) := by
  unfold transferUnits
  refine Optional.chain Optional.exactSub ?_
  intro paid debit
  refine Optional.chain Optional.exactAdd ?_
  intro credited credit
  refine Optional.ret ⟨debit.2,?_⟩
  intro k
  grind only

def Balance (book : σ → Nat → Nat) (d : Endpoint σ) :=
  ∀ a ctx owner, Flow.All (fun r => r.values = [book a owner] ∧ book r.state = book a ∧ book a owner < 2^256)
    (d.admit a ctx [owner])

def Payment (book : σ → Nat → Nat) (d : Endpoint σ) :=
  ∀ a ctx dst n, Flow.All (fun r => r.values = [1] ∧ Moves (book a) (book r.state) ctx.sender dst n)
    (d.admit a ctx [dst,n])

def Collection (book : σ → Nat → Nat) (d : Endpoint σ) :=
  ∀ a ctx src dst n, Flow.All (fun r => r.values = [1] ∧ Moves (book a) (book r.state) src dst n)
    (d.admit a ctx [src,dst,n])

def Implements (book : σ → Nat → Nat) (ds : List (Endpoint σ)) (m : Token.Method)
    (law : (σ → Nat → Nat) → Endpoint σ → Prop) :=
  ∃ d ∈ ds, d.header = TokenPeer.interface m ∧ law book d

/-- A reported supply must leave all balances unchanged. Its numeric
meaning is a separate property of the provider. -/
def SupplyStable (book : σ → Nat → Nat) (d : Endpoint σ) :=
  d.header = TokenPeer.interface .totalSupply →
    ∀ prev, Preserves (fun a => book a = prev) d

theorem supplyQuery {book : σ → Nat → Nat} {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)} : SupplyStable book (query name ts out f) :=
  fun _ _ => Preserves.query

theorem supplySkip {book : σ → Nat → Nat} {d : Endpoint σ} (action : d.header.view = false) :
    SupplyStable book d := by
  intro header
  rw [header] at action
  contradiction

def Standard (book : σ → Nat → Nat) (ds : List (Endpoint σ)) :=
  Implements book ds .balanceOf Balance ∧ Implements book ds .transfer Payment ∧
    Implements book ds .transferFrom Collection ∧ ∀ d ∈ ds, SupplyStable book d

theorem ack {m : Flow (Result σ)} {prev : Nat → Nat} {book : σ → Nat → Nat} {x y n : Nat}
    (safe : Flow.All (fun r => Moves prev (book r.state) x y n) m) :
    Flow.All (fun r : Result σ => r.values = [1] ∧ Moves prev (book r.state) x y n)
      (do let r ← m; return {r with values := [1]}) :=
  Flow.All.chain safe fun _ h => ⟨rfl,h⟩

macro "verify_asset_method " table:ident : tactic =>
  `(tactic| (
    first | unfold Balance | unfold Payment | unfold Collection
    intros
    unfold Endpoint.admit
    split
    case isFalse => exact Flow.All.fail
    simp only [$table:ident, List.getElem_cons_zero, List.getElem_cons_succ, ackAction, query,
      applyArgs, Field.decode, Atom.decode, Field.layout, List.headD_cons, List.length_cons,
      List.length_nil, List.drop_succ_cons, List.drop_zero]
    first
    | (simp only [Bind.bind, Pure.pure, Flow.bind, require]; split <;> first
      | (refine ⟨rfl,rfl,?_⟩; simp only [Atom.accepts,decide_eq_true_eq] at *; assumption)
      | trivial)
    | (apply ack; derive_with [move]; all_goals assumption)))

macro "verify_asset " table:ident " at " read:num "," send:num "," take:num : tactic =>
  `(tactic| (
    refine ⟨⟨$table:ident[$read],List.getElem_mem _,rfl,?_⟩,
            ⟨$table:ident[$send],List.getElem_mem _,rfl,?_⟩,
            ⟨$table:ident[$take],List.getElem_mem _,rfl,?_⟩,?supply⟩
    case supply =>
      simp only [$table:ident,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
      repeat' first | apply And.intro | exact supplyQuery | exact supplySkip rfl | trivial
    all_goals verify_asset_method $table))

open World.Execution PairHistory

/-- Apply the inferred law to the same child outcome and state transition
that appear in the provider's book. No assumption about an honest reply. -/
def Settles (book : σ → Nat → Nat) (ds : List (Endpoint σ)) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (events : List Event) :=
  ∀ (j : State) (f : World.Frame) (o : Outcome) (a b : σ) (d : Endpoint σ),
    d ∈ ds → Hit f d → Transition events slots pairs ds j a f o b →
    o.exit.success = true →
    let args := Surface.params d.header (World.Pure.input f)
    (∀ k, d.header = TokenPeer.interface .balanceOf → args = [k] →
      o.exit = .returned (payload [book a k]) ∧ book b = book a ∧ book a k < 2^256) ∧
    (∀ dst n, d.header = TokenPeer.interface .transfer → args = [dst,n] →
      o.exit = .returned (payload [1]) ∧ Moves (book a) (book b) f.sender.val dst n) ∧
    (∀ src dst n, d.header = TokenPeer.interface .transferFrom → args = [src,dst,n] →
      o.exit = .returned (payload [1]) ∧ Moves (book a) (book b) src dst n) ∧
    (d.header = TokenPeer.interface .totalSupply → book b = book a)

theorem Standard.settles {book : σ → Nat → Nat} {ds : List (Endpoint σ)}
    {code : Bytes} {guarded : Bool} {p : Bucket.Plan} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {events : List Event} (std : Standard book ds)
    (route : ∃ rows, FixedEntry.Checked code p (ds.map Endpoint.header) rows guarded) :
    Settles book ds slots pairs events := by
  intro j f o a b d member chosen step success
  cases step with
  | abort failed _ => rw [failed] at success; contradiction
  | @commit e mem hit _ _ tr res path output _ _ =>
    have eq := uniqueSelector route mem member (hit.symm.trans chosen)
    subst e
    have law {m : Token.Method} {P} (impl : Implements book ds m P)
        (ident : d.header = TokenPeer.interface m) : P book d := by
      obtain ⟨e,here,abi,ok⟩ := impl
      exact uniqueSelector route here member (congrArg FixedEntry.tag (abi.trans ident.symm)) ▸ ok
    unfold Remote.program at path
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · intro k abi params
      rw [params] at path
      obtain ⟨values,state⟩ := (law std.1 abi a (Surface.message j f) k).success path
      exact ⟨by rw [output,values],state⟩
    · intro dst n abi params
      rw [params] at path
      obtain ⟨values,state⟩ := (law std.2.1 abi a (Surface.message j f) dst n).success path
      exact ⟨by rw [output,values],state⟩
    · intro src dst n abi params
      rw [params] at path
      obtain ⟨values,state⟩ := (law std.2.2.1 abi a (Surface.message j f) src dst n).success path
      exact ⟨by rw [output,values],state⟩
    · intro abi
      exact (std.2.2.2 d member abi (book a) a _ _ rfl).success path

end FormalEVM.IR.Auto.Batch.Asset

