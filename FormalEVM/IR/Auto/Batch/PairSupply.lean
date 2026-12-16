import FormalEVM.IR.Auto.Batch.PairNet
import FormalEVM.DSL.Fixed.Balances

/-! Optional totalSupply law for providers used as a stock of pre-issued
shares. The invariant must account for the very book used by the payments.
The scalar that witnesses its sum is inferred from the getter itself. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open DSL.Fixed EVM FrameProof Coverage World.Execution PairHistory

variable {σ : Type} {book : σ → Nat → Nat} {safe : σ → Prop} {ds : List (Endpoint σ)}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {events : List Event}

def SupplyGetter (safe : σ → Prop) (book : σ → Nat → Nat) (d : Endpoint σ) :=
  ∀ a ctx, safe a → Flow.All (fun r => ∃ n, r.values = [n] ∧ n < 2^256 ∧
    sumsTo (book a) n ∧ book r.state = book a) (d.admit a ctx [])

def Supply (book : σ → Nat → Nat) (safe : σ → Prop) (ds : List (Endpoint σ)) :=
  Implements book ds .totalSupply (SupplyGetter safe)

theorem supplyGetter {name : String} {answer : σ → Context → Nat}
    (sum : ∀ a ctx, safe a → sumsTo (book a) (answer a ctx)) :
    SupplyGetter safe book (query name [] .uint
      (fun a ctx => show DSL.Fixed.Flow Nat from pure (answer a ctx))) := by
  intro a ctx ok
  unfold Endpoint.admit
  split
  case isFalse => exact Flow.All.fail
  simp only [query,applyArgs,Bind.bind,Pure.pure,Flow.bind,require]
  split
  · exact ⟨_,rfl,by simp only [Atom.accepts,decide_eq_true_eq] at *; assumption,sum a ctx ok,rfl⟩
  · trivial

macro "verify_supply " table:ident " at " index:num " using " rule:ident : tactic =>
  `(tactic| (
    refine ⟨$table:ident[$index],List.getElem_mem _,rfl,?_⟩
    simp only [$table:ident,List.getElem_cons_zero,List.getElem_cons_succ]
    apply supplyGetter
    intro a ctx h
    unfold $rule:ident at h
    run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => g.casesAnd
    assumption))

/-- Only the address range belongs to this storage column. Higher keys
may belong to unrelated tables and do not contribute to the sum. -/
def stored (base : Nat) (s : Storage.State) (k : Nat) :=
  if k < 2^160 then s.current (base + k) else 0

theorem stored_eq {base : Nat} {a : σ} {s : Storage.State} {n : Nat}
    (layout : Physical book slots base) (fit : Fits slots a s) (total : sumsTo (book a) n) :
    stored base s = book a := by
  funext k
  unfold stored
  split
  · exact layout a s fit k ‹_›
  · exact (total.2 k (Nat.le_of_not_lt ‹_›)).symm

def SupplyReceipt (book : σ → Nat → Nat) (safe : σ → Prop) (ds : List (Endpoint σ))
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (events : List Event) :=
  ∀ (j : State) (f : World.Frame) (o : Outcome) (a b : σ),
    safe a → Region.sig (World.Pure.input f) = FixedEntry.tag (TokenPeer.interface .totalSupply) →
    Transition events slots pairs ds j a f o b → o.exit.success = true →
    ∃ n, o.exit = .returned (payload [n]) ∧ Remote.decode o.exit = .returned [n] ∧
      n < 2^256 ∧ sumsTo (book a) n ∧ book b = book a ∧
      ∀ base, Physical book slots base → Fits slots a (project j f.owner) →
        sumsTo (stored base (project j f.owner)) n

theorem Supply.settles {code : Bytes} {guarded : Bool} {p : Bucket.Plan}
    (total : Supply book safe ds)
    (route : ∃ rows, FixedEntry.Checked code p (ds.map Endpoint.header) rows guarded) :
    SupplyReceipt book safe ds slots pairs events := by
  obtain ⟨d,here,abi,law⟩ := total
  intro j f o a b ok selector step success
  cases step with
  | abort failed _ => rw [failed] at success; contradiction
  | @commit e mem hit _ _ tr res path output _ _ =>
    rw [← abi] at selector
    have eq := uniqueSelector route mem here (hit.symm.trans selector)
    subst e
    have zero : Surface.params d.header (World.Pure.input f) = [] := by rw [abi]; rfl
    unfold Remote.program at path
    rw [zero] at path
    obtain ⟨n,values,bound,sum,stable⟩ := (law a (Surface.message j f) ok).success path
    rw [values] at output
    refine ⟨n,output,?_,bound,sum,stable,?_⟩
    · have small : n < 256^32 := bound
      simp [output,Remote.decode,payload,World.Exit.success,World.Calls.data,
        write_length,read_write,Nat.mod_eq_of_lt small]
    · intro base layout fit
      rwa [stored_eq layout fit sum]

end FormalEVM.IR.Auto.Batch.Asset
