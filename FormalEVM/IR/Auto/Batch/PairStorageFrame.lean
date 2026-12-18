import FormalEVM.IR.Auto.Batch.StorageFrame
import FormalEVM.IR.Auto.Batch.PairDispatch

/-! An allowance table adds precisely one possible source for a changed word.
The physical key theorem does not require injectivity of the hash. The
separate logical history theorem still requires LP.Separate on live pairs. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {σ : Type} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
  {ds : List (Endpoint σ)} {events : List Event} {safe : σ → Prop} {live : LP.Scope}
  {a b : σ} {s t : Storage.State} {j : State} {f : World.Frame} {o : Outcome}

namespace StorageFrame

def paired (live : LP.Scope) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) :
    Layout σ := fun a b k x y =>
  field slots a b k x y ∨
  ∃ u v, live u v ∧ LP.limit u v = k ∧ pairs a u v = x ∧ pairs b u v = y

theorem write {key : Nat × Nat}
    (width : (slots a).length = (slots b).length)
    (pre : PairState.Represents live slots pairs a s) (active : live key.1 key.2)
    (post : PairWrites.effect slots pairs key a b s t) :
    Preserved (paired live slots pairs) a b s t := by
  refine overlayFrame width pre.1 post.2 (fun _ _ _ h => .inl h) ?_
  intro k changed
  unfold assign at changed ⊢
  split at changed
  next eq =>
    subst k
    exact .inr ⟨key.1,key.2,active,rfl,(pre.2 _ _ active).symm,by simp⟩
  exact (changed rfl).elim

theorem effects (width : ∀ x y, (slots x).length = (slots y).length)
    (pre : PairState.Represents live slots pairs a (project j f.owner))
    (h : PairHistory.Effects events slots pairs ds live j a f o) :
    Matches (paired live slots pairs) ds j a f o := by
  rcases h with abort | ⟨d,mem,hit,allow,free,normal | table⟩
  · exact .inl abort
  · cases normal.2 with
    | abort fail back => exact .inl ⟨fail,back⟩
    | commit tr res path out change release =>
      exact .inr ⟨d,mem,hit,allow,free,tr,res,path,out,release,
        fun k ne => .inl (applied (width _ _) pre.1 change k ne)⟩
  cases table.2 with
  | abort fail back => exact .inl ⟨fail,back⟩
  | commit valid res path out _ _ change release =>
    exact .inr ⟨d,mem,hit,allow,free,[],res,by rw [path]; rfl,out,release,
      write (width _ _) pre (table.1 valid) change⟩

end StorageFrame

def PairFramed (code : Bytes) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (ds : List (Endpoint σ)) (r w : List Nat) (guarded : Bool := true) : Prop :=
  ∀ {live : LP.Scope} {j : State} {a : σ} {f : World.Frame} {o : Outcome},
    j.ledger.code f.codeAt = code → f.codeAt = f.owner →
    (guarded = false → ¬ Gate.locked j f.owner) →
    PairHistory.Ready live slots pairs safe a (project j f.owner) →
    PairHistory.Covers ds r w live f → World.Execution.run j f = some o →
    Isolated (ds.map Endpoint.header) j f o ∧
    StorageFrame.Matches (StorageFrame.paired live slots pairs) ds j a f o

theorem PairCertificate.frame {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {p : Bucket.Plan} {gs : List (Group σ)} {r w : List Nat} {guarded : Bool}
    (v : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (width : ∀ x y, (slots x).length = (slots y).length) :
    PairFramed code slots pairs safe ds r w guarded := by
  intro live j a f o image direct free pre scope actual
  have native : World.Calls.precompile f.codeAt = false := by
    cases h : World.Calls.precompile f.codeAt
    · rfl
    · simp [World.Execution.run,h] at actual
  have facts := PairHistory.dispatch v policy free image native direct pre scope
  exact ⟨isolated (facts.1.reentry actual), StorageFrame.effects width pre.1 (facts.2 _ actual)⟩

end FormalEVM.IR.Auto.Batch
