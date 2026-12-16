import FormalEVM.IR.Auto.Batch.PairAsset
import FormalEVM.IR.Auto.Batch.AddressTail
import FormalEVM.IR.Auto.Batch.PairBooks
import FormalEVM.IR.Auto.Batch.PairFlow
import FormalEVM.IR.Auto.Batch.RoleProduct

/-! Replay any interleaving of token reads, payments and collections against
the installed DSL images. The state at each read includes prior writes. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {guarded : Bool} {σ : Type} {code : Bytes} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
  {safe : σ → Prop} {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw} {book : σ → Nat → Nat}

/-- No conditions on the amounts, ordering or aliasing of the parties. -/
inductive Leg : Request × Reply → Prop
  | read (t k n : Nat) : Leg (⟨t,TokenPeer.interface .balanceOf,[k]⟩,.returned [n])
  | supply (t n : Nat) : Leg (⟨t,TokenPeer.interface .totalSupply,[]⟩,.returned [n])
  | pay (t dst n : Nat) : Leg (Sends.ack ⟨t,TokenPeer.interface .transfer,[dst,n]⟩)
  | take (t src dst n : Nat) : Leg (Sends.ack ⟨t,TokenPeer.interface .transferFrom,[src,dst,n]⟩)

private theorem successful {v : Calls.Visit} (leg : Leg v.entryValue) :
    v.outcome.exit.success = true := by
  have ok : v.entryValue.2 ≠ .reverted := by
    generalize v.entryValue = e at *
    cases leg <;> intro h <;> contradiction
  cases success : v.outcome.exit.success
  · simp [Visit.entryValue,Remote.decode,Remote.Token.decode,success] at ok
  · rfl

private theorem step {req : Request} {ans : Reply} {caller token : World.Address}
    {a b : Nat → Nat} (who : Nat) (leg : Leg (req,ans)) (target : req.target = token.val)
    (read : ∀ k, req.method = TokenPeer.interface .balanceOf → req.args = [k] →
      ans = .returned [a k] ∧ b = a)
    (stable : req.method = TokenPeer.interface .totalSupply → b = a)
    (pay : ∀ dst n, req.method = TokenPeer.interface .transfer → req.args = [dst,n] →
      Moves a b caller.val dst n)
    (take : ∀ src dst n, req.method = TokenPeer.interface .transferFrom → req.args = [src,dst,n] →
      Moves a b src dst n) :
    observedBalance token who (req,ans) (a who) ∧
      b who + (shift caller token who (req,ans)).1 = a who + (shift caller token who (req,ans)).2 := by
  cases leg with
  | read t k n =>
    obtain ⟨ans,rfl⟩ := read k rfl rfl
    simp only [Reply.returned.injEq,List.cons.injEq,and_true] at ans
    have flag : (TokenPeer.interface .balanceOf).view = true := rfl
    change t = token.val at target
    simp [observedBalance,flag,shift,acknowledged,target,ans]
    grind
  | supply t n =>
    have flag : (TokenPeer.interface .totalSupply).view = true := rfl
    have distinct : TokenPeer.interface .totalSupply ≠ TokenPeer.interface .balanceOf := by decide
    simp [observedBalance,shift,acknowledged,flag,distinct,stable rfl]
  | pay t dst n =>
    have h := (pay dst n rfl rfl).2 who
    have flag : (TokenPeer.interface .transfer).view = false := rfl
    change t = token.val at target
    simp [observedBalance,shift,acknowledged,movement,flag,target]
    simpa only [eq_comm] using h
  | take t src dst n =>
    have h := (take src dst n rfl rfl).2 who
    have flag : (TokenPeer.interface .transferFrom).view = false := rfl
    change t = token.val at target
    simp [observedBalance,shift,acknowledged,movement,flag,target]
    simpa only [eq_comm] using h

/-- A certificate for every address using this exact runtime image. -/
def Matches (book : σ → Nat → Nat) (guarded : Bool) (code : Bytes)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (P : Remote.EffectLaw) :=
  ∀ ⦃caller images j o obs vs ready before after⦄,
    Scan P images caller o j obs vs →
    ReplayBy ready (ChangeAt guarded code slots pairs p events ds gs r w) vs before after →
    ∀ token, images token = code → (∀ e ∈ vs.map Calls.Visit.entryValue, Leg e) →
    ∀ who, FlowBalance caller token who (vs.map Calls.Visit.entryValue)
      (book (before token) who) (book (after token) who)

theorem net (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (settles : Settles book ds slots pairs events) :
    Matches book guarded code slots pairs p events ds gs r w P := by
  intro caller images j o obs vs ready before after path replay token installed legs who
  induction replay generalizing j obs with
  | done => exact rfl
  | @step v vs before next last _ change _ _ ih =>
    cases path with
    | @step _ _ req entry f out _ _ child _ ran kind rest =>
      obtain ⟨leg,tail⟩ := List.forall_mem_cons.mp legs
      let e := Calls.Visit.entryValue ⟨req,entry,f,out⟩
      suffices eq : observedBalance token who e (book (before token) who) ∧
          book (next token) who + (shift caller token who e).1 =
            book (before token) who + (shift caller token who e).2 from
        ⟨eq.1,_,eq.2,ih rest tail⟩
      have addr : req.target = f.owner.val := by rw [child.target,child.direct]
      by_cases same : token = f.owner
      · subst token
        have image : entry.ledger.code f.codeAt = code := by
          rw [child.imagesEq,child.direct,installed]
        obtain ⟨d,mem,header,hit,args⟩ := ((acts _ _ _ _ _ kind ran).2 image).2.2.1
        simp only [ChangeAt,image,ite_true] at change
        obtain ⟨b,receipt,rfl⟩ := change
        have ok := successful (v := ⟨req,entry,f,out⟩) leg
        have facts := settles _ _ _ _ _ _ mem hit receipt.transition ok
        rw [header] at args
        simp only [args,header] at facts
        simp only [ite_true]
        apply step who leg addr
        · intro k method params
          obtain ⟨data,stable,fit⟩ := facts.1 k method params
          have flag : req.method.view = true := by rw [method]; rfl
          have bound : book (before f.owner) k < 256^32 := fit
          exact ⟨by simp [flag,data,Remote.decode,payload,
            World.Exit.success,World.Calls.data,write_length,read_write,Nat.mod_eq_of_lt bound],stable⟩
        · exact facts.2.2.2
        · intro dst n method params
          simpa only [child.sender] using (facts.2.1 dst n method params).2
        · exact fun src dst n method params => (facts.2.2.1 src dst n method params).2
      · have different : req.target ≠ token.val := fun eq => same (Fin.ext (eq.symm.trans addr))
        have stable : next token = before token := by
          unfold ChangeAt at change
          split at change
          · obtain ⟨_,_,rfl⟩ := change
            simp [same]
          · rw [change]
        simp [e,observedBalance,shift,movement,Calls.Visit.entryValue,different,stable]

/-- The address-table base is proved for the generated layout, even if
a different provider uses a different number of leading scalar slots. -/
def Physical (book : σ → Nat → Nat) (slots : σ → List Nat) (base : Nat) :=
  ∀ a j, Fits slots a j → ∀ who, who < 2^160 → j.current (base + who) = book a who

theorem physical {fields : σ → List Nat} {base : Nat} (fixed : ∀ a, base = (fields a).length) :
    Physical book (fun a => AddressTail.encode (fields a) (book a)) base := by
  intro a j h who width
  have eq := congrFun h (base + who)
  simpa only [overlay,AddressTail.read _ _ (fixed a) width,Option.getD_some] using eq

end FormalEVM.IR.Auto.Batch.Asset
