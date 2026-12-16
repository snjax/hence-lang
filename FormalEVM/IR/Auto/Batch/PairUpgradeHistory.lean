import FormalEVM.IR.Auto.Batch.PairMigration

/-! One deployment and two supported histories, connected by a transaction-
boundary image replacement. Both peer obligations refer to the original
peer map with the respective client image installed at the same address. -/
namespace FormalEVM.IR.Auto.Batch.PairHistory
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {α β : Type}

/-- The later history starts in the actual world reached by the earlier
history. Physical pair agreement uses a single separated scope throughout.
The source table equality at migration covers every key. -/
def Upgrade (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor α)
    (left : α → List Nat) (leftPairs : α → Nat → Nat → Nat) (P : α → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint α))
    (gs : List (Group α)) (r w : List Nat)
    (extend : α → β) (replacement : Bytes)
    (right : β → List Nat) (rightPairs : β → Nat → Nat → Nat) (Q : β → Prop)
    (p' : Bucket.Plan) (events' : List Event) (ds' : List (Endpoint β))
    (gs' : List (Group β)) (r' w' : List Nat) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op op' : Opening)
      (calls calls' : List Invocation) (live : LP.Scope),
    let addr := request.addr
    let images := fun x => if x = addr then code else peers.code x
    let images' := fun x => if x = addr then replacement else peers.code x
    let ready := Ready live left leftPairs P
    let ready' := Ready live right rightPairs Q
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile addr = false →
    (∀ i ∈ calls, Direct addr i.frame) → (∀ i ∈ calls', Direct addr i.frame) →
    LP.Separate live →
    (∀ i ∈ calls, Covers ds r w live i.frame) → (∀ i ∈ calls', Covers ds' r' w' live i.frame) →
    SupportedSeries addr code ready ds gs images calls →
    SupportedSeries addr replacement ready' ds' gs' images' calls' →
    request.value = 0 ∧ plan.acceptsLength data.length ∧ runtime = code ∧
    ∃ a b receipts prior,
      let start := Creation.activate addr runtime s peers op
      let resumed := replaceImage addr replacement prior op'
      Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      Timed.Exact (left a) s ∧ P a ∧ leftPairs a = (fun _ _ => 0) ∧
      series calls start = some (receipts,prior) ∧
      Explains (Linked addr images code ready) (Receipt p events left leftPairs ds (groups gs r w))
        calls start a receipts prior b ∧
      Linked addr images code ready prior b ∧ DSL.Fixed.History ds a b ∧ P b ∧
      right (extend b) = left b ∧ rightPairs (extend b) = leftPairs b ∧ Q (extend b) ∧
      ready' (extend b) (project prior addr) ∧
      resumed.ledger.state.current = prior.ledger.state.current ∧
      resumed.ledger.nonce = prior.ledger.nonce ∧
      Linked addr images' replacement ready' resumed (extend b) ∧
      ∃ receipts' final c, series calls' resumed = some (receipts',final) ∧
        Explains (Linked addr images' replacement ready')
          (Receipt p' events' right rightPairs ds' (groups gs' r' w'))
          calls' resumed (extend b) receipts' final c ∧
        Linked addr images' replacement ready' final c ∧ DSL.Fixed.History ds' (extend b) c ∧ Q c

variable {previous current : List String} {left : α → List Nat} {right : β → List Nat}
  {leftPairs : α → Nat → Nat → Nat} {rightPairs : β → Nat → Nat → Nat}
  {P : α → Prop} {Q : β → Prop} {extend : α → β}
  {boot code replacement : Bytes} {plan : Timed.Plan} {ctor : Constructor α}
  {p p' : Bucket.Plan} {events events' : List Event}
  {ds : List (Endpoint α)} {ds' : List (Endpoint β)}
  {gs : List (Group α)} {gs' : List (Group β)} {r w r' w' : List Nat}

theorem Migration.chain
    (m : Migration previous current left right leftPairs rightPairs P Q extend)
    (earlier : Total boot code plan ctor left leftPairs P p events ds gs r w)
    (later : Continue left right leftPairs rightPairs P Q extend replacement p' events' ds' gs' r' w') :
    Upgrade boot code plan ctor left leftPairs P p events ds gs r w
      extend replacement right rightPairs Q p' events' ds' gs' r' w' := by
  intro req data runtime s fee peers op op' calls calls' live addr images images' ready ready'
    deployed native direct direct' sep scope scope' world world'
  obtain ⟨empty,len,img,a,b,rs,prior,ctorOk,slots,inv,zero,ran,path,last,past⟩ :=
    earlier peers op calls live deployed native direct sep scope world
  have same : (fun x => if x = addr then replacement else prior.ledger.code x) = images' := by
    funext x
    rw [last.2.1]
    by_cases eq : x = req.addr <;> simp [addr,images',eq]
  have resume := later addr prior op' calls' live last.1.2 native direct' sep scope'
  dsimp only at resume
  rw [same] at resume
  obtain ⟨migrated,storage,nonce,start,rs',final,c,ran',path',last',past'⟩ := resume world'
  exact ⟨empty,len,img,a,b,rs,prior,ctorOk,slots,inv,zero,ran,path,last,past,last.1.2.2.2.1,
    m.slots b,m.pairs b,migrated.2.2.1,migrated,storage,nonce,start,
    rs',final,c,ran',path',last',past',last'.1.2.2.2.1⟩

theorem Migration.upgrade {boot' : Bytes} {plan' : Timed.Plan} {ctor' : Constructor β}
    (m : Migration previous current left right leftPairs rightPairs P Q extend)
    (earlier : PairCertificate boot code plan ctor left leftPairs P p events ds gs r w)
    (later : PairCertificate boot' replacement plan' ctor' right rightPairs Q p' events' ds' gs' r' w') :
    Upgrade boot code plan ctor left leftPairs P p events ds gs r w
      extend replacement right rightPairs Q p' events' ds' gs' r' w' :=
  m.chain earlier.total (m.resume later)

end FormalEVM.IR.Auto.Batch.PairHistory
