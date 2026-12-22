import Hence.IR.Auto.Relation.MigrationBatch
import Hence.IR.Auto.Relation.MigrationDeploy

/-! Parameterized proxy deployment. Each CREATE has independent arguments,
    sender, gas budget and access list. Only the proxy's tuple determines
    the initial balances and ordinary state of the first epoch. -/
namespace Hence.IR.Auto.Relation
open EVM World World.Execution Proof Proof.Account

def BatchBudget (m : DSL.Method) (bs : Batch.Schedule) (init rt : EVM.Bytes)
    (x : Proxy.Setup) (target : Address) (args : List Nat) :=
  m.toSignature.accepts args = true ∧ Batch.Pairwise.clean bs.distinct x.sender.val args = true ∧
  Deployment.base (init ++ Batch.encode args) + Deployment.accessFee x.access +
    Batch.cost rt m.inputs bs args x.sender.val (Deployment.initial target.val x.access) +
    Deployment.deposit rt ≤ x.gas

/-- Using the same constructor to publish a different runtime requires a
    fresh bytecode check, including the suffix offset and the initcode cap. -/
theorem Installed.retarget {raw a m l name cap bs init rt deploy code}
    (v : Installed raw a m l name cap bs init rt)
    (size : deploy.length + 32*m.inputs.length ≤ 49152)
    (check : Batch.checked deploy code m.inputs bs = true) :
    Constructed raw a m l bs deploy code True :=
  { v.proof with
    size
    creation := Batch.run check v.proof.safe
    runtime := True.intro }

def BeginsBatch (raw next : List Nat) (l r : Layout) (name : String) (cap limit : Nat)
    (init rt init' rt' deploy code : EVM.Bytes) (admin first second : Address) (route : Route) :=
  ∃ a m bs b n cs, Installed raw a m l name cap bs init rt ∧
    Installed next b n r name limit cs init' rt' ∧ Constructed raw a m l bs deploy code True ∧
    Launch ⟨admin,first,second,true⟩ route fun target ledger x y z =>
      ∀ xs ys zs, BatchBudget m bs init rt x first xs → BatchBudget n cs init' rt' y second ys →
      BatchBudget m bs deploy code z target zs →
      ∃ s t j, Account.launch (init ++ Batch.encode xs) ledger x.sender first x.gas x.access = some s ∧
        Account.launch (init' ++ Batch.encode ys) s.ledger y.sender second y.gas y.access = some t ∧
        Account.launch (deploy ++ Batch.encode zs) t.ledger z.sender target z.gas z.access = some j ∧
        j.ledger.code first = rt ∧ j.ledger.code second = rt' ∧ j.ledger.code target = code ∧
        DSL.Source.Factory.initializes ⟨⟨a,[]⟩,m⟩ z.sender.val zs [] {result := .success 0}
          (decode l name (project j target)) ∧
        Epoch a l name cap false (project j target) ∧
        ∀ f : World.Frame, f.owner = target → f.codeAt = target → WorldReady a l code j f

theorem Installed.begins {raw a m l name cap bs init rt next b n r limit cs init' rt' deploy code
    admin first second route}
    (old : Installed raw a m l name cap bs init rt)
    (later : Installed next b n r name limit cs init' rt')
    (stable : Durable l)
    (boot : Constructed raw a m l bs deploy code True)
    (seq : Consecutive ⟨admin,first,second,true⟩ route) :
    BeginsBatch raw next l r name cap limit init rt init' rt' deploy code admin first second route := by
  refine ⟨a,m,bs,b,n,cs,old,later,boot,seq.launch ?_⟩
  rintro target ledger place x y z xs ys zs ⟨ax,px,gx⟩ ⟨ay,py,gy⟩ ⟨az,pz,gz⟩
  have hx := old.proof.progress _ first.val xs _ x.sender.isLt ax px _ gx
  have hy := later.proof.progress _ second.val ys _ y.sender.isLt ay py _ gy
  have hz := boot.progress _ target.val zs _ z.sender.isLt az pz _ gz
  obtain ⟨s,t,j,f1,f2,f3,firstCode,secondCode,image,current,original⟩ :=
    Migration.triple (x := x) (y := y) (z := z) place ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩
  obtain ⟨accepted,sound⟩ := old.initializes _ target.val z.access zs z.sender.isLt az pz
  obtain ⟨decodeEq,ready⟩ := sound.same current (stable.same current)
  refine ⟨s,t,j,f1,f2,f3,firstCode,secondCode,image,decodeEq.symm ▸ accepted,⟨ready,?_⟩,?_⟩
  · exact (congrFun current _).trans
      (intact (p := Deployment.initial target.val z.access) old.separated
        (boot.fresh z.sender.isLt hz).2.2 Proxy.tag (by decide))
  · intro f owner dest
    refine ⟨dest ▸ place.native,dest ▸ image,?_,owner ▸ ready.ordinary⟩
    rw [owner,original]
    exact sound.ordinary.1

end Hence.IR.Auto.Relation
