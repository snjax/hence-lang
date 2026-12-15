import FormalEVM.IR.Auto.ServiceContinuation
import FormalEVM.IR.Auto.ServiceRouteReserve
import FormalEVM.IR.Auto.ServiceRouteSettlement

/-! Transport terminal observations along the actual registry, quotation
    and reserve calls. The caller supplies only a proof for the last stage.
    The preceding requests and their answers are fixed by execution. -/
namespace FormalEVM.IR.Auto
open World World.Execution
open DSL.Service (Imports Program Translation)
open ServiceRoutes (Hop Sites Settlements)
open ServiceReplay
set_option maxRecDepth 15000
set_option maxHeartbeats 500000

namespace ServiceRoutePrice
variable {code : EVM.Bytes} {sites : Sites} {ends : Settlements}
  {query reject exit gas : Nat} {j : State} {f : World.Frame}
  {p : Process} {hop : Hop} {token peer to : Address} {o : Outcome}

def AtSettlement (code : EVM.Bytes) (token : Address) (ends : Settlements)
    (hop : Hop) (peer to : Address) (b : Process) (x n : Nat) : Prop :=
  ServicePaymentResult.Open code b ∧ x < EVM.modulus ∧
  b.cpu = ⟨(ends hop.exact).price,ServiceRouteSettlement.stack hop.exact x n peer to,b.cpu.memory⟩ ∧
  b.cpu.memory.length = 64 ∧ (project b.journal b.env.owner).current 0 = token.val

def Finished (j : State) (f : World.Frame) (p : Process) (hop : Hop)
    (token peer : Address) (o : Outcome) (post : Process → Nat → Nat → Nat → Prop) : Prop :=
  ∃ b r n x, n < EVM.modulus ∧ r < EVM.modulus ∧
    (hop.exact = .input → n = arg (snapshot p) 0) ∧
    DSL.Exchange.price hop.exact r (snapshot p).balance n = .success x ∧ snapshot b = snapshot p ∧
    b.journal.ledger = p.journal.ledger ∧ World.Execution.eval j b = some o ∧ post b r x n ∧
    ∀ s, ServiceRouteSource.sameFactory j f hop s →
      ServiceRouteSource.Reads f.owner (ServiceRouteSource.answers hop peer.val (answers hop.exact n r))
        (ServiceRouteSource.history hop (snapshot p) s peer.val ++ effects p token peer hop.exact n r)
        b.observations

theorem History.follow (h : History code sites ends query reject exit gas)
    (ready : ServiceRoutes.Ready code sites j f hop token peer to p)
    (ran : World.Execution.eval j p = some o) (ok : o.exit.success = true)
    (post : Process → Nat → Nat → Nat → Prop)
    (finish : ∀ b r x n, AtSettlement code token ends hop peer to b x n →
      n < EVM.modulus → r < EVM.modulus → (hop.exact = .input → n = arg (snapshot p) 0) →
      DSL.Exchange.price hop.exact r (snapshot p).balance n = .success x → snapshot b = snapshot p →
      World.Execution.eval j b = some o → post b r x n) :
    Finished j f p hop token peer o post := by
  let k := fun b x n => protect (AtSettlement code token ends hop peer to b x n) (World.Execution.eval j b)
  have ctx : Site code token p :=
    ⟨ready.img,ready.slot,ready.balance,ready.rw,ready.size,ready.busy,ready.owner⟩
  have cpu := ready.cpu
  have priced : Priced j f p hop token peer k o := by
    apply h.observed ready _ ok
    cases side : hop.exact <;> rw [side] at cpu
    · refine (h.input ctx cpu (ready.positive side) j k ?_).symm.trans ran
      intro b x a
      exact (protect_true (valid := AtSettlement code token ends hop peer to b x _)
        ⟨⟨a.img,a.direct,a.busy,a.rw⟩,a.fit,by rw [side]; exact a.cpu,a.sizeEq,a.slot⟩).symm
    · refine (h.output ctx cpu j k ?_).symm.trans ran
      intro b x n a
      exact (protect_true (valid := AtSettlement code token ends hop peer to b x n)
        ⟨⟨a.img,a.direct,a.busy,a.rw⟩,a.fit,by rw [side]; exact a.cpu,a.sizeEq,a.slot⟩).symm
  obtain ⟨b,r,n,x,nw,rw,input,price,same,book,endRun,seen⟩ := priced
  obtain ⟨atSite,step⟩ := protect_success endRun
  exact ⟨b,r,n,x,nw,rw,input,price,same,book,step,finish b r x n atSite nw rw input price same step,seen⟩

end ServiceRoutePrice
end FormalEVM.IR.Auto
