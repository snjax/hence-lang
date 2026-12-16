import FormalEVM.IR.Auto.ServicePeerGas
import FormalEVM.IR.Auto.ServiceRouteResolution
import FormalEVM.IR.Auto.ServiceRoutePrice

/-! Backward funding for a static read followed by an arbitrary continuation.
    The factory and quote peer have independent optional budgets. Additional
    conditions on the observed result pass through to the continuation only
    when that continuation was actually entered. -/
namespace FormalEVM.IR.Auto.ServiceStaticGas
open EVM World.Execution ServiceSwapGas
open World hiding Bytes
open FrameProof.Remote
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

/-- Includes nested reads at the target. Aliased roles must satisfy all
    applicable conditions. An unpriced read uses only the EIP-150 residual. -/
def Metered (b : ChildBudget) (target : Address) (result : Option Outcome) : Prop :=
  ∀ o, result = some o → ∀ x ∈ o.observed, x.frame.owner = target →
    x.kind = .staticCall → Covers b x

theorem unmetered (target : Address) (result : Option Outcome) :
    Metered none target result := by simp [Metered, ServiceSwapGas.Covers]

variable {c : Limits} {b : ChildBudget} {j : State} {p q : Process} {t target asset : Address}
  {tail fee cap gas ret : Nat} {args : Bytes} {xs : List Nat} {k : StaticWord.Continuation}
  {P : Option Outcome → Prop} {result : Option Outcome}

private def readThen (j : State) (p : Process) (target : Address) (args : Bytes) (xs : List Nat)
    (post : Process → Exit → Option Outcome) :=
  if p.env.gas < StaticRead.fee p target then some ⟨j,.exception,0,p.observations⟩
  else if p.journal.depth+1 > 1024 then post (StaticRead.declined p target xs) .refused
  else (run (StaticRead.entry p target) (StaticRead.child p target args)).bind fun a =>
    post (StaticRead.finish p target args xs a) a.exit

private theorem read {post : Process → Exit → Option Outcome}
    (known : c.bounded → b.isSome)
    (next : ∀ q ex, P (post q ex) → Funded c t q tail (post q ex)) :
    let result := readThen j p target args xs post
    P result → Metered b target result → Funded c t p (launch b tail) result := by
  have cold : StaticRead.fee p target ≤ 2602 := Reserve.cold p target
  have min := launch_min b tail
  dsimp only
  unfold readThen
  split
  · intro _ _; exact stopped (.inr (by omega))
  split
  · intro ok _
    have gas : (StaticRead.declined p target xs).env.gas = p.env.gas - StaticRead.fee p target := rfl
    exact (next _ .refused ok).localStep (fee:=2602) rfl rfl (by omega) min
  cases ran : run (StaticRead.entry p target) (StaticRead.child p target args) with
  | none => intro _ _ o h; contradiction
  | some a =>
    simp only [Option.bind_some]
    intro ok meter
    let q := StaticRead.finish p target args xs a
    let x : Observation := ⟨.staticCall,StaticRead.child p target args,a.exit,a.gasLeft⟩
    have seen : q.observations = p.observations ++ (x :: a.observed) := rfl
    have h := next q a.exit ok
    intro o done
    obtain ⟨_, obs, _⟩ := h o done
    have cover := meter o done x (by rw [obs, seen]; simp) rfl rfl
    exact h.advance (x :: a.observed) seen rfl
      (fun _ => afterLaunch (p:=p) (q:=q) (t:=target) (x:=x) rfl rfl known cover) o done

def budget (b : ChildBudget) (tail : Nat) := launch b (ServicePeerGas.guard tail)

/-- A checked word, with any further observations required by the suffix. -/
theorem underInvoke (known : c.bounded → b.isSome)
    (next : ∀ q x, P (k q x) → Funded c t q tail (k q x)) :
    let result := StaticWord.invoke j p target args xs k
    P result → Metered b target result → Funded c t p (budget b tail) result := by
  refine read (P:=P) (p:=p) (j:=j) (target:=target) (args:=args) (xs:=xs)
    (post:=fun q ex => StaticWord.settle j q xs ex k) (tail:=ServicePeerGas.guard tail) known ?_
  intro q ex
  unfold StaticWord.settle
  cases PeerCall.result ex with
  | none => intro _; exact denied (fee:=32) (Nat.le_max_left _ _)
  | some x =>
    have h := ServicePeerGas.underTimed (P:=P) (j:=j) (p:=q) (fee:=27)
      (next (PeerCall.proceed q xs) x) rfl rfl rfl
    exact fun ok => (h ok).weaken (Nat.le_max_right _ _)

theorem invoke (known : c.bounded → b.isSome)
    (next : ∀ q x, Funded c t q tail (k q x))
    (meter : Metered b target (StaticWord.invoke j p target args xs k)) :
    Funded c t p (budget b tail) (StaticWord.invoke j p target args xs k) :=
  underInvoke (P:=fun _ => True) known (fun q x _ => next q x) trivial meter

private theorem fundedPrefix
    (h : P result → Metered b target result → Funded c t q tail result)
    (seen : q.observations = p.observations)
    (write : q.env.readOnly = p.env.readOnly)
    (cost : q.env.gas = p.env.gas - fee) (le : fee ≤ cap) :
    let out := Market.Exact.low j p fee result
    P out → Metered b target out → Funded c t p (cap + tail) out := by
  intro out ok meter
  exact (ServicePeerGas.underTimed (P:=fun r => P r ∧ Metered b target r)
    (fun both => h both.1 both.2) seen write cost ⟨ok,meter⟩).weaken (Nat.add_le_add_right le _)

private def address (j : State) (ret : Nat) (xs : List Nat) (k : StaticWord.Continuation)
    (q : Process) (ex : Exit) :=
  match StaticRead.answer ex with
  | some x => Market.Exact.low j q 65 (k (Gate.back q ret (x::xs) 65) x)
  | none => Gate.rejected j q (StaticRead.addressCost ex)

/-- The two MSTOREs expand to at most two words, then one cold SLOAD. -/
theorem findFee (p : Process) : Market.Find.fee p ≤ 2146 := by
  simp only [Market.Find.fee,Market.Find.cost,Market.Find.header,Storage.sloadCost,
    List.length_append,write_length,memCost,words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul,Nat.reducePow]
  split <;> omega

def searchBudget (b : ChildBudget) (tail : Nat) := 2146 + launch b (65 + tail)

theorem underSearch (known : c.bounded → b.isSome)
    (next : ∀ q x, P (k q x) → Funded c t q tail (k q x)) :
    let result := ServiceFind.search j p gas target asset ret xs k
    P result → Metered b target result → Funded c t p (searchBudget b tail) result := by
  let q := Market.Find.readyAt gas p asset ret xs
  have launch := read (t:=t) (P:=P) (p:=q) (j:=j) (target:=target)
    (args:=Exchange.Factory.query asset) (xs:=ret::xs) (tail:=65+tail)
    (post:=address j ret xs k) known
  refine fundedPrefix (P:=P) (j:=j) (target:=target) (launch ?_) rfl rfl rfl (findFee p)
  intro fin ex
  unfold address
  cases StaticRead.answer ex with
  | none =>
    intro _
    apply denied (fee:=StaticRead.addressCost ex)
    unfold StaticRead.addressCost
    repeat' split
    all_goals omega
  | some x =>
    exact ServicePeerGas.underTimed (P:=P) (j:=j) (p:=fin) (fee:=65)
      (next (Gate.back fin ret (x::xs) 65) x) rfl rfl rfl

theorem search (known : c.bounded → b.isSome)
    (next : ∀ q x, Funded c t q tail (k q x))
    (meter : Metered b target (ServiceFind.search j p gas target asset ret xs k)) :
    Funded c t p (searchBudget b tail) (ServiceFind.search j p gas target asset ret xs k) :=
  underSearch (P:=fun _ => True) known (fun q x _ => next q x) trivial meter

theorem quoteFee (m : Bytes) : Market.Peer.Quote.cost m ≤ 45 := by
  simp only [Market.Peer.Quote.cost,Market.Peer.headFee,Market.Peer.storeFee,Market.Peer.header,
    List.length_append,write_length,EVM.expand,show (32=0)=False by decide,↓reduceIte,memCost,
    words,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul,Nat.reducePow]
  omega

def outputBudget (b : ChildBudget) (tail : Nat) := 45 + budget b tail

variable {query reject exit : Nat} {ends : ServiceRoutes.Settlements}
  {peer to : Address} {cont : ServiceRoutePrice.Continue}

/-- The suffix can use its own token limits and a separate budget for
    the eventual payment to the peer. No address inequality is required. -/
theorem underOutput (known : c.bounded → b.isSome)
    (next : ∀ q x, let r := ServiceRoutePrice.fromPeer j query reject exit ends t peer to cont q x
      P r → Funded c t q tail r) :
    let result := ServiceRoutePrice.output j p query reject exit gas ends t peer to cont
    P result → Metered b peer result → Funded c t p (outputBudget b tail) result := by
  refine fundedPrefix (P:=P) (j:=j) (p:=p) (q:=ServicePeerQuote.ready p gas peer to)
    (target:=peer) (underInvoke (P:=P) (j:=j) (args:=Market.Peer.quoteData (Pure.input p.env))
      (xs:=[peer.val,to.val]) (k:=ServiceRoutePrice.fromPeer j query reject exit ends t peer to cont)
      known next) rfl rfl rfl (quoteFee p.cpu.memory)

theorem output (known : c.bounded → b.isSome)
    (next : ∀ q x, Funded c t q tail (ServiceRoutePrice.fromPeer j query reject exit ends t peer to cont q x))
    (meter : Metered b peer (ServiceRoutePrice.output j p query reject exit gas ends t peer to cont)) :
    Funded c t p (outputBudget b tail) (ServiceRoutePrice.output j p query reject exit gas ends t peer to cont) :=
  underOutput (P:=fun _ => True) known (fun q x _ => next q x) trivial meter

end FormalEVM.IR.Auto.ServiceStaticGas
