import FormalEVM.IR.Auto.ServicePeerQuote
import FormalEVM.IR.Auto.ServiceRoutedPrice
import FormalEVM.IR.Auto.ServiceRoutes
import FormalEVM.Market.Exact.Read

/-! Replay reserve reads and routed arithmetic with a checked continuation.
    The amount used by the price and the limit test is the same word. -/
namespace FormalEVM.IR.Auto.ServiceRoutePrice
open EVM World.Execution
open World hiding Bytes
open Market
open DSL.Exchange (Exact price)
open ServiceReplay (arg)
open ServicePriceInputs (withPrice)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

variable {code : Bytes} {p b q : Process} {token peer to : Address}
  {query reject exit gas start ret pc fee x n r : Nat} {xs : List Nat} {e : Exact}

structure Site (code : Bytes) (token : Address) (p : Process) : Prop where
  img : image p = code
  slot : (project p.journal p.env.owner).current 0 = token.val
  balance : (snapshot p).balance < modulus
  rw : p.env.readOnly = false
  size : p.cpu.memory.length ≤ 64
  busy : Gate.locked p.journal p.env.owner
  direct : p.env.codeAt = p.env.owner

theorem Site.advance (h : Site code token p) (cost : Nat) (s : List Nat) (pos : Nat) :
    Site code token (next p cost ⟨pos,s,p.cpu.memory⟩ p.journal) :=
  ⟨h.img,h.slot,h.balance,h.rw,h.size,h.busy,h.direct⟩

structure Ready (code : Bytes) (token : Address) (d : Snapshot) (pc : Nat) (xs : List Nat)
    (e : Exact) (n : Nat) (b : Process) (x : Nat) : Prop extends Site code token b where
  snap : snapshot b = d
  cpu : b.cpu = ⟨pc,x::xs,b.cpu.memory⟩
  sizeEq : b.cpu.memory.length = 64
  ok : price e (read 32 b.cpu.memory) d.balance n = .success x
  fit : x < modulus

def priced (j : State) (fee reject exit pc : Nat) (xs : List Nat)
    (e : Exact) (n : Nat) (k : StaticWord.Continuation) : StaticWord.Continuation := fun p r =>
  let result := price e r (snapshot p).balance n
  let cost := withPrice fee reject exit e result
  match result with
  | .failure _ => Gate.rejected j p (cost+5)
  | .success x => Market.Exact.low j p cost
      (k (next p cost ⟨pc,x::xs,p.cpu.memory⟩ p.journal) x)

theorem finish (h : ServiceRoutedPrice.priced code (snapshot p) p.cpu fee reject exit pc
      xs p.cpu.memory e r n) (gate : Gate.Installed code reject)
    (atSite : Site code token p) (size : p.cpu.memory.length = 64)
    (word : read 32 p.cpu.memory = r) (width : xs.length ≤ 1019)
    (j : State) (k : StaticWord.Continuation)
    (follow : ∀ b x, Ready code token (snapshot p) pc xs e n b x → eval j b = k b x) :
    eval j p = priced j fee reject exit pc xs e n k p r := by
  unfold ServiceRoutedPrice.priced at h
  dsimp only at h
  have path := h p atSite.img rfl rfl
  unfold priced
  cases hr : price e r (snapshot p).balance n with
  | failure _ =>
    rw [hr] at path
    have deny : Gate.Deny (image p) reject := atSite.img.symm ▸ gate.deny
    refine Gate.Deny.linear (d:=reject) ?_ path rfl ?_ j
    · exact deny
    · simp; omega
  | success x =>
    rw [hr] at path
    apply Market.Exact.adv path
    apply follow
    exact ⟨atSite.advance _ _ _,rfl,rfl,size,word.symm ▸ hr,Market.Direct.quoteFits hr⟩

def reserve (j : State) (p : Process) (token : Address) (head ret : Nat)
    (xs : List Nat) (k : StaticWord.Continuation) :=
  Market.Exact.low j p (Query.fee p)
    (Market.Exact.query j p token head ret xs fun b => k b (read 32 b.cpu.memory))

theorem readReserve {reply head : Nat}
    (ok : ServiceQuotes.balance code query reply exit reject = true)
    (gate : Gate.Installed code reject) (atSite : Site code token p)
    (here : p.cpu.pc = query) (stack : p.cpu.stack = head::ret::xs)
    (width : xs.length ≤ 1016) (valid : ret ∈ jumpdests code)
    (j : State) (k : StaticWord.Continuation)
    (follow : ∀ b r, Site code token b → snapshot b = snapshot p →
      b.cpu = ⟨ret,head::xs,b.cpu.memory⟩ → b.cpu.memory.length = 64 →
      read 32 b.cpu.memory = r → eval j b = k b r) :
    eval j p = reserve j p token head ret xs k := by
  rw [ServiceQuotes.bufferedInvoke ok gate atSite.img here stack atSite.slot width valid j]
  unfold reserve Market.Exact.low
  split
  · rfl
  apply Market.Exact.read
  intro a n ran ans b
  have back := Query.preserved ran ans head ret xs
  have snap : snapshot b = snapshot p := by
    unfold snapshot; rw [back.ledger,back.frame]; rfl
  rw [back.mload]
  have size := back.size atSite.size
  exact follow b n ⟨back.image.trans atSite.img,by rw [back.storage]; exact atSite.slot,
    by rw [snap]; exact atSite.balance,back.readOnly.trans atSite.rw,
    Nat.le_of_eq size,back.locked.mpr atSite.busy,by rw [back.frame]; exact atSite.direct⟩ snap rfl size back.mload

open ServiceRoutes (Sites Settlements)
variable {sites : Sites} {ends : Settlements}

structure Certificate (code : Bytes) (sites : Sites) (ends : Settlements)
    (query reject exit gas : Nat) : Prop where
  direct : ServiceRoutes.reservePath code (sites .input).2 query (ends .input).reserve
  peer : ServicePeerQuote.Certificate code query reject (sites .output).2 gas (ends .output).reserve
  prices : ServiceRoutedPrice.Certificate code reject exit
    (ends .input).reserve (ends .output).reserve (ends .input).price (ends .output).price

abbrev Continue := Process → Nat → Nat → Option Outcome

def input (j : State) (p : Process) (query reject exit : Nat) (ends : Settlements)
    (token peer to : Address) (k : Continue) :=
  let s := ends .input
  let n := arg (snapshot p) 0
  let q := next p 17 ⟨query,[peer.val,s.reserve,to.val],p.cpu.memory⟩ p.journal
  Market.Exact.low j p 17 (reserve j q
    token peer.val s.reserve [to.val]
    (priced j 31 reject exit s.price [peer.val,to.val] .input n fun b x => k b x n))

theorem Certificate.input (h : Certificate code sites ends query reject exit gas)
    (atSite : Site code token p) (cpu : p.cpu = ⟨(sites .input).2,[peer.val,to.val],p.cpu.memory⟩)
    (positive : 0 < arg (snapshot p) 0) (j : State) (k : Continue)
    (follow : ∀ b x, Ready code token (snapshot p) (ends .input).price [peer.val,to.val]
        .input (arg (snapshot p) 0) b x → eval j b = k b x (arg (snapshot p) 0)) :
    eval j p = input j p query reject exit ends token peer to k := by
  have path := h.direct (snapshot p) peer.val to.val p.cpu.memory p atSite.img rfl cpu
  obtain ⟨_,_,balance⟩ := h.peer.balance
  apply Market.Exact.adv path
  apply readReserve balance h.peer.gate (atSite.advance _ _ _) rfl rfl (by simp) h.prices.valid.1
  intro b r ctx snap pos size word
  have eq : snapshot b = snapshot p := snap
  have posArg : 0 < arg (snapshot b) 0 := eq.symm ▸ positive
  have nextPath := h.prices.input (snapshot b) [peer.val,to.val] _ r
    (by simp) (by omega) word ctx.balance posArg
  rw [←pos,show read 32 ((snapshot b).input.data.drop 4) = arg (snapshot p) 0
    from congrArg (fun d => arg d 0) eq] at nextPath
  exact finish nextPath h.prices.gate ctx size word (by simp) j _
    fun q x ready => follow q x (by rw [eq] at ready; exact ready)

def fromPeer (j : State) (query reject exit : Nat) (ends : Settlements)
    (token peer to : Address) (k : Continue) : StaticWord.Continuation := fun p n =>
  let s := ends .output
  let xs := [peer.val,to.val]
  let q := ServicePeerQuote.atQuery p query s.reserve n xs
  Market.Exact.low j p 22 (reserve j q token n s.reserve xs fun b r =>
    if r = 0 then Gate.rejected j b 41
    else priced j 47 reject exit s.price (n::xs) .output n (fun a x => k a x n) b r)

def output (j : State) (p : Process) (query reject exit gas : Nat) (ends : Settlements)
    (token peer to : Address) (k : Continue) :=
  let q := ServicePeerQuote.ready p gas peer to
  Market.Exact.low j p (Peer.Quote.cost p.cpu.memory)
    (StaticWord.invoke j q peer (Peer.quoteData (Pure.input p.env)) [peer.val,to.val]
      (fromPeer j query reject exit ends token peer to k))

theorem Certificate.fromPeer (h : Certificate code sites ends query reject exit gas)
    (atSite : Site code token p) (here : p.cpu.pc = gas)
    (ans : StaticWord.Received p b [peer.val,to.val] n) (j : State) (k : Continue)
    (follow : ∀ a x, Ready code token (snapshot p) (ends .output).price [n,peer.val,to.val]
        .output n a x → eval j a = k a x n) :
    eval j b = fromPeer j query reject exit ends token peer to k b n := by
  have snap : snapshot b = snapshot p := by unfold snapshot; rw [ans.ledger,ans.frame]; rfl
  have ctx : Site code token b := by
    refine ⟨?_,?_,by rw [snap]; exact atSite.balance,?_,ans.size atSite.size,?_,?_⟩
    · rw [image,ans.ledger,ans.frame]; exact atSite.img
    · rw [project,ans.ledger,ans.frame]; exact atSite.slot
    · rw [ans.frame]; exact atSite.rw
    · rw [Gate.locked,ans.ledger,ans.frame]; exact atSite.busy
    · rw [ans.frame]; exact atSite.direct
  have fit : n < modulus := by rw [← ans.mload]; exact read_lt 32 _
  have path := h.peer.handoff (snapshot b) n [peer.val,to.val] b.cpu.memory
    (by simp) ans.room ans.mload b ctx.img rfl (by rw [←here,←ans.pc,←ans.stack])
  obtain ⟨_,_,balance⟩ := h.peer.balance
  apply Market.Exact.adv path
  apply readReserve balance h.peer.gate (ctx.advance _ _ _) rfl rfl (by simp) h.prices.valid.2
  intro a r saved same cpu size word
  have eq : snapshot a = snapshot p := same.trans snap
  have nextPath := h.prices.output (snapshot a) [peer.val,to.val] a.cpu.memory r n
    (by simp) (by omega) word saved.balance fit
  dsimp only at nextPath ⊢
  split at nextPath
  next zero =>
    rw [ite_eq_left zero]
    have stop := nextPath.2 a saved.img rfl cpu
    have deny : Gate.Deny (image a) reject := saved.img.symm ▸ h.prices.gate.deny
    refine Gate.Deny.linear (d:=reject) ?_ stop rfl (by simp) j
    exact deny
  next pos =>
    rw [ite_eq_right pos]
    rw [←cpu] at nextPath
    exact finish nextPath h.prices.gate saved size word (by simp) j _
      fun q x ready => follow q x (by rw [eq] at ready; exact ready)

theorem Certificate.output (h : Certificate code sites ends query reject exit gas)
    (atSite : Site code token p) (cpu : p.cpu = ⟨(sites .output).2,[peer.val,to.val],p.cpu.memory⟩)
    (j : State) (k : Continue)
    (follow : ∀ b x n, Ready code token (snapshot p) (ends .output).price [n,peer.val,to.val]
        .output n b x → eval j b = k b x n) :
    eval j p = output j p query reject exit gas ends token peer to k := by
  obtain ⟨path,site⟩ := h.peer.prepared (peer:=peer) (recipient:=to) atSite.img
    (congrArg EVM.Frame.pc cpu) (congrArg EVM.Frame.stack cpu)
  let q := ServicePeerQuote.ready p gas peer to
  have guard : PeerCall.Guard (image q) q.cpu.pc reject := atSite.img.symm ▸ h.peer.guard
  have qctx : Site code token q := by
    refine ⟨atSite.img,atSite.slot,atSite.balance,atSite.rw,?_,atSite.busy,atSite.direct⟩
    have small := atSite.size
    simp only [q,ServicePeerQuote.ready,next,Peer.quoteLength,List.length_append,List.length_drop]
    omega
  apply Market.Exact.adv path
  exact StaticWord.checked site guard j _
    fun b n ans => h.fromPeer qctx rfl ans j k (fun a x => follow a x n)

end FormalEVM.IR.Auto.ServiceRoutePrice
