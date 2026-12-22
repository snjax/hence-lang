import Hence.Registry.Certified
import Hence.Market.Boot
import Hence.Token.Deployment
import Hence.EVM.CreateAddress
import Hence.Proof.Activate

/-! Five separate creation transactions, with exact gas and empty access
lists. The outer envelope supplies the EOA, its starting nonce and funds.
Publication retains code and storage and starts a fresh transaction journal. -/
namespace Hence.Registry
open World World.Execution Proof.Account
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev Chain := Calls.Ledger Accounts

def Config.sites (c : Config) (reg : Address) : List Address :=
  [c.tokenA,c.tokenB,c.poolA,c.poolB,reg]

def Located (c : Config) (reg sender : Address) (n : Nat) : Prop :=
  n + 5 ≤ 2^64 - 1 ∧ (c.sites reg).Nodup ∧
  sender ∉ c.sites reg ∧ sender.val ≠ 0 ∧ 10 < reg.val ∧ c.Valid ∧
  (List.range 5).map (fun i => EVM.Create.address sender (n+i)) = c.sites reg

def issued (sender target : Address) :=
  Token.Creation.installed sender.val target.val {}

def activated (c : Config) (reg sender : Address) (l : Chain) : State :=
  let u := publish l c.tokenA Token.code (issued sender c.tokenA)
  let v := publish u.ledger c.tokenB Token.code (issued sender c.tokenB)
  let x := publish v.ledger c.poolA Market.code {}
  let y := publish x.ledger c.poolB Market.code {}
  publish y.ledger reg c.runtime {}

def Flight (l : Chain) (sender target : Address) (init image : Bytes)
    (gas : Nat) (post : EVM.Storage.State) (j : State) : Prop :=
  EVM.Deployment.run init sender.val target.val 0 gas [] = .created image post gas ∧
  launch init l sender target gas [] = some j

def Flights (c : Config) (reg sender : Address) (l : Chain) (j : State) : Prop :=
  ∃ u v x y,
    Flight l sender c.tokenA Token.init Token.code 231713 (issued sender c.tokenA) u ∧
    Flight u.ledger sender c.tokenB Token.init Token.code 231713 (issued sender c.tokenB) v ∧
    Flight v.ledger sender c.poolA Market.init Market.code Market.creationGas {} x ∧
    Flight x.ledger sender c.poolB Market.init Market.code Market.creationGas {} y ∧
    Flight y.ledger sender reg c.creation c.runtime c.total {} j

variable {c : Config} {reg sender target : Address} {n : Nat} {l : Chain}

private theorem takeoff {init rt : Bytes} {post : EVM.Storage.State} {gas : Nat}
    (free : vacant l target)
    (receipt : EVM.Deployment.run init sender.val target.val 0 gas [] = .created rt post gas) :
    Flight l sender target init rt gas post (publish l target rt post) := by
  exact ⟨receipt,by rw [launch,ite_eq_left free,receipt]⟩

theorem launchAll (loc : Located c reg sender n) (free : ∀ a ∈ c.sites reg, vacant l a) :
    Flights c reg sender l (activated c reg sender l) := by
  have coin (a : Address) :
      EVM.Deployment.run Token.init sender.val a.val 0 231713 [] =
        .created Token.code (issued sender a) 231713 := by
    rw [Token.Creation.cold _ _ _ loc.2.2.2.1]
    rfl
  have pool (a : Address) :
      EVM.Deployment.run Market.init sender.val a.val 0 Market.creationGas [] =
        .created Market.code {} Market.creationGas :=
    (Market.deploy _ _ [] _ (by decide) (fun _ _ => False)).1
  have last : EVM.Deployment.run c.creation sender.val reg.val 0 c.total [] =
      .created c.runtime {} c.total := by
    rw [(deployment c).receipt,ite_eq_left rfl,EVM.Deployment.install]
    have base : EVM.Deployment.base c.creation ≤ c.total := by unfold Config.total; omega
    rw [show EVM.Deployment.accessFee [] = 0 from rfl,Nat.add_zero,Nat.add_zero,ite_eq_right (Nat.not_lt_of_ge base),
      ite_eq_right (Nat.lt_irrefl _)]
    rfl
  have apart := loc.2.1
  simp only [Config.sites,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at apart
  obtain ⟨⟨ab,ax,ay,ar⟩,⟨bx,by',br⟩,⟨xy,xr⟩,yr,_⟩ := apart
  let u := publish l c.tokenA Token.code (issued sender c.tokenA)
  let v := publish u.ledger c.tokenB Token.code (issued sender c.tokenB)
  let x := publish v.ledger c.poolA Market.code {}
  let y := publish x.ledger c.poolB Market.code {}
  refine ⟨u,v,x,y,takeoff (free _ (by simp [Config.sites])) (coin _), takeoff ?_ (coin _),
    takeoff ?_ (pool _),takeoff ?_ (pool _),takeoff ?_ last⟩
  · simpa [vacant,u,publish,Ne.symm ab] using free c.tokenB (by simp [Config.sites])
  · simpa [vacant,v,u,publish,Ne.symm ax,Ne.symm bx] using free c.poolA (by simp [Config.sites])
  · simpa [vacant,x,v,u,publish,Ne.symm ay,Ne.symm by',Ne.symm xy] using
      free c.poolB (by simp [Config.sites])
  · simpa [vacant,y,x,v,u,publish,Ne.symm ar,Ne.symm br,Ne.symm xr,Ne.symm yr] using
      free reg (by simp [Config.sites])

structure Installed (c : Config) (reg : Address) (j : State) : Prop where
  tokenA : j.ledger.code c.tokenA = Token.code
  tokenB : j.ledger.code c.tokenB = Token.code
  poolA : j.ledger.code c.poolA = Market.code
  poolB : j.ledger.code c.poolB = Market.code
  registry : j.ledger.code reg = c.runtime

structure Initial (c : Config) (reg sender : Address) (l : Chain) (j : State) : Prop extends
    Installed c reg j where
  genesisA : j.ledger.state.current c.tokenA = (issued sender c.tokenA).current
  genesisB : j.ledger.state.current c.tokenB = (issued sender c.tokenB).current
  freshA : j.ledger.state.current c.poolA = fun _ => 0
  freshB : j.ledger.state.current c.poolB = fun _ => 0
  immutable : j.ledger.state.current reg = fun _ => 0
  fresh : j.ledger.state.original = j.ledger.state.current
  events : j.ledger.state.logs = []
  balances : j.ledger.balance = l.balance
  outside : ∀ a, a ∉ c.sites reg → j.ledger.code a = l.code a ∧
    j.ledger.nonce a = l.nonce a ∧ j.ledger.state.current a = l.state.current a

theorem initial (loc : Located c reg sender n) (l : Chain) :
    Initial c reg sender l (activated c reg sender l) := by
  have apart := loc.2.1
  simp only [Config.sites,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at apart
  obtain ⟨⟨ab,ax,ay,ar⟩,⟨bx,by',br⟩,⟨xy,xr⟩,yr,_⟩ := apart
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals simp [activated, publish,Config.sites,ab,ax,ay,ar,bx,by',br,xy,xr,yr]
  all_goals intros; simp_all

end Hence.Registry
