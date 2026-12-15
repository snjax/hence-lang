import FormalEVM.IR.ServiceRoute
import FormalEVM.Market.Liquidity.Replay
import FormalEVM.IR.Auto.ServiceDecoder
import FormalEVM.Exchange.State
import FormalEVM.World.GatedStorage
import FormalEVM.IR.WordReturn

/-! End-to-end replay of the inherited local getters of a service. The program
    supplies all byte offsets. The executable source check ties the getter
    semantics to the actual parsed base, even for a different service surface. -/
namespace FormalEVM.Market.GetterReplay
open EVM IR IR.Auto.ServiceReplay

def methods : List Exchange.Method :=
  [.totalSupply, .balanceOf, .allowance, .factoryAddress, .tokenAddress, .name, .symbol, .decimals]

def source (methods : List Exchange.Method) (raw : List Nat) : Bool :=
  match DSL.Service.parse raw DSL.Exchange.Full.imports with
  | .error _ => false
  | .ok p => decide (p.base = DSL.Exchange.program) &&
      methods.all fun m => decide (Exchange.method m ∈ p.base.contract.methods)

def entry (c : Bytes) (q : Bucket.Plan) (ts : Targets) (m : Exchange.Method) (r : Decoder) : Bool :=
  let d := Exchange.method m
  let pc := (arm ts (ServiceRoute.endpoint d)).pc
  let n := StaticABI.size d
  decide (r.name = d.name ∧ r.types = d.inputs ∧ r.start = Bucket.body pc n ∧ r.excludeSelf = none) &&
    Bucket.gate c pc n (GatedBucket.rejectPC q)

/-- Strengthen the decoder's existential continuation stack for the getter. -/
def Prefix (m : Exchange.Method) (r : Decoder) (c : Bytes) :=
  ∀ (i : Input) (e : Storage.Env) (st : Storage.State), Exchange.Decodes m i →
    ∃ gas, gas ≤ 60 ∧ Storage.Plain c i e ⟨r.start,[],[]⟩ st gas ⟨r.finish,Exchange.stack m i,[]⟩ st

def Answer (i : Input) (e : Storage.Env) (s : DSL.State) (m : Exchange.Method) (x : Nat) :=
  ∀ o t, Exchange.admits s e i m o t ↔ o = ⟨.success x,[]⟩ ∧ t = s

def Body (m : Exchange.Method) (r : Decoder) (c : Bytes) :=
  ∀ (i : Input) (e : Storage.Env) (st : Storage.State) (live : LP.Scope) (s : DSL.State)
    {origin : Frame} {cap : Nat}, Exchange.Decodes m i → e.caller < 2^160 →
    Exchange.Uses live e i m → Exchange.Represents live st s → DSL.Exchange.Valid s →
    ReachedFrom origin c i e st cap ⟨r.finish,Exchange.stack m i,[]⟩ st →
    ∃ x, Answer i e s m x ∧
      FinishedFrom origin c i e st (cap+2400) false (write 32 x) (Exchange.commit st e i m)

structure Certificate (raw : List Nat) (c : Bytes) (q : Bucket.Plan) (ts : Targets)
    (receiver : Nat) (hs : List Header) (rs : List Decoder) : Prop where
  decoding : Decoding raw DSL.Exchange.Full.imports c q ts receiver hs rs
  parsed : source methods raw = true
  paths : ∀ m ∈ methods, ∃ r ∈ rs, entry c q ts m r = true ∧ Prefix m r c ∧ Body m r c

theorem mask (x t : Nat) (fits : x < modulus) :
    x * flag (flag (t = 0) = 0) % modulus = if t = 0 then 0 else x := by
  by_cases z : t = 0 <;> simp [flag,z,Nat.mod_eq_of_lt fits]

/-- Common route for any inherited method with this decoder shape. -/
theorem arrive {raw c q ts receiver hs rs ms m r i}
    (decoding : Decoding raw DSL.Exchange.Full.imports c q ts receiver hs rs)
    (parsed : source ms raw = true) (member : m ∈ ms) (h : entry c q ts m r = true)
    (pre : Prefix m r c) (e : Storage.Env) (st : Storage.State) (ok : Exchange.Decodes m i) :
    ReachedFrom ⟨5,[],[]⟩ c i e st
      (GatedBucket.cost q i + Bucket.gateCost (StaticABI.size (Exchange.method m))+60)
      ⟨r.finish,Exchange.stack m i,[]⟩ st := by
  unfold source at parsed
  split at parsed
  · contradiction
  rename_i p hp
  have tr : DSL.Service.Translation raw DSL.Exchange.Full.imports p := ⟨by rw [hp]; rfl⟩
  have inherited : Exchange.method m ∈ p.base.contract.methods :=
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp parsed).2 _ member)
  have router := (decoding.admission.router.endpoint tr (ServiceRoute.inherited inherited) _ ok.1).2
  simp only [entry,Bool.and_eq_true,decide_eq_true_eq] at h
  have head := Bucket.guarded (tag := ServiceRoute.tag (ServiceRoute.endpoint (Exchange.method m)))
    h.2 (GatedBucket.deny decoding.admission.router.checked) (Nat.le_trans (Nat.le_add_right 4 _) ok.2.1.2)
  rw [ite_eq_left ok.2.1,←h.1.2.2.1] at head
  have reach := ReachedFrom.start (e := e) (s := st)
    (Storage.Path.ofPure (router.trans head)) (Nat.le_refl _)
  obtain ⟨_,le,path⟩ := pre _ e st ok
  exact reach.trans path le

open World.Execution in
theorem Certificate.run {raw c q ts receiver hs rs}
    (a : Certificate raw c q ts receiver hs rs) {m : Exchange.Method} (member : m ∈ methods)
    {j : World.Execution.State} {f : World.Frame}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (ok : Exchange.Decodes m (World.Pure.input f))
    {live : LP.Scope} {s : DSL.State} (rep : Exchange.Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (uses : Exchange.Uses live (context j f) (World.Pure.input f) m) :
    ∃ x, Answer (World.Pure.input f) (context j f) s m x ∧
      Gate.Tariff j f (115+(GatedBucket.cost q (World.Pure.input f) +
        Bucket.gateCost (StaticABI.size (Exchange.method m))+60+2400))
        false (write 32 x) (Exchange.commit (project j f.owner) (context j f) (World.Pure.input f) m) := by
  obtain ⟨r,_,h,pre,body⟩ := a.paths m member
  have reached := arrive a.decoding a.parsed member h pre (context j f) (project j f.owner) ok
  obtain ⟨x,spec,finished⟩ := body _ _ _ _ _ ok f.sender.isLt uses rep valid reached
  exact ⟨x,spec,(GatedBucket.installed a.decoding.admission.router.checked).tariff img native free finished⟩

end FormalEVM.Market.GetterReplay
