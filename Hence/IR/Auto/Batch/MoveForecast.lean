import Hence.IR.Auto.Batch.Forecast
import Hence.IR.Auto.Batch.JournalMoves

/-! Predict a client call directly from the DSL flow. Neither a fixed schedule
nor a successful peer execution is an input. A model miss (none) is distinct
from a predicted parent revert (some ... denied). -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {Scope σ : Type} {peer : ReadPeer Scope} {mix : Mixed peer}

/-- A deterministic model for the additional leaf, e.g. a share token.
Every admitted leaf response must agree with the model's result. -/
structure Oracle (peer : ReadPeer Scope) where
  valid : DSL.State → Prop
  step : ∀ (owner : World.Address) (s : DSL.State) (req : Request), valid s →
    Option {a : Leaf.Result // valid a.2 ∧ ∀ x : Leaf.Result, peer.profile.spec.admits req.method.name
      {sender:=owner.val,args:=req.args,read:=s,static:=req.method.view} [] x.1 x.2 → x = a}

structure Domain (mix : Mixed peer) where
  listed : ∀ t, Decidable (mix.peers t)
  keys : ∀ t k, Decidable (mix.keys t k)
  apart : ∀ t k, mix.keys t k → Token.Apart (mix.keys t) k

structure Snapshot (mix : Mixed peer) (oracle : Oracle peer) where
  book : Books
  ledger : DSL.State
  live : ∀ t, mix.peers t → DSL.Examples.Token.Reachable (book t)
  valid : oracle.valid ledger

variable {oracle : Oracle peer} {owner t : World.Address} {multi : Bool}
  {start : Snapshot mix oracle} {req : Request}

/-- Only the outcome and the existence of a priced path are certified here.
The returned snapshot is for simulation, not a replacement for the next
journal prefix's representation proof. -/
structure Prediction (multi : Bool) (owner : World.Address) (start : Snapshot mix oracle)
    (prog : Flow (Result σ)) where
  out : Disposition σ
  calls : List Request
  closing : Snapshot mix oracle
  proof : if multi then mix.Predict owner out start.book start.ledger prog (calls.map (·.method))
          else PredictedMoves mix.peers mix.keys owner out start.book prog (calls.map (·.method))

private def require (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def Snapshot.pay (s : Snapshot mix oracle) (owner t : World.Address)
    (mem : mix.peers t) (a : Forecast.Send req) : Snapshot mix oracle :=
  let reach := s.live t mem
  {s with book := put s.book t (a.call.after (s.book t) owner.val false)
          live := fun x hx => by
            unfold put
            split
            · exact .call reach ((a.call.exact_iff (isStatic:=false)
                reach.valid.1 reach.valid.2 owner.isLt).mpr ⟨rfl,rfl⟩)
            · exact s.live x hx}

private theorem addressed (dom : Domain mix) (addr : req.target = t.val) (mem : mix.peers t)
    (write : req.method.view = false) (a : Forecast.Send req)
    (use : ∀ k ∈ touched owner req, mix.keys t k) :
    Addressed mix.peers mix.keys owner req t a.method :=
  ⟨addr,mem,a.moves,a.tag,fun _ _ args caller =>
    coversTouched a.tag write args caller fun k h => ⟨use k h,dom.apart t k (use k h)⟩⟩

private theorem enabled (a : Forecast.Send req) (mem : mix.peers t)
    (loc : Addressed mix.peers mix.keys owner req t a.method)
    (out : (a.call.output (start.book t) owner.val false).result = .success 1) :
    Planned mix.peers mix.keys owner start.book req t a.method
      (a.call.after (start.book t) owner.val false) := by
  have ok := start.live t mem
  refine ⟨loc,(a.call.output (start.book t) owner.val false).trace,?_⟩
  rw [← out, ← a.args, ← a.name]
  exact (a.call.exact_iff (isStatic:=false) ok.valid.1 ok.valid.2 owner.isLt).mpr ⟨rfl,rfl⟩

private theorem refused (a : Forecast.Send req) (mem : mix.peers t)
    (out : (a.call.output (start.book t) owner.val false).result ≠ .success 1) :
    ¬ Eligible a.method owner req.args (start.book t) := by
  have ok := start.live t mem
  rintro ⟨_,_,admit⟩
  rw [← a.args, ← a.name] at admit
  exact out (congrArg DSL.Outcome.result
    ((a.call.exact_iff ok.valid.1 ok.valid.2 owner.isLt).mp admit).1.symm)

def predict (dom : Domain mix) (multi : Bool) (owner : World.Address)
    (s : Snapshot mix oracle) (prog : Flow (Result σ)) :
    Option (Prediction multi owner s prog) :=
  match prog with
  | .done r => some ⟨.done r,[],s,by split <;> constructor⟩
  | .fail => some ⟨.denied [],[],s,by split <;> constructor⟩
  | .reason msg => some ⟨.denied msg.encode,[],s,by split <;> constructor⟩
  | .call req k => do
    guard (req.method.accepts req.args)
    if addr : req.target = mix.asset.val then
      let ⟨mixed⟩ ← require (multi = true)
      let ⟨called⟩ ← require (req.method ∈ peer.headers)
      let ⟨ans,valid,agree⟩ ← oracle.step owner s.ledger req s.valid
      match val : ans.1.result with
      | .failure _ =>
        return ⟨.denied [],[req],s,by
          rw [ite_eq_left mixed]
          refine .leafBlocked addr called ?_
          intro x ok n
          rw [agree x ok,val]
          nofun⟩
      | .success n =>
        if isView : req.method.view = true then
          let tail ← predict dom multi owner s (k (.returned [n]))
          return ⟨tail.out,req::tail.calls,tail.closing,by
            rw [ite_eq_left mixed]
            refine .leafQuery addr isView called ?_ ((ite_eq_left mixed).mp tail.proof)
            intro x ok
            rw [agree x (by simpa only [isView] using ok),val]⟩
        else
          let ⟨ack⟩ ← require (n = 1)
          let tail ← predict dom multi owner {s with ledger:=ans.2, valid}
            (k (.returned [1]))
          return ⟨tail.out,req::tail.calls,if tail.out.success then tail.closing else s,by
            rw [ite_eq_left mixed]
            have mutable : req.method.view = false := by simpa using isView
            refine .leafMove addr mutable called ?_ ((ite_eq_left mixed).mp tail.proof)
            intro x ok
            rw [agree x (by simpa only [mutable] using ok),val,ack]
            exact ⟨rfl,rfl⟩⟩
    else
      let ⟨bound⟩ ← require (req.target < 2^160)
      let t : World.Address := ⟨req.target,bound⟩
      let _ := dom.listed t
      let _ := dom.keys t
      let ⟨mem⟩ ← require (mix.peers t)
      if isView : req.method.view = true then
        let ⟨supported⟩ ← require (TokenPeer.supports [req.method] = true)
        let ⟨use⟩ ← require (∀ k ∈ readCells req, mix.keys t k)
        match read : readValue req (s.book t) with
        | none => none
        | some n =>
          let tail ← predict dom multi owner s (k (.returned [n]))
          return ⟨tail.out,req::tail.calls,tail.closing,by
            have next := tail.proof
            split at next <;> simp only [*, ↓reduceIte] <;>
              exact .query rfl mem isView supported use read next⟩
      else
        let ⟨use⟩ ← require (∀ k ∈ touched owner req, mix.keys t k)
        let a ← Forecast.parseSend req
        have loc := addressed dom (req:=req) rfl mem (by simpa using isView) a use
        if out : (a.call.output (s.book t) owner.val false).result = .success 1 then
          let tail ← predict dom multi owner (s.pay owner t mem a) (k (.returned [1]))
          return ⟨tail.out,req::tail.calls,if tail.out.success then tail.closing else s,by
            have next := tail.proof
            split at next <;> simp only [*, ↓reduceIte] <;>
              exact .send (enabled a mem loc out) next⟩
        else
          return ⟨.denied [],[req],s,by split <;> exact .blocked loc (refused a mem out)⟩
termination_by structural prog

open JournalReplay.Participants

def request (dom : Domain mix) (multi : Bool) (s : Snapshot mix oracle) (k : State)
    (a : σ) (d : Endpoint σ) (i : ServiceReplay.Request) :=
  predict dom multi i.frame.owner s (Remote.program d a (i.credit k) i.frame)

/-- A successful forecast discharges the entire logical path premise of
a funded journal request. The remaining checks are on its envelope. -/
theorem certified {encode : σ → List Nat} {k : State} {a : σ} {d : Endpoint σ} {b : MoveEstimate}
    (dom : Domain mix) (s : Snapshot mix oracle)
    (ok : Moves.Next encode multi mix owner s.book s.ledger k a d b) :
    NextResolved encode owner k d (fun _ => b.frame) fun i r =>
      (request dom multi s k a d i).map Prediction.out = some r := by
  intro i r direct opened paid mutable hit full gas h
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ok i p.out direct opened paid mutable hit full gas ⟨_,p.proof⟩

end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
