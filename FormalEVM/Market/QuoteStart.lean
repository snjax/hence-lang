import FormalEVM.Market.Layout
import FormalEVM.Market.QuotePaths
import FormalEVM.Market.Decode
import FormalEVM.Market.Guards
import FormalEVM.World.GatedStorage
import FormalEVM.Exchange.Observation

namespace FormalEVM.Market.Quote
open DSL.Exchange (Direction Exact)
open Exchange (quoteMethod Decodes amount)
open Token (arg)
open IR World World.Execution
set_option maxRecDepth 64000
set_option maxHeartbeats 1600000

def landing : Direction → Exact → Nat
  | .ethToToken,.input => Layout.Quote.ethToToken_input
  | .ethToToken,.output => Layout.Quote.ethToToken_output
  | .tokenToEth,.input => Layout.Quote.tokenToEth_input
  | .tokenToEth,.output => Layout.Quote.tokenToEth_output

theorem valid (d : Direction) (e : Exact) : landing d e ∈ EVM.jumpdests code := by
  rw [destinations]; cases d <;> cases e <;> decide

def fee (i : EVM.Input) := Bucket.cost plan i + 29 + 17 + 26

theorem bound (i : EVM.Input) : fee i ≤ 212 := by
  have h : Bucket.cost plan i ≤ 74 + 22*3 := GatedBucket.cost_bound checked bounded i
  unfold fee
  omega

def initial (i : EVM.Input) (d : Direction) (e : Exact) : EVM.Frame :=
  ⟨if arg i 4 = 0 then Layout.reject else Layout.query,[arg i 4,landing d e,Layout.reply],[]⟩

variable {i : EVM.Input} {d : Direction} {e : Exact} {j : State} {f : World.Frame}

theorem path (ok : Decodes (quoteMethod d e) i) (env : EVM.Storage.Env) (s : EVM.Storage.State) :
    EVM.Storage.Plain code i env origin s (fee i) (initial i d e) s := by
  have h := guarded (tagHit ok) env s
  rw [ite_eq_left ok.2.1,show Bucket.gateCost (StaticABI.size (Exchange.method
    (quoteMethod d e))) = 29 by cases d <;> cases e <;> rfl] at h
  have jump : EVM.Storage.Plain code i env origin s (Bucket.cost plan i + 29 + 17)
      ⟨Layout.reserve,[landing d e,Layout.reply],[]⟩ s := by
    cases d <;> cases e
    · exact EVM.Storage.join h (Paths.buyInput i env s)
    · exact EVM.Storage.join h (Paths.buyOutput i env s)
    · exact EVM.Storage.join h (Paths.sellInput i env s)
    · exact EVM.Storage.join h (Paths.sellOutput i env s)
  exact EVM.Storage.join jump (Paths.amount i env s _ _)

def entry (j : State) (f : World.Frame) (d : Direction) (e : Exact) :=
  next (start j f) (115 + fee (Pure.input f)) (initial (Pure.input f) d e) j

attribute [local irreducible] fee initial Bucket.cost plan Exchange.amount
set_option maxHeartbeats 190000
theorem startPath (img : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (ok : Decodes (quoteMethod d e) (Pure.input f)) :
    Gate.Linear (start j f) (115 + fee (Pure.input f)) (entry j f d e) := by
  let p := Gate.opened (start j f)
  have gate : Gate.Check (image (start j f)) (start j f).cpu.pc reject := by
    change Gate.Check (j.ledger.code f.codeAt) 0 reject
    rw [img]; exact installed.gate
  have root := gate.opened (by exact Nat.zero_le 1022) free
  have tail : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) (fee (Pure.input f)) (initial (Pure.input f) d e)
      (project j f.owner) := by
    rw [show image p = code from img]
    exact path ok _ _
  simpa only [p,entry,Gate.opened,Gate.moved,applyStorage,next,start,patch_project,Nat.sub_sub]
    using root.trans (Gate.Linear.storage (p:=p) tail)

def route (j : State) (f : World.Frame) (n g : Nat) (q : Process) : Option Outcome :=
  if n = 0 then Gate.rejected j (start j f) (g + 5)
  else if f.gas < g then some ⟨j,.exception,0,[]⟩ else eval j q

private theorem classified {q : Process} {n g r : Nat} (native : Calls.precompile f.codeAt = false)
    (path : Gate.Linear (start j f) g q) (deny : Gate.Deny (image q) Layout.reject)
    (cpu : q.cpu = ⟨if n = 0 then Layout.reject else Layout.query,[n,r,Layout.reply],[]⟩) :
    run j f = route j f n g q := by
  unfold route
  rw [run,native,ite_eq_right (by decide : ¬ false = true)]
  split
  next zero =>
    rw [ite_eq_left zero] at cpu
    exact deny.linear path cpu (by simp) j
  split
  · exact path.low (by assumption) j
  next enough => exact path.paid (Nat.le_of_not_lt enough) j

theorem cpuEq (j : State) (f : World.Frame) (d : Direction) (e : Exact) :
    (entry j f d e).cpu =
      ⟨if amount f = 0 then Layout.reject else Layout.query,[amount f,landing d e,Layout.reply],[]⟩ := by
  unfold entry next initial amount
  rfl

private theorem nextImage (j : State) (f : World.Frame) (g : Nat) (b : EVM.Frame) :
    image (next (start j f) g b j) = j.ledger.code f.codeAt := rfl

theorem entryImage (j : State) (f : World.Frame) (d : Direction) (e : Exact) :
    image (entry j f d e) = j.ledger.code f.codeAt := by
  unfold entry
  exact nextImage j f _ _

private theorem stage {p : Process} (h : image p = code) : Gate.Deny (image p) Layout.reject :=
  h.symm ▸ Guards.deny

attribute [local irreducible] route entry image Pure.input quoteMethod
theorem beginFrame (native : Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) (free : j.ledger.state.transient f.owner 0 = 0)
    (ok : Decodes (quoteMethod d e) (Pure.input f)) :
    run j f = route j f (amount f) (115 + fee (Pure.input f)) (entry j f d e) := by
  exact classified (j:=j) (f:=f) (q:=entry j f d e) (g:=115 + fee (Pure.input f)) (n:=amount f)
    (r:=landing d e) native (startPath img free ok) (stage ((entryImage j f d e).trans img)) (cpuEq j f d e)

end FormalEVM.Market.Quote
