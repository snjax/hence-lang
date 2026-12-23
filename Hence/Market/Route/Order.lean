import Hence.Market.Layout
import Hence.DSL.Exchange.Route.Guard
import Hence.Market.Peer
import Hence.World.ReadPath
import Hence.World.GatedStorage

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange (Exact)
open DSL.Exchange.Full.Route (Order)
open Peer (word)

/-- The token routes obtain a peer from the factory. Swap sends the
    output to the current caller and Transfer takes a separate address. -/
structure Kind where
  market : DSL.Exchange.Full.Route.Market
  exact : Exact
  transfer : Bool
  deriving DecidableEq

def offset : Exact → Nat
  | .input => 0
  | .output => Layout.routeOutput - Layout.routeInput

def Kind.pc (k : Kind) :=
  (match k.transfer,k.market with
   | false,.token => Layout.tokenToTokenSwapInput
   | false,.exchange => Layout.tokenToExchangeSwapInput
   | true,.token => Layout.tokenToTokenTransferInput
   | true,.exchange => Layout.tokenToExchangeTransferInput) + offset k.exact

def Kind.lock (k : Kind) :=
  (match k.transfer,k.market with
   | false,.token => Layout.acquire_tokenToTokenSwapInput
   | false,.exchange => Layout.acquire_tokenToExchangeSwapInput
   | true,.token => Layout.acquire_tokenToTokenTransferInput
   | true,.exchange => Layout.acquire_tokenToExchangeTransferInput) + offset k.exact

def start (e : Exact) := Layout.routeInput + offset e

def Kind.order (k : Kind) (i : EVM.Input) : Order :=
  ⟨k.market,k.exact,word i 4,word i 36,word i 68,word i 100,
    if k.transfer then some (word i 132) else none,
    (if k.transfer then word i 164 else word i 132)⟩

def Kind.size (k : Kind) := if k.transfer then 196 else 164

def Kind.Clean (k : Kind) (i : EVM.Input) : Prop :=
  k.size ≤ i.data.length ∧ (k.order i).Valid

def ambient (d : Snapshot) : DSL.Ambient := ⟨d.owner,d.balance,d.time,d.input.value⟩

def Kind.Ready (k : Kind) (d : Snapshot) : Prop :=
  k.Clean d.input ∧ (k.order d.input).active (ambient d) = true

def Kind.hit (k : Kind) (d : Snapshot) : EVM.Frame :=
  ⟨k.lock,if k.transfer then [word d.input 164,word d.input 132]
    else [word d.input 132,d.caller],[]⟩

theorem Kind.hit_room (k : Kind) (d : Snapshot) : (k.hit d).stack.length ≤ 1022 := by
  unfold hit
  split <;> simp

theorem plain {d : Snapshot} {a b : EVM.Frame} {g : Nat}
    (h : ∀ (e : EVM.Storage.Env) s, e.caller = d.caller → EVM.Storage.Plain code d.input e a s g b s) :
    ReadPath code d a g b := by
  intro p img snap cpu
  subst d
  have path := h (context p.journal p.env) (project p.journal p.env.owner) rfl
  rw [← img,← cpu] at path
  simpa only [applyStorage,next,patch_project] using Gate.Linear.storage (p:=p) path

theorem clean_address (n : Nat) : n >>> 160 = 0 ↔ n < 2^160 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]

theorem word_fits (i : EVM.Input) (n : Nat) : word i n < 2^256 := EVM.read_lt 32 _

theorem Kind.valid (k : Kind) (i : EVM.Input) :
    (k.order i).Valid ↔ word i 132 < 2^160 ∧ (k.transfer = true → word i 164 < 2^160) := by
  obtain ⟨m,e,tr⟩ := k
  cases tr
  · constructor
    · intro v
      exact ⟨v.address,by simp⟩
    · rintro ⟨ok,_⟩
      exact ⟨word_fits i 4,word_fits i 36,word_fits i 68,word_fits i 100,by simp [order],ok⟩
  · constructor
    · intro v
      exact ⟨v.recipient _ (show word i 132 ∈ some (word i 132) from rfl),fun _ => v.address⟩
    · rintro ⟨ok,b⟩
      exact ⟨word_fits i 4,word_fits i 36,word_fits i 68,word_fits i 100,
        by simpa [order] using ok,b rfl⟩

theorem Kind.ready (k : Kind) (d : Snapshot) :
    k.Ready d ↔ (k.size ≤ d.input.data.length ∧ d.input.value = 0) ∧
      word d.input 132 < 2^160 ∧
      (k.transfer = true → k.market = .exchange → d.owner ≠ word d.input 132) ∧
      (k.transfer = true → word d.input 164 < 2^160) := by
  simp only [Ready,Clean,valid,Order.active,ambient]
  obtain ⟨m,e,tr⟩ := k
  cases m <;> cases tr <;> simp [order] <;> grind

end Hence.Market.Route
