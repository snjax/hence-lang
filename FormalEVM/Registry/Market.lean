import FormalEVM.Registry.Certified
import FormalEVM.Market.Exact.Registry

/-! Closed evaluation of the registry STATICCALL inside Market.find.
The caller still observes both the transfer of control and all gas limits. -/
namespace FormalEVM.Registry
open World World.Execution Exchange Market
set_option maxRecDepth 32000
set_option maxHeartbeats 850000

def lookupReply (c : Config) (p : Process) (target asset : Address) : Outcome :=
  if StaticRead.grant p target < 130 then ⟨StaticRead.entry p target,.exception,0,[]⟩
  else ⟨StaticRead.entry p target,.returned (EVM.write 32 (c.lookup asset.val).val),
    StaticRead.grant p target - 130,[]⟩

variable {c : Config} {p : Process} {target : Address}

theorem lookupCall (valid : c.Valid) (installed : p.journal.ledger.code target = c.runtime)
    (ordinary : Calls.precompile target = false) (asset : Address) :
    run (StaticRead.entry p target) (StaticRead.child p target (Factory.query asset)) =
      some (lookupReply c p target asset) :=
  getExchange (j:=StaticRead.entry p target) (f:=StaticRead.child p target (Factory.query asset))
    valid installed ordinary asset rfl rfl

theorem decodeAddress (a : Address) :
    Wire.decode .address (.returned (EVM.write 32 a.val)) = .value a.val := by
  simpa [Wire.pack] using Wire.decode_word (t:=.address) (n:=a.val) (by decide)
    (decide_eq_true a.isLt) []

def resume (c : Config) (j : State) (p : Process) (target asset : Address) (ret : Nat)
    (xs : List Nat) (k : Process → Nat → Option Outcome) : Option Outcome :=
  let q := Find.ready p asset ret xs
  Exact.low j p (Find.fee p) <|
    if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
    else if q.journal.depth+1 > 1024 then
      Gate.rejected j (StaticRead.declined q target (ret::xs)) 32
    else
      let a := lookupReply c q target asset
      let fin := StaticRead.finish q target (Factory.query asset) (ret::xs) a
      if StaticRead.grant q target < 130 then Gate.rejected j fin (StaticRead.addressCost .exception)
      else Exact.low j fin 65 (k (Exact.afterFind p target asset ret xs a
        (c.lookup asset.val).val) (c.lookup asset.val).val)

theorem replace (valid : c.Valid) (installed : p.journal.ledger.code target = c.runtime)
    (ordinary : Calls.precompile target = false) (j : State) (asset : Address) (ret : Nat)
    (xs : List Nat) (k : Process → Nat → Option Outcome) :
    Exact.registry j p target asset ret xs k = resume c j p target asset ret xs k := by
  unfold Exact.registry resume
  dsimp only
  apply congrArg (Exact.low j p (Find.fee p))
  split
  · rfl
  split
  · rfl
  rw [lookupCall (p:=Find.ready p asset ret xs) valid (by exact installed) ordinary,
    Option.bind_some]
  by_cases h : StaticRead.grant (Find.ready p asset ret xs) target < 130
  · rw [ite_eq_left h]
    have ex : (lookupReply c (Find.ready p asset ret xs) target asset).exit = .exception := by
      rw [lookupReply,ite_eq_left h]
    rw [ex]
    rfl
  · rw [ite_eq_right h]
    have ex : (lookupReply c (Find.ready p asset ret xs) target asset).exit =
        .returned (EVM.write 32 (c.lookup asset.val).val) := by
      rw [lookupReply,ite_eq_right h]
    rw [ex,decodeAddress]

end FormalEVM.Registry
