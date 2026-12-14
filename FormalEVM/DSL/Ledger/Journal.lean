import FormalEVM.DSL.Ledger.Effect

/- Observable accounting, independently of the implementation. Count both
   legs of a transfer to self. Two credits may have the same destination. -/
namespace FormalEVM.DSL.Ledger.Journal
open LP

def sentBy (who : Nat) : Effect → Nat
  | .log "Transfer" [a,_,n] => if who = a then n else 0
  | _ => 0

def receivedBy (who : Nat) : Effect → Nat
  | .log "Transfer" [_,b,n] => if who = b then n else 0
  | _ => 0

def Standard : Effect → Prop
  | .log "Transfer" [_,_,n] | .log "Approval" [_,_,n] => n < 2^256
  | _ => False

structure Explains (s : State) (events : List Effect) (t : State) : Prop where
  supply : LP.supply t = LP.supply s
  standard : ∀ e ∈ events, Standard e
  balance : ∀ a, LP.balance t a + (events.map (sentBy a)).sum =
    LP.balance s a + (events.map (receivedBy a)).sum

variable {s t u : State} {events rest : List Effect} {a b n caller cut : Nat}

theorem empty (s : State) : Explains s [] s :=
  ⟨rfl, by simp, by simp⟩

theorem Explains.append (x : Explains s events t) (y : Explains t rest u) :
    Explains s (events ++ rest) u := by
  refine ⟨y.supply.trans x.supply,?_,?_⟩
  · intro e h
    exact (List.mem_append.mp h).elim (x.standard e) (y.standard e)
  · intro who
    have p := x.balance who
    have q := y.balance who
    rw [List.map_append,List.map_append,List.sum_append,List.sum_append]
    omega

private theorem single (funded : n ≤ balance s a) (fits : n < 2^256) :
    Explains s (sent a b n).trace (transfer s a b n) := by
  refine ⟨supply_transfer ..,by simpa [sent,Standard],?_⟩
  intro who
  simp [sent,sentBy,receivedBy,transfer,move,credit,replace,balance] at *
  by_cases src : a = who <;> by_cases dst : b = who <;>
    simp [src,dst,eq_comm] at * <;> omega

private theorem parts (funded : n ≤ balance s caller) (fits : n < 2^256) (small : cut ≤ n) :
    Explains s (Distribute.success caller a b n cut).trace
      (Distribute.settled s caller a b n cut) := by
  refine ⟨Distribute.supply_settled,?_,?_⟩
  · simp [Distribute.success,Standard]; omega
  intro who
  simp [Distribute.success,sentBy,receivedBy,Distribute.settled,Distribute.give,credit,
    Distribute.debit,replace,balance] at *
  by_cases src : caller = who <;> by_cases one : a = who <;> by_cases two : b = who <;>
    simp [src,one,two,eq_comm] at * <;> omega

theorem effect (op : Op) (s : State) (caller x y z : Nat) (static : Bool) {g : Nat}
    (safe : op.fits g = true) (second : y < 2^256) (third : z < 2^256) :
    let result := op.effect s caller x y z static
    Explains s result.1.trace result.2 := by
  cases op <;> try exact empty s
  case send =>
    simp only [Op.effect,sendResult]
    split
    · exact empty s
    split
    · exact empty s
    exact single (by omega) second
  case spend =>
    simp only [Op.effect,spendResult]
    split
    · exact empty s
    split
    · exact empty s
    split
    · exact empty s
    have h := single (s := s) (a := x) (b := y) (by omega) third
    exact ⟨by simp [spend],h.standard,fun a => by simpa [spend] using h.balance a⟩
  case approve =>
    simp only [Op.effect,approveResult]
    split
    · exact empty s
    exact ⟨supply_approve ..,by simpa [Standard],by simp [sentBy,receivedBy]⟩
  case split f =>
    simp only [Op.effect,Distribute.effect]
    split
    · exact empty s
    split
    · exact empty s
    exact parts (by omega) third (Portion.bound safe _)

theorem explains {d : Scheme} {m : Entry} {x y z : Nat} {static : Bool} {out : Outcome}
    (ok : d.check = true) (mem : m ∈ d.rows) (v : LP.Valid s) (fixed : d.Fixed s)
    (who : caller < 2^160) (clean : m.op.Clean x y) (second : y < 2^256) (third : z < 2^256)
    (step : d.contract.admits m.name
      {sender := caller,args := m.op.arguments x y z,read := s,static} [] out t) :
    Explains s out.trace t := by
  have eq := (admits_iff ok mem v fixed who clean second third).mp step
  change Explains s (out,t).1.trace (out,t).2
  rw [eq]
  split
  · exact effect _ _ _ _ _ _ _ (((Scheme.checked ok).2.2 m mem).1) second third
  exact empty s

end FormalEVM.DSL.Ledger.Journal
