import FormalEVM.IR.Auto.ServiceRevert
import FormalEVM.IR.Auto.ServiceVisit
import FormalEVM.IR.Auto.ServiceQuotedRead

/-! Invert a pricing block at a recorded REVERT. A denial receipt is
    extracted from the real child or, if every check passed, the settlement
    continuation is shown to have been reached with those operands. -/
namespace FormalEVM.IR.Auto.ServiceFirstRead
open World World.Execution Market
open DSL.Exchange (Exact price)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

variable {l : Layout} {p q : Process} {token peer to : Address} {e : Exact}
  {j : State} {o : Outcome} {bs : EVM.Bytes} {g : Limits} {fee : Fee}
  {reject exit n balance head ret pc : Nat} {xs : List Nat}

def Passed (g : Limits) (step : ServiceRoutePrice.Continue → Option Outcome) :=
  ∃ b x n, Visits step b x n ∧ g.accepts x n = true

def block (j : State) (q : Process) (token : Address) (head ret reject exit pc : Nat)
    (xs : List Nat) (e : Exact) (n : Nat) (k : ServiceRoutePrice.Continue) :=
  Market.Exact.query j q token head ret xs fun p =>
    let r := EVM.read 32 p.cpu.memory
    if e = .output ∧ r = 0 then Gate.rejected j p 41
    else ServiceRoutePrice.priced j (if e = .input then 31 else 47) reject exit pc
      (head::xs) e n (fun b x => k b x n) p r

theorem blockReverted (cash : (snapshot q).balance = balance)
    (eq : block j q token head ret reject exit pc xs e n (g.resume fee j) = some o)
    (stop : o.exit = .reverted bs) :
    (StaticRead.fee (Query.ready q) token ≤ (Query.ready q).env.gas ∧ q.journal.depth+1 > 1024) ∨
    (∃ a, ReserveStop g q token a e balance n) ∨
    Passed g (block j q token head ret reject exit pc xs e n) := by
  have original := eq
  unfold block Market.Exact.query at eq
  dsimp only at eq
  follow_revert eq with stop
  rename_i access
  split at eq
  next deep => exact .inl ⟨Nat.le_of_not_lt access,deep⟩
  next depth =>
    follow_revert eq with stop
    rename_i a ran
    by_cases bad : denied g e balance n a.exit
    · exact .inr (.inl ⟨a,Nat.le_of_not_lt access,Nat.le_of_not_lt depth,ran,bad⟩)
    unfold denied at bad
    split at bad
    · exact (bad trivial).elim
    next r word =>
      have nonzero : ¬(e = .output ∧ r = 0) := by
        rintro ⟨rfl,rfl⟩
        exact bad trivial
      unfold refused at bad
      split at bad
      · exact (bad trivial).elim
      next x success =>
        have kept := Query.preserved ran word head ret xs
        have bal : (snapshot (Query.back q token head ret xs a)).balance = balance := by
          rw [←cash,snapshot,snapshot,kept.ledger,kept.frame]
        have step (k : ServiceRoutePrice.Continue) :
            block j q token head ret reject exit pc xs e n k =
              let p := Query.back q token head ret xs a
              let cost := ServicePriceInputs.withPrice (if e = .input then 31 else 47) reject exit e (.success x)
              Market.Exact.low j (Query.finish q token head ret xs a) 38
                (Market.Exact.low j p cost
                  (k (next p cost ⟨pc,x::head::xs,p.cpu.memory⟩ p.journal) x n)) := by
          simp only [block,Market.Exact.query,ite_eq_right access,ite_eq_right depth,ran,Option.bind_some,
            word,Option.isSome_some,↓reduceIte,kept.mload,ite_eq_right nonzero,ServiceRoutePrice.priced,bal,success]
        have unfolded := (step (g.resume fee j)).symm.trans original
        obtain ⟨fuel,second⟩ := Revert.low unfolded stop
        obtain ⟨priced,_⟩ := Revert.low second stop
        refine .inr (.inr ⟨_,x,n,fun k => (step k).trans ((ite_eq_right fuel).trans
          (ite_eq_right priced)),?_⟩)
        simpa using bad

theorem Passed.before {u v : ServiceRoutePrice.Continue → Option Outcome} (h : Passed g v)
    (link : ∀ k, u k = v k) : Passed g u := by
  obtain ⟨b,x,n,visit,paid⟩ := h
  exact ⟨b,x,n,fun k => (link k).trans (visit k),paid⟩

theorem reverted (eq : ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to e
      (g.resume fee j) = some o) (stop : o.exit = .reverted bs) :
    (∃ prior n ex b launched, Attempt g l p token peer to e prior n ex b launched) ∨
    Passed g (ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to e) := by
  cases e
  · let q := reserve l p peer to
    obtain ⟨start,h⟩ := Revert.low eq stop
    obtain ⟨gas,_⟩ := Revert.low h stop
    have link (k : ServiceRoutePrice.Continue) :
        ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to .input k =
          block j q token peer.val (l.ends .input).reserve reject l.exit (l.ends .input).price
            [to.val] .input (ServiceReplay.arg (snapshot p) 0) k := by
      simp only [ServiceRoutePrice.replay,ServiceRoutePrice.input,ServiceRoutePrice.reserve,Market.Exact.low,
        ite_eq_right start,ite_eq_right gas,block,q,reserve,reduceCtorEq,false_and,↓reduceIte]
    rcases blockReverted (q:=q) (balance:=(snapshot p).balance) rfl ((link _).symm.trans eq) stop with
      ⟨access,deep⟩ | ⟨a,h⟩ | h
    · exact .inl ⟨_,_,_,_,_,.first access (.depth deep)⟩
    · exact .inl ⟨_,_,_,_,_,.input h⟩
    · exact .inr (h.before link)
  · let s := site l p token peer to .output
    obtain ⟨start,h⟩ := Revert.low eq stop
    obtain ⟨access,rest⟩ := Revert.low h stop
    have paid : s.afford := Nat.le_of_not_lt access
    split at rest
    next deep => exact .inl ⟨_,_,_,_,_,.first paid (.depth deep)⟩
    next depth =>
      obtain ⟨a,ran,settle⟩ := Option.bind_eq_some_iff.mp rest
      unfold StaticWord.settle at settle
      split at settle
      next bad => exact .inl ⟨_,_,_,_,_,.first paid (.child depth ran bad)⟩
      next n word =>
        have prior : Returned s a n := ⟨paid,Nat.le_of_not_lt depth,ran,word⟩
        obtain ⟨decode,h⟩ := Revert.low settle stop
        obtain ⟨jump,h'⟩ := Revert.low h stop
        obtain ⟨gas,_⟩ := Revert.low h' stop
        let q := afterQuote l p peer to a n
        have link (k : ServiceRoutePrice.Continue) :
            ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to .output k =
              block j q token n (l.ends .output).reserve reject l.exit (l.ends .output).price
                [peer.val,to.val] .output n k := by
          refine Eq.trans (ite_eq_right start) ?_
          refine (prior.resume j (ServiceRoutePrice.fromPeer j l.query reject l.exit l.ends token peer to k)
            (Nat.le_of_not_lt decode)).trans ?_
          refine Eq.trans (ite_eq_right jump) ?_
          refine Eq.trans (ite_eq_right gas) ?_
          simp only [block,reduceCtorEq,true_and,↓reduceIte]
          rfl
        have led : q.journal.ledger = p.journal.ledger := StaticRead.ledger ran [peer.val,to.val]
        have cash : (snapshot q).balance = (snapshot p).balance := by
          rw [snapshot,snapshot,led]; rfl
        rcases blockReverted cash ((link _).symm.trans eq) stop with ⟨_,deep⟩ | ⟨b,h⟩ | h
        · exact (depth deep).elim
        · exact .inl ⟨_,_,_,_,_,.next prior h⟩
        · exact .inr (h.before link)

end FormalEVM.IR.Auto.ServiceFirstRead
