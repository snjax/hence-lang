import FormalEVM.Stable.HintPaths
import FormalEVM.Stable.Loop

namespace FormalEVM.Stable.Hint
open EVM
variable {c : ArithmeticContext} {start test dest bound root : Nat}

def Propose (c : ArithmeticContext) (start : Nat) : Prop :=
  ∀ n t hi lo tries test dest, 0 < n → n < modulus →
    (∃ guess, ArithmeticPath c start [n,t,hi,lo,tries,test,dest]
        1318 [guess,hi,lo,tries,test,dest]) ∨
    1 < n ∧ ∃ next, ArithmeticPath c start [n,t,hi,lo,tries,test,dest]
        start [n-1,next,hi,lo,tries,test,dest]

private theorem pred (n : Nat) (pos : 0 < n) (small : n < modulus) :
    (n+modulus-1)%modulus = n-1 := by
  rw [show n+modulus-1 = n-1+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem iteration {check again stop exhausted : Nat}
    (update : ∀ n t hi lo tries test dest, ∃ next, ArithmeticPath c start [n,t,hi,lo,tries,test,dest]
      check [next,t,n,hi,lo,tries,test,dest])
    (branch : ∀ next t n hi lo tries test dest, ArithmeticPath c check [next,t,n,hi,lo,tries,test,dest]
      (if flag (next < t) = 0 then stop else again) [next,t,n,hi,lo,tries,test,dest])
    (decrement : ∀ next t n hi lo tries test dest, ArithmeticPath c again [next,t,n,hi,lo,tries,test,dest]
      (if (n+modulus-1)%modulus = 0 then exhausted else start)
        [(n+modulus-1)%modulus,next,hi,lo,tries,test,dest])
    (done : ∀ next t n hi lo tries test dest, ArithmeticPath c stop [next,t,n,hi,lo,tries,test,dest]
      1318 [(1+t)%modulus,hi,lo,tries,test,dest])
    (last : ∀ n t hi lo tries test dest, ArithmeticPath c exhausted [n,t,hi,lo,tries,test,dest]
      1318 [(1+t)%modulus,hi,lo,tries,test,dest]) : Propose c start := by
  intro n t hi lo tries test dest pos small
  obtain ⟨next,step⟩ := update n t hi lo tries test dest
  have p := step.trans (branch next t n hi lo tries test dest)
  by_cases h : flag (next < t) = 0
  · rw [ite_eq_left h] at p
    exact .inl ⟨_,p.trans (done ..)⟩
  rw [ite_eq_right h] at p
  have q := p.trans (decrement ..)
  rw [pred _ pos small] at q
  by_cases finish : n-1 = 0
  · rw [ite_eq_left finish] at q
    exact .inl ⟨_,q.trans (last ..)⟩
  rw [ite_eq_right finish] at q
  exact .inr ⟨by omega,_,q⟩

theorem d (fits : 480 ≤ c.m.length) : Propose c 795 :=
  iteration (check := 846) (again := 854) (stop := 874) (exhausted := 866)
    (fun _ _ _ _ _ _ _ => ⟨_,_,dHint c.i c.e c.s _ _ _ _ _ _ _ c.m fits⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_,dTest c.i c.e c.s _ _ _ _ _ _ _ _ c.m⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_,dAgain c.i c.e c.s _ _ _ _ _ _ _ _ c.m⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_,dStop c.i c.e c.s _ _ _ _ _ _ _ _ c.m⟩)
    (fun _ _ _ _ _ _ _ => ⟨_,dExhaust c.i c.e c.s _ _ _ _ _ _ _ c.m⟩)

theorem y (fits : 544 ≤ c.m.length) : Propose c 1002 :=
  iteration (check := 1036) (again := 1044) (stop := 1064) (exhausted := 1056)
    (fun _ _ _ _ _ _ _ => ⟨_,_,yHint c.i c.e c.s _ _ _ _ _ _ _ c.m fits⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_,yTest c.i c.e c.s _ _ _ _ _ _ _ _ c.m⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_,yAgain c.i c.e c.s _ _ _ _ _ _ _ _ c.m⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_,yStop c.i c.e c.s _ _ _ _ _ _ _ _ c.m⟩)
    (fun _ _ _ _ _ _ _ => ⟨_,yExhaust c.i c.e c.s _ _ _ _ _ _ _ c.m⟩)

theorem solve (step : Propose c start) (correct : Loop.Correct c test dest root bound)
    (n t : Nat) (pos : 0 < n) (small : n < modulus) :
    ArithmeticPath c start [n,t,bound,0,2,test,dest] dest [root] := by
  rcases step n t bound 0 2 test dest pos small with ⟨guess,p⟩|⟨more,next,p⟩
  · exact p.trans (Loop.solve correct guess 2)
  · exact p.trans (solve step correct (n-1) next (by omega) (by omega))
termination_by n

end FormalEVM.Stable.Hint
