import FormalEVM.IR.Debit

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 280000
set_option maxRecDepth 10000

def transfer (c : Bytes) (pc src dst dest : Nat) :=
  fetch c pc src && funds c (pc+6) dest && debit c (pc+13) src && credit c (pc+19) dst

def reduced (s : Storage.State) (e : Storage.Env) (src n : Nat) :=
  (s.touch src).store e src (s.current src - n)

def moved (s : Storage.State) (e : Storage.Env) (src dst n : Nat) :=
  let t := reduced s e src n
  (t.touch dst).store e dst (t.current dst+n)

/-- Two distinct charges for a block. The required minimum is never subtracted. -/
structure Budget where
  spent : Nat
  need : Nat

def inquiry (s : Storage.State) (paid src : Nat) :=
  paid + 9 + Storage.sloadCost (s.warm src) + 22

def budget (s : Storage.State) (e : Storage.Env) (paid src dst n : Nat) : Budget :=
  let first := inquiry s paid src + 12
  let fee := price (s.touch src) e src (s.current src - n)
  let t := reduced s e src n
  let second := first + fee + (3 + Storage.sloadCost (t.warm dst) + 6)
  let other := price (t.touch dst) e dst (t.current dst+n)
  ⟨second+other, max (first+2301) (second + max 2301 other)⟩

def result (s : Storage.State) (e : Storage.Env) (paid src dst n gas : Nat) : Storage.Outcome :=
  let b := budget s e paid src dst n
  if n ≤ s.current src then
    if e.static then (.exception,s)
    else if gas < b.need then (.exception,s)
    else (.done false [] (gas-b.spent),moved s e src dst n)
  else denied s (inquiry s paid src + 5) gas

variable {c : Bytes} {pc src dst dest x paid : Nat} {i : Input}
  {s : Storage.State} {e : Storage.Env}

theorem limit (a b g k : Nat) :
    max (max (max (max a (a + max 2301 b)) (a+b+g)) (a+b+g + max 2301 k))
       (a+b+g+k+0) = max (a+2301) (a+b+g + max 2301 k) := by omega

end FormalEVM.IR.Region
