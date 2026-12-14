import FormalEVM.IR.Debit

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 280000
set_option maxRecDepth 10000

def Encoding.transfer (f : Encoding) (c : Bytes) (pc src dst dest : Nat) :=
  let debit := f.debitPC pc src
  f.fetch c pc src && f.funds c (f.probePC pc src) dest &&
    f.debit c debit src && f.credit c (f.subPC debit src+1) dst

abbrev transfer := Encoding.standard.transfer

def reduced (s : Storage.State) (e : Storage.Env) (src n : Nat) :=
  (s.touch src).store e src (s.current src - n)

def moved (s : Storage.State) (e : Storage.Env) (src dst n : Nat) :=
  let t := reduced s e src n
  (t.touch dst).store e dst (t.current dst+n)

/-- Two distinct charges for a block. The required minimum is never subtracted. -/
structure Budget where
  spent : Nat
  need : Nat

def Encoding.inquiry (f : Encoding) (s : Storage.State) (paid src : Nat) :=
  paid + (6+f.fee src) + Storage.sloadCost (s.warm src) + 22

def Encoding.budget (f : Encoding) (s : Storage.State) (e : Storage.Env) (paid src dst n : Nat) : Budget :=
  let first := f.inquiry s paid src + (9+f.fee src)
  let fee := price (s.touch src) e src (s.current src - n)
  let t := reduced s e src n
  let second := first + fee + (f.fee dst + Storage.sloadCost (t.warm dst) + (3+f.fee dst))
  let other := price (t.touch dst) e dst (t.current dst+n)
  ⟨second+other, max (first+2301) (second + max 2301 other)⟩

def Encoding.result (f : Encoding) (s : Storage.State) (e : Storage.Env) (paid src dst n gas : Nat) : Storage.Outcome :=
  let b := f.budget s e paid src dst n
  if n ≤ s.current src then
    if e.static then (.exception,s)
    else if gas < b.need then (.exception,s)
    else (.done false [] (gas-b.spent),moved s e src dst n)
  else denied s (f.inquiry s paid src + 5) gas

abbrev inquiry := Encoding.standard.inquiry
abbrev budget := Encoding.standard.budget
abbrev result := Encoding.standard.result

theorem limit (a b g k : Nat) :
    max (max (max (max a (a + max 2301 b)) (a+b+g)) (a+b+g + max 2301 k))
       (a+b+g+k+0) = max (a+2301) (a+b+g + max 2301 k) := by omega

end FormalEVM.IR.Region
