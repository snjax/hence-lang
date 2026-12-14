import Contracts
namespace Curve

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a =>
    let b := f a
    if b ≤ a+1 && a ≤ b+1 then b else iterate f n b

-- The integer order is part of the historical code. Positive reserves and
-- nonzero denominators are required by the Vyper implementation.
def solveD (ann x y z : Nat) :=
  let s := x+y+z
  iterate (fun d =>
    let p := d*d/(3*x)*d/(3*y)*d/(3*z)
    (ann*s + 3*p)*d/((ann-1)*d+4*p)) iterations s

-- x and z are the two non-output reserves, in original coin index order.
def solveY (ann x z d : Nat) :=
  let c := d*d/(3*x)*d/(3*z)*d/(3*ann)
  let b := x+z+d/ann
  iterate (fun y => (y*y+c)/(2*y+b-d)) iterations d

def quote (gross fee unit : Nat) :=
  let q := gross / unit
  q - fee * q / feeBase
def paid (gross fee unit : Nat) := (gross - fee*gross/feeBase)/unit

namespace Sample
def reserve : Nat := 10^24
def dx : Nat := 10^21
def amp := 2000
def ann := 3*amp
def fee := 4000000
def d := solveD ann reserve reserve reserve
def x := reserve + dx
def y := solveY ann x reserve d
def gross := reserve - y - 1
def viewAmount := quote gross fee scale
def swapAmount := paid gross fee scale
end Sample
end Curve
