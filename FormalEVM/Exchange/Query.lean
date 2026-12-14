import FormalEVM.Exchange.Decode
import FormalEVM.Exchange.QueryPaths

namespace FormalEVM.Exchange
open EVM IR
open DSL.Exchange (Direction Exact)
open Token (arg)
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def quoteMethod : Direction → Exact → Method
  | .ethToToken, .input => .getEthToTokenInputPrice
  | .ethToToken, .output => .getEthToTokenOutputPrice
  | .tokenToEth, .input => .getTokenToEthInputPrice
  | .tokenToEth, .output => .getTokenToEthOutputPrice

def landing : Direction → Exact → Nat
  | .ethToToken, .input => 822
  | .ethToToken, .output => 848
  | .tokenToEth, .input => 874
  | .tokenToEth, .output => 900

theorem quoteSpec (d : Direction) (t : Exact) :
    method (quoteMethod d t) = DSL.Exchange.quote d t := by cases d <;> cases t <;> rfl

variable {d : Direction} {t : Exact} {i : Input}

theorem quoteStart (ok : Decodes (quoteMethod d t) i) (e : Storage.Env) (s : Storage.State) :
    Reached code i e s 552
      ⟨if arg i 4 = 0 then 48 else 917,[arg i 4,landing d t],[]⟩ s := by
  have jump : Reached code i e s (512+14) ⟨908,[landing d t],[]⟩ s := by
    have p := decode ok e s
    cases d <;> cases t
    · exact p.fixed (QueryPaths.getEthToTokenInputPrice i e s)
    · exact p.fixed (QueryPaths.getEthToTokenOutputPrice i e s)
    · exact p.fixed (QueryPaths.getTokenToEthInputPrice i e s)
    · exact p.fixed (QueryPaths.getTokenToEthOutputPrice i e s)
  exact jump.fixed (QueryPaths.amount i e s _)

theorem zeroQuote (ok : Decodes (quoteMethod d t) i) (e : Storage.Env) (s : Storage.State)
    (zero : arg i 4 = 0) : Finished code i e s 557 true [] s := by
  have p := quoteStart ok e s
  rw [ite_eq_left zero] at p
  exact p.abort (by decide +kernel) (by simp) (by decide)

def headWord := write 32 (0x70a08231 <<< 224)

theorem queryStart (ok : Decodes (quoteMethod d t) i) (e : Storage.Env) (s : Storage.State)
    (pos : arg i 4 ≠ 0) :
    Reached code i e s 569 ⟨927,[arg i 4,landing d t],headWord⟩ s := by
  have p := quoteStart ok e s
  rw [ite_eq_right pos] at p
  have q := QueryPaths.selector i e s (arg i 4) (landing d t)
  rw [show (if 224 < 256 then ((read 4 (code.drop 918)) <<< 224) % modulus else 0)
      = (0x70a08231 <<< 224) from by decide +kernel] at q
  exact p.fixed q

end FormalEVM.Exchange
