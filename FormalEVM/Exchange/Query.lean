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

def amountCost (i : Input) := Bucket.cost router.plan i + 29 + 14 + 26

theorem amountBound (i : Input) : amountCost i ≤ 275 := by
  have b := Bucket.cost_bound router.checked router.bounded i
  unfold amountCost
  omega

theorem quotePath (ok : Decodes (quoteMethod d t) i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (amountCost i)
      ⟨if arg i 4 = 0 then 48 else 917,[arg i 4,landing d t],[]⟩ s := by
  have h : Storage.Plain code i e {} s (Bucket.cost router.plan i + 29)
      ⟨router.pc (quoteMethod d t),[],[]⟩ s := by
    let m := quoteMethod d t
    have p := Bucket.gated router.checked (router.member m) (router.gates m) router.reject
      (router.hit (m := m) ok) e s
    have len : StaticABI.size (router.method m) = 36 := by unfold m; cases d <;> cases t <;> rfl
    have a : Region.allowed (StaticABI.size (router.method m)) i := ok.2.1
    rw [ite_eq_left a,show Bucket.gateCost (StaticABI.size (router.method m)) = 29 by rw [len]; rfl] at p
    exact p
  have jump : Storage.Plain code i e {} s (Bucket.cost router.plan i + 29 + 14)
      ⟨908,[landing d t],[]⟩ s := by
    cases d <;> cases t
    · exact Storage.join h (QueryPaths.getEthToTokenInputPrice i e s)
    · exact Storage.join h (QueryPaths.getEthToTokenOutputPrice i e s)
    · exact Storage.join h (QueryPaths.getTokenToEthInputPrice i e s)
    · exact Storage.join h (QueryPaths.getTokenToEthOutputPrice i e s)
  exact Storage.join jump (QueryPaths.amount i e s _)

theorem zeroQuote (ok : Decodes (quoteMethod d t) i) (e : Storage.Env) (s : Storage.State)
    (zero : arg i 4 = 0) : Finished code i e s 280 true [] s := by
  have p := quotePath ok e s
  rw [ite_eq_left zero] at p
  exact (Reached.start p (amountBound i)).abort (by decide +kernel) (by simp) (by decide)

def headWord := write 32 (0x70a08231 <<< 224)

theorem queryStart (ok : Decodes (quoteMethod d t) i) (e : Storage.Env) (s : Storage.State)
    (pos : arg i 4 ≠ 0) :
    Storage.Plain code i e {} s (amountCost i + 17) ⟨927,[arg i 4,landing d t],headWord⟩ s := by
  have p := quotePath ok e s
  rw [ite_eq_right pos] at p
  have q := QueryPaths.selector i e s (arg i 4) (landing d t)
  rw [show (if 224 < 256 then ((read 4 (code.drop 918)) <<< 224) % modulus else 0)
      = (0x70a08231 <<< 224) from by decide +kernel] at q
  exact Storage.join p q

end FormalEVM.Exchange
