import FormalEVM.Exchange.Table
import FormalEVM.Exchange.Binding

namespace FormalEVM.Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 32000
set_option maxHeartbeats 1400000

abbrev Decodes (m : Method) (i : Input) := StaticABI.Decodes (method m) i

def dirty (m : Method) (i : Input) :=
  match m with
  | .setup | .balanceOf | .approve | .transfer => arg i 4 >>> 160
  | .allowance | .transferFrom => (arg i 4 ||| arg i 36) >>> 160
  | _ => 0

def inputs : Method → List DSL.Ty
  | .setup | .balanceOf => [.address]
  | .approve | .transfer => [.address,.uint]
  | .allowance => [.address,.address]
  | .transferFrom => [.address,.address,.uint]
  | .getEthToTokenInputPrice | .getEthToTokenOutputPrice
  | .getTokenToEthInputPrice | .getTokenToEthOutputPrice => [.uint]
  | _ => []

theorem wellTyped (m : Method) (i : Input) :
    (method m).toSignature.accepts (StaticABI.args (method m) i) = true ↔ dirty m i = 0 := by
  have lengths : (method m).inputs = inputs m := by cases m <;> rfl
  have types : (method m).toSignature.inputs = inputs m := lengths
  have h4 : arg i 4 < 2^256 := read_lt 32 _
  have h36 : arg i 36 < 2^256 := read_lt 32 _
  have h68 : arg i 68 < 2^256 := read_lt 32 _
  have clean (n : Nat) : n >>> 160 = 0 ↔ n < 2^160 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]
  unfold arg at h4 h36 h68
  unfold DSL.Signature.accepts StaticABI.args
  rw [types]
  cases m <;> simp [inputs,List.range_succ,dirty,Nat.shiftRight_or_distrib,
    Nat.or_eq_zero_iff,clean,DSL.Ty.fits,arg,h4,h36,h68]

def resume : Method → Nat
  | .setup => 680
  | .balanceOf => fragment.owner
  | .allowance => fragment.pair
  | .approve => fragment.spender
  | .transfer => fragment.receiver
  | .transferFrom => fragment.fromPair
  | m => router.pc m

def stack (m : Method) (i : Input) : List Nat :=
  match m with
  | .setup | .balanceOf | .allowance | .approve => [arg i 4]
  | .transfer => [arg i 4,0]
  | .transferFrom => [arg i 4,arg i 36,1]
  | _ => []

variable {m n : Method} {i : Input} {e : Storage.Env} {s : Storage.State}

theorem unique (a : Decodes m i) (b : Decodes n i) : m = n :=
  router.unique (m := m) (n := n) a b

private theorem guardPath (p : Reached code i e s 235 ⟨router.pc m,[],[]⟩ s) :
    Reached code i e s 278 ⟨if dirty m i = 0 then resume m else 48,stack m i,[]⟩ s := by
  cases m with
  | setup => exact (p.fixed (Paths.asset i e s)).relax (by decide)
  | balanceOf => exact (p.fixed (Paths.checkBalance i e s)).relax (by decide)
  | allowance => exact (p.fixed (Paths.checkPair i e s)).relax (by decide)
  | approve => exact (p.fixed (Paths.checkSpender i e s)).relax (by decide)
  | transfer => exact (p.fixed (Paths.checkReceiver i e s)).relax (by decide)
  | transferFrom => exact p.fixed (Paths.checkFrom i e s)
  | _ => exact p.relax (by decide)

theorem decode (ok : Decodes m i) (e : Storage.Env) (s : Storage.State) :
    Reached code i e s 512 ⟨resume m,stack m i,[]⟩ s := by
  have p := guardPath (m := m) (router.start (m := m) ok e s)
  rw [ite_eq_left ((wellTyped m i).mp ok.2.2)] at p
  exact p.relax (by decide)

theorem malformed (i : Input) (bad : ∀ m, ¬ Decodes m i) (e : Storage.Env) (s : Storage.State) :
    Finished code i e s 300 true [] s := by
  refine router.malformed bad e s ?_
  intro m fail p
  have q := guardPath p
  rw [ite_eq_right (fun d => fail ((wellTyped m i).mpr d))] at q
  exact q.abort router.reject (by cases m <;> simp [stack]) (by decide)

end FormalEVM.Exchange
