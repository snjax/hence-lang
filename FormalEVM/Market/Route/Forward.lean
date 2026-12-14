import FormalEVM.Market.Route.Payment

namespace FormalEVM.Market.Route
open World World.Execution
open DSL.Service (Answer)
open DSL.Exchange.Full.Liquidity (Trace Verdict)
open DSL.Exchange.Full.Route (payABI)
open Liquidity (Live Model Origin Observed Bound Prepared Answered invokeToken)
open Peer (Mode)
set_option maxHeartbeats 900000
set_option maxRecDepth 48000

variable {o : Origin} {tr : Trace} {p q : Process} {model : Model}
  {obs xs : List Observation} {c : DSL.Service.Invocation} {response : Answer}
  {asset peer recipient : Address} {r : Transfer.Request} {ret eth tokens shares : Nat}
  {tail : List Nat} {mem : Bytes} {mode : Mode}

theorem Handles.answered {a : Option Outcome} (seen : Observed o c response xs)
    (same : q.observations = obs ++ xs)
    (next : Handles o q.observations (tr ++ [.call c response]) (fun rs => model (response::rs)) a) :
    Handles o obs tr model a := by
  rw [same] at next
  exact .head seen (fun _ => rfl) next

theorem collect_checked (h : Prepared p asset r ret tail)
    (self : p.env.owner = o.pool) (rw : p.env.readOnly = false) (fit : r.amount < 2^256)
    (fail : ∀ ex, Wire.decode .bool ex ≠ .value 1 →
      let ans : Answer := .abi (Wire.decode .bool ex).reply
      model [ans] = some (⟨.failure .empty,tr ++ [.call (Request.write asset r) ans]⟩,o.source))
    (next : ∀ a, Answered p asset r ret tail a → Wire.decode .bool a.exit = .value 1 →
      Checks o (Token.resumed p asset r ret tail a)
        (tr ++ [.call (Request.write asset r) (.abi (.returned 1))])
        (fun rs => model (.abi (.returned 1)::rs))) :
    Checks o p tr model := by
  let q := Token.ready p asset r ret tail
  have bound : Bound o p (Request.write asset r) (Transfer.child q asset r) :=
    ⟨self,rw,Request.token p asset fit ret tail⟩
  unfold Checks
  rw [h.eval]
  unfold invokeToken
  dsimp only
  split
  · exact .fault
  split
  · exact .fault
  split
  · rename_i depth
    have seen : Observed o (Request.write asset r) (.abi .reverted) [] := by
      have h := Observed.refused bound (.inl depth)
      cases r <;> exact h
    apply Handles.answered (q:=Transfer.declined q asset r (ret::tail)) seen (List.append_nil _).symm
    exact .rejected (fail .exception (by decide))
  cases ran : run (Transfer.entry (Token.ready p asset r ret tail) asset)
      (Transfer.child (Token.ready p asset r ret tail) asset r) with
  | none => exact .missing bound ran
  | some a =>
    let fin := Transfer.finish q asset r (ret::tail) a
    have seen : Observed o (Request.write asset r) (.abi (Wire.decode .bool a.exit).reply)
        (⟨.call 0,Transfer.child q asset r,a.exit,a.gasLeft⟩ :: a.observed) := by
      have h := Observed.launched bound ran
      unfold q at *
      cases r <;> exact h
    apply Handles.answered (q:=fin) seen rfl
    simp only [Option.bind_some,Gate.settle]
    by_cases ok : Wire.decode .bool a.exit = .value 1
    · rw [ok,ite_eq_left (by decide)]
      split
      · exact .fault
      exact next a ran ok
    rw [ite_eq_right (by simpa using ok)]
    exact .rejected (fail a.exit ok)

theorem Handles.unsigned {ex : Exit} {target : Nat} {sig : DSL.Signature} {args : List Nat}
    (ty : sig.output = .uint) (rest : List Nat) (k : Nat → List Answer → Trace → Verdict)
    (seen : Observed o (.abi target eth sig args .abi .closed) (.abi (Wire.decode .uint ex).reply) xs)
    (same : q.observations = obs ++ xs)
    (next : ∀ n, PeerCall.result ex = some n →
      let log := tr ++ [.call (.abi target eth sig args .abi .closed) (.abi (.returned n))]
      Checks o (PeerCall.proceed q rest) log (fun rs => k n rs log)) :
    Handles o obs tr (fun rs => payABI o.source false rs tr target eth sig args k)
      (PeerCall.settle o.entry q rest ex) := by
  apply Handles.answered seen same
  unfold PeerCall.settle
  cases ok : PeerCall.result ex with
  | none =>
    refine Handles.rejected (p:=q) (gas:=32) ?_
    cases eq : (Wire.decode .uint ex).reply
    · rfl
    · rfl
    · have eq' := PeerCall.reply.mpr eq
      rw [ok] at eq'
      contradiction
  | some n =>
    simp only [Option.isSome_some, ↓reduceIte]
    split
    · exact .fault
    have eq := PeerCall.reply.mp ok
    simp only [eq,payABI,Bool.false_and,Bool.false_eq_true,↓reduceIte,ty,Wire.reply_fits eq]
    exact next n ok

def pay (p : Process) (mode : Mode) (eth : Nat) (peer recipient : Address)
    (s : DSL.State) (tr : Trace) : Model :=
  fun rs => payABI s false rs tr peer.val eth mode.signature (mode.args p recipient)
    fun n rem steps => purchase p mode eth n s steps rem

theorem deliver (h : Live o p o.source)
    (pc : p.cpu.pc = mode.start) (stack : p.cpu.stack = mode.stack eth peer recipient []) :
    Checks o p tr (pay p mode eth peer recipient o.source tr) := by
  have width : (mode.stack eth peer recipient []).length ≤ 1017 := by
    cases mode <;> simp [Peer.Mode.stack,Peer.Mode.words]
  let q := mode.ready p eth peer recipient []
  let s := mode.stack eth peer recipient []
  let args := mode.data (Pure.input p.env) recipient
  have bound : Bound o q (mode.request p eth peer recipient) (PeerCall.child q peer eth args) :=
    ⟨h.same,h.rw,Request.peer mode q eth peer recipient⟩
  unfold Checks
  rw [mode.checked h.img pc stack width]
  split
  · exact .fault
  unfold Peer.Mode.invoke
  split
  · exact .fault
  split
  · rename_i denied
    have seen : Observed o (mode.request p eth peer recipient) (.abi .reverted) [] := by
      have ref := Observed.refused bound denied
      cases mode <;> exact ref
    apply Handles.answered (q:=PeerCall.declined q peer eth s) seen (List.append_nil _).symm
    exact Handles.rejected (gas:=32) rfl
  cases ran : run (PeerCall.entry (mode.ready p eth peer recipient []) peer eth)
      (PeerCall.child (mode.ready p eth peer recipient []) peer eth
        (mode.data (Pure.input p.env) recipient)) with
  | none => exact .missing bound ran
  | some a =>
    let fin := PeerCall.finish q peer eth args s a
    have seen : Observed o (mode.request p eth peer recipient) (.abi (Wire.decode .uint a.exit).reply)
        (⟨.call eth,PeerCall.child q peer eth args,a.exit,a.gasLeft⟩ :: a.observed) := by
      have launched := Observed.launched bound ran
      unfold q args at *
      cases mode <;> exact launched
    apply Handles.unsigned (q:=fin) (sig:=mode.signature) (by cases mode <;> rfl) s
      (fun n rem steps => purchase p mode eth n o.source steps rem) seen rfl
    intro n ok
    have live : Live o q o.source := h.step _ _
    have room : 32 ≤ q.cpu.memory.length := (mode.site h.img width).room
    have full : 32 ≤ (StaticRead.memory q a.exit).length :=
      Nat.le_trans room (Nat.le_trans (StaticRead.padded q) (Nat.le_of_eq (StaticRead.memory_length room a.exit).symm))
    exact purchased_check (mode:=mode) (eth:=eth) (peer:=peer) (recipient:=recipient)
      (p:=PeerCall.proceed fin s) ((paid live ran s).step _ _) rfl rfl full
      (PeerCall.mload ok q peer eth args s)

end FormalEVM.Market.Route
