import FormalEVM.Market.Liquidity.Commit
import FormalEVM.Market.Token.Call
import FormalEVM.Market.Send

/-! Actual external calls on the write side. There is no assumed transfer
    behavior here. The nested world evaluation supplies all the replies. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
set_option maxRecDepth 48000
set_option maxHeartbeats 900000

variable {p : Process} {m : Bytes} {a : Outcome} {asset : Address}
  {eth tokens minted shares ret : Nat} {tail : List Nat} {r : Transfer.Request}

def invokeToken (j : State) (p : Process) (token : Address) (r : Transfer.Request)
    (ret : Nat) (tail : List Nat) :=
  let q := Token.ready p token r ret tail
  if p.env.gas < Token.cost p r then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else if q.env.gas < Transfer.fee q token then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then Gate.rejected j (Transfer.declined q token r (ret::tail)) 46
  else (run (Transfer.entry q token) (Transfer.child q token r)).bind
    (fun a => Gate.settle j (Transfer.finish q token r (ret::tail) a) ret tail
      (decide (Wire.decode .bool a.exit = .value 1)) 41 8)

def Answered (p : Process) (token : Address) (r : Transfer.Request)
    (ret : Nat) (tail : List Nat) (a : Outcome) : Prop :=
  let q := Token.ready p token r ret tail
  run (Transfer.entry q token) (Transfer.child q token r) = some a

structure Prepared (p : Process) (token : Address) (r : Transfer.Request)
    (ret : Nat) (tail : List Nat) : Prop where
  img : image p = code
  site : Transfer.Site (Token.ready p token r ret tail) token r (ret::tail)
  eval : ∀ j, World.Execution.eval j p = invokeToken j p token r ret tail

theorem Prepared.returned (h : Prepared p asset r ret tail)
    (ran : Answered p asset r ret tail a) :
    let b := Token.resumed p asset r ret tail a
    image b = code ∧ b.cpu = ⟨ret,tail,b.cpu.memory⟩ ∧
    b.cpu.memory.length = 32 * EVM.words r.size ∧
    b.env = {p.env with gas := b.env.gas} := by
  obtain ⟨img,_,_,mem,env⟩ := Token.returned h.img h.site ran
  exact ⟨img,rfl,mem,env⟩

def pulling (p : Process) (tokens : Nat) :=
  Transfer.Request.transferFrom p.env.sender p.env.owner tokens

theorem collect (img : image p = code)
    (cpu : p.cpu = joining m tokens minted tail) (mem : m.length = 64)
    (fit : tokens < EVM.modulus) (slot : (localState p).current 0 = asset.val)
    (kind : tail = [] ∨ ∃ shares, tail = [shares]) :
    Prepared p asset (pulling p tokens) 1689 (tokens::minted::tail) := by
  have start : p.cpu = Token.start (pulling p tokens) 1689 (tokens::minted::tail) m := cpu
  have sender : Token.same p (pulling p tokens) := ⟨rfl,rfl⟩
  have width : (tokens::minted::tail).length ≤ 1016 := by
    rcases kind with rfl|⟨x,rfl⟩ <;> simp
  exact ⟨img,(Token.prepared img start mem fit slot sender width).2,
    Token.checked img start mem fit slot sender width (by rw [destinations]; decide)⟩

def invokeSend (j : State) (p : Process) (eth tokens shares : Nat) : Option Outcome :=
  let to := p.env.sender
  let rest := [eth,tokens,shares]
  if Send.invalid p to eth then some ⟨j,.exception,0,p.observations⟩
  else if Send.denied p eth then Send.settle j (Send.declined p to eth rest) rest false
  else (run (Send.entry p to eth) (Send.child p to eth)).bind
    (fun a => Send.settle j (Send.finish p to eth rest a) rest a.exit.success)

theorem paymentSite (img : image p = code) (cpu : p.cpu = paying p m eth tokens shares)
    (mem : m.length = 64) : Send.Site p p.env.sender eth [eth,tokens,shares] := by
  constructor
  · rw [opcode,img,cpu,paying]; change (code[1896]?.getD 0).toNat = 241; decide +kernel
  · rw [cpu]; rfl
  · rw [cpu]; change m.length % 32 = 0; rw [mem]
  · simp

theorem send (img : image p = code) (cpu : p.cpu = paying p m eth tokens shares)
    (mem : m.length = 64) (j : State) : eval j p = invokeSend j p eth tokens shares := by
  have site := paymentSite img cpu mem
  exact site.checked (reject:=63) (by rw [img,cpu]; exact Market.Send.withdraw) j

def afterSend (p : Process) (eth tokens shares : Nat) (a : Outcome) :=
  let rest := [eth,tokens,shares]
  Send.proceed (Send.finish p p.env.sender eth rest a) rest

theorem sent (img : image p = code) (cpu : p.cpu = paying p m eth tokens shares)
    (ran : run (Send.entry p p.env.sender eth) (Send.child p p.env.sender eth) = some a) :
    let q := afterSend p eth tokens shares a
    image q = code ∧ q.cpu = ⟨1901,[eth,tokens,shares],m⟩ ∧
    (localState q).current = (localState p).current ∧ q.env = {p.env with gas := q.env.gas} := by
  refine ⟨(Send.image_eq ran [eth,tokens,shares]).trans img,?_,?_,rfl⟩
  · change EVM.Frame.mk (p.cpu.pc+1+4) _ p.cpu.memory = _
    rw [cpu]; rfl
  · exact congrFun (Send.storage ran [eth,tokens,shares]) p.env.owner

def pushed (p : Process) (m : Bytes) (eth tokens shares : Nat) :=
  next p 19 ⟨1369,[tokens,p.env.sender.val,1910,eth,tokens,shares],m⟩ p.journal

theorem payout (img : image p = code) (cpu : p.cpu = ⟨1901,[eth,tokens,shares],m⟩)
    (mem : m.length = 64) (fit : tokens < EVM.modulus)
    (slot : (localState p).current 0 = asset.val) :
    let q := pushed p m eth tokens shares
    Gate.Linear p 19 q ∧
    Prepared q asset (.transfer p.env.sender tokens) 1910 [eth,tokens,shares] := by
  let q := pushed p m eth tokens shares
  have start : q.cpu = Token.start (.transfer p.env.sender tokens) 1910 [eth,tokens,shares] m := rfl
  have width : [eth,tokens,shares].length ≤ 1016 := by simp
  have qi : image q = code := img
  exact ⟨plain img cpu (Paths.payout ..),qi,
    (Token.prepared qi start mem fit slot trivial width).2,
    Token.checked qi start mem fit slot trivial width (by rw [destinations]; decide)⟩

end FormalEVM.Market.Liquidity
