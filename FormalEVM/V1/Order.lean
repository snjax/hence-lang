import FormalEVM.V1.CheckedCall

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000

def Site.gasFrame (c : Site) : EVM.Frame :=
  ⟨c.pc-1,c.target.val::0::28::c.packet.size::0::32::c.rest,c.packet.memory⟩

def Site.doneFrame (c : Site) : EVM.Frame :=
  ⟨c.pc+16,c.rest,EVM.write 32 1 ++ c.packet.tail⟩

def spend (p : Process) (cost : Nat) : Process := {p with env := {p.env with gas := p.env.gas-cost}}

theorem Site.gas {p : Process} {c : Site} (installed : image p = code)
    (cpu : p.cpu = c.gasFrame) (pos : Position c.pc) (small : c.rest.length ≤ 6) :
    Straight p 2 (c.atCall (spend p 2)) := by
  have op : opcode p = 0x5a := by
    rw [opcode,installed,cpu]
    change (code[c.pc-1]?.getD 0).toNat = 0x5a
    generalize c.pc = n at pos ⊢; cases pos <;> rfl
  have pc : c.pc - 1 + 1 = c.pc := by generalize c.pc = n at pos ⊢; cases pos <;> rfl
  have exec := step_gas op
  rw [cpu,gasFrame] at exec
  dsimp only at exec
  rw [pc] at exec
  exact Straight.single exec (by decide) (by simp; omega)

/-- The settlement stack at the lock instruction after V1 admission and pricing. -/
inductive Order where
  | seed
  | trade (dx dy x y asset mode : Nat)

namespace Order
variable (o : Order) (p : Process)

def valid : Prop := match o with
  | .seed => True
  | .trade _ _ _ _ asset _ => asset = 30 ∨ asset = 40

def stack : List Nat := match o with
  | .seed => []
  | .trade dx dy x y asset mode => [dx,dy,x,y,asset,mode]

def lock : Nat := match o with
  | .seed => 300
  | .trade .. => 602

def ready : EVM.Frame := ⟨o.lock,0::1::o.stack,[]⟩

def first : Site := match o with
  | .seed => ⟨333,30,⟨true,p.env.sender,p.env.owner,Token.arg (Pure.input p.env) 4,0⟩,[]⟩
  | .trade dx _ _ _ asset _ => ⟨632,Fin.ofNat _ asset,⟨true,p.env.sender,p.env.owner,dx,0⟩,o.stack⟩

def second : Site := match o with
  | .seed => ⟨373,40,⟨true,p.env.sender,p.env.owner,Token.arg (Pure.input p.env) 36,0⟩,[]⟩
  | .trade dx dy _ _ asset _ =>
    ⟨672,Fin.ofNat _ (54 ^^^ asset),⟨false,p.env.sender,p.env.owner,dy,dx⟩,o.stack⟩

def priceA : Nat := match o with
  | .seed => 40
  | .trade .. => 37

def priceB : Nat := match o with
  | .seed => 36
  | .trade .. => 39

def startA := spend {p with journal := writeTransient p.journal p.env.owner 0 1} (100+22+2+o.priceA+2)
def startB (a : Outcome) := spend ((o.first p).after (o.startA p) a) (o.priceB+2)
def finish (a b : Outcome) := (o.second p).after (o.startB p a) b

theorem distinct (good : o.valid) : (o.second p).target ≠ (o.first p).target := by
  cases o with
  | seed => change (40 : Address) ≠ 30; decide
  | trade dx dy x y asset mode =>
    change asset = 30 ∨ asset = 40 at good
    rcases good with rfl|rfl <;> change Fin.ofNat (2^160) _ ≠ Fin.ofNat _ _ <;> decide

theorem siteA : Position (o.first p).pc := by cases o <;> constructor
theorem siteB : Position (o.second p).pc := by cases o <;> constructor
theorem smallA : (o.first p).rest.length ≤ 6 := by cases o <;> simp [first,stack]
theorem smallB : (o.second p).rest.length ≤ 6 := by cases o <;> simp [second,stack]

end Order
end FormalEVM.V1
