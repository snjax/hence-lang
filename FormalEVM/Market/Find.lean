import FormalEVM.Exchange.Factory
import FormalEVM.World.GatedStorage
import FormalEVM.Market.Code
import FormalEVM.Proof.Blocks
import FormalEVM.Proof.Steps

/-! Factory lookup. The owner-local factory slot is read at the call,
    preserving any caller stack below the lookup argument and return PC. -/
namespace FormalEVM.Market.Find
open World World.Execution EVM Exchange
set_option maxRecDepth 40000
set_option maxHeartbeats 2600000

def slot : Nat := 3*2^159
def header (m : EVM.Bytes) : EVM.Bytes := write 32 (0x06f2bf62 <<< 224) ++ m.drop 32
def payload (asset : Address) (m : EVM.Bytes) := Factory.query asset ++ m.drop 36
def cost (m : EVM.Bytes) (s : Storage.State) :=
  12 + (3 + (memCost 32 - memCost m.length)) +
    3 + (3 + (memCost 36 - memCost (header m).length)) + 19 + Storage.sloadCost (s.warm slot)

private theorem fill (asset : Address) (m : EVM.Bytes) :
    EVM.put (header m) 4 (write 32 asset.val) = payload asset m := by
  simp only [EVM.put,EVM.write_length,show (write 32 asset.val).isEmpty = false from rfl,
    Bool.false_eq_true,↓reduceIte]
  have head : EVM.slice (header m) 0 4 = write 4 0x06f2bf62 := rfl
  rw [head]
  unfold header payload Factory.query
  rw [List.drop_append,EVM.write_length,List.drop_drop]
  rfl

theorem encode (i : Input) (e : Storage.Env) (s : Storage.State) (m : EVM.Bytes)
    (asset : Address) (rest : List Nat) (room : rest.length ≤ 1018) :
    Storage.Plain code i e ⟨1445,asset.val::rest,m⟩ s (cost m s)
      ⟨1471,s.current slot::0::36::0::32::rest,payload asset m⟩ (s.touch slot) := by
  let xs := asset.val::rest
  have width : xs.length ≤ 1019 := by simp [xs]; omega
  have head : Storage.Plain code i e ⟨1445,xs,m⟩ s 12
      ⟨1455,0::(0x06f2bf62 <<< 224)::xs,m⟩ s := by
    refine Storage.first (g:=1) (b:=⟨1446,xs,m⟩) (t:=s) rfl (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨1451,0x06f2bf62::xs,m⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push4 rfl (by decide +kernel))) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨1453,224::0x06f2bf62::xs,m⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 rfl (by decide +kernel))) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨1454,(0x06f2bf62 <<< 224)::xs,m⟩) (t:=s) rfl (by simp;omega) ?_
    exact Storage.one rfl (by simp;omega)
  let buf := payload asset m
  have first := Storage.join head (Storage.one (g:=3 + (memCost 32 - memCost m.length))
    (b:=⟨1456,xs,header m⟩) (t:=s) (Storage.mstore rfl rfl rfl rfl) (by simp;omega))
  have off := Storage.join first (Storage.one (g:=3)
    (b:=⟨1458,4::xs,header m⟩) (t:=s) rfl (by simp;omega))
  have arg := Storage.join off (Storage.one (g:=3 + (memCost 36 - memCost (header m).length))
    (b:=⟨1459,rest,buf⟩) (t:=s)
    (Storage.mstore rfl rfl rfl (fill asset m)) (by simp;omega))
  have sizes : Storage.Plain code i e ⟨1459,rest,buf⟩ s 19
      ⟨1470,slot::0::36::0::32::rest,buf⟩ s := by
    refine Storage.first (g:=3) (b:=⟨1461,32::rest,buf⟩) (t:=s) rfl (by simp;omega) ?_
    refine Storage.first (g:=2) (b:=⟨1462,0::32::rest,buf⟩) (t:=s) rfl (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨1464,36::0::32::rest,buf⟩) (t:=s) rfl (by simp;omega) ?_
    refine Storage.first (g:=2) (b:=⟨1465,0::36::0::32::rest,buf⟩) (t:=s) rfl (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨1467,3::0::36::0::32::rest,buf⟩) (t:=s) rfl (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨1469,159::3::0::36::0::32::rest,buf⟩) (t:=s) rfl (by simp;omega) ?_
    exact Storage.one rfl (by simp;omega)
  exact Storage.join (Storage.join arg sizes) (IR.Region.load rfl (by simp;omega))

def fee (p : Process) := cost p.cpu.memory (project p.journal p.env.owner)

def ready (p : Process) (asset : Address) (ret : Nat) (xs : List Nat) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (fee p)
    ⟨1471,st.current slot::0::36::0::32::ret::xs,payload asset p.cpu.memory⟩ (st.touch slot)

variable {p : Process} {asset target : Address} {ret : Nat} {xs : List Nat}

theorem prepare (img : image p = code) (pc : p.cpu.pc = 1445)
    (stack : p.cpu.stack = asset.val::ret::xs) (width : xs.length ≤ 1017) :
    Gate.Linear p (fee p) (ready p asset ret xs) := by
  apply Gate.Linear.storage
  rw [img,show p.cpu = ⟨1445,asset.val::ret::xs,p.cpu.memory⟩ by rw [←pc,←stack]]
  exact encode _ _ _ _ asset _ (by simp;omega)

theorem site (img : image p = code)
    (factory : (project p.journal p.env.owner).current slot = target.val)
    (width : xs.length ≤ 1017) :
    Factory.Site (ready p asset ret xs) target asset (ret::xs) := by
  have same : image (ready p asset ret xs) = code := img
  have pos : (ready p asset ret xs).cpu.pc = 1471 := rfl
  refine ⟨?_,?_,?_,?_,?_,by simp;omega⟩
  · rw [opcode,same,pos]; decide +kernel
  · rw [same,pos]; decide +kernel
  · simp only [ready,applyStorage,factory,Factory.length]
  · exact List.take_left
  · change 32 ≤ (payload asset p.cpu.memory).length
    simp only [payload,List.length_append,Factory.length]
    omega

end FormalEVM.Market.Find
