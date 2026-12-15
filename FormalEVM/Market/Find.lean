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

def encoding (c : EVM.Bytes) (atPC : Nat) :=
  IR.Region.sees c atPC [.op 0x5b,.lit 4 (methodID Factory.signature.canonical),
    .lit 1 224,.op 0x1b,.op 0x5f,.op 0x52,.lit 1 4,.op 0x52,.lit 1 32,.op 0x5f,
    .lit 1 36,.op 0x5f,.lit 1 3,.lit 1 159,.op 0x1b,.op 0x54]

theorem encodeAt {code : EVM.Bytes} {atPC : Nat} (actual : encoding code atPC = true)
    (i : Input) (e : Storage.Env) (s : Storage.State) (m : EVM.Bytes)
    (asset : Address) (rest : List Nat) (room : rest.length ≤ 1018) :
    Storage.Plain code i e ⟨atPC,asset.val::rest,m⟩ s (cost m s)
      ⟨atPC+26,s.current slot::0::36::0::32::rest,payload asset m⟩ (s.touch slot) := by
  simp only [encoding,IR.Region.sees,Bool.and_eq_true,decide_eq_true_eq] at actual
  obtain ⟨dest,⟨tagOp,tag⟩,⟨shiftOp,shift⟩,shl,zero,store,⟨fourOp,four⟩,argStore,
    ⟨outOp,out⟩,outOff,⟨sizeOp,size⟩,inOff,⟨mulOp,mul⟩,⟨powOp,pow⟩,shlKey,load,_⟩ := actual
  rw [Factory.selector] at tag
  let xs := asset.val::rest
  have width : xs.length ≤ 1019 := by simp [xs]; omega
  have head : Storage.Plain code i e ⟨atPC,xs,m⟩ s 12
      ⟨atPC+10,0::(0x06f2bf62 <<< 224)::xs,m⟩ s := by
    refine Storage.first (g:=1) (b:=⟨atPC+1,xs,m⟩) (t:=s)
      (Storage.step_next (by simp only [EVM.step,dest])) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨atPC+6,0x06f2bf62::xs,m⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push4 tagOp tag)) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨atPC+8,224::0x06f2bf62::xs,m⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 shiftOp shift)) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨atPC+9,(0x06f2bf62 <<< 224)::xs,m⟩) (t:=s)
      (Storage.step_next (by simp only [EVM.step,shl];rfl)) (by simp;omega) ?_
    exact Storage.one (Storage.step_next (Gate.pushZero zero)) (by simp;omega)
  let buf := payload asset m
  have first := Storage.join head (Storage.one (g:=3 + (memCost 32 - memCost m.length))
    (b:=⟨atPC+11,xs,header m⟩) (t:=s) (Storage.mstore store rfl rfl rfl) (by simp;omega))
  have off := Storage.join first (Storage.one (g:=3)
    (b:=⟨atPC+13,4::xs,header m⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 fourOp four)) (by simp;omega))
  have arg := Storage.join off (Storage.one (g:=3 + (memCost 36 - memCost (header m).length))
    (b:=⟨atPC+14,rest,buf⟩) (t:=s)
    (Storage.mstore argStore rfl rfl (fill asset m)) (by simp;omega))
  have sizes : Storage.Plain code i e ⟨atPC+14,rest,buf⟩ s 19
      ⟨atPC+25,slot::0::36::0::32::rest,buf⟩ s := by
    refine Storage.first (g:=3) (b:=⟨atPC+16,32::rest,buf⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 outOp out)) (by simp;omega) ?_
    refine Storage.first (g:=2) (b:=⟨atPC+17,0::32::rest,buf⟩) (t:=s)
      (Storage.step_next (Gate.pushZero outOff)) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨atPC+19,36::0::32::rest,buf⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 sizeOp size)) (by simp;omega) ?_
    refine Storage.first (g:=2) (b:=⟨atPC+20,0::36::0::32::rest,buf⟩) (t:=s)
      (Storage.step_next (Gate.pushZero inOff)) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨atPC+22,3::0::36::0::32::rest,buf⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 mulOp mul)) (by simp;omega) ?_
    refine Storage.first (g:=3) (b:=⟨atPC+24,159::3::0::36::0::32::rest,buf⟩) (t:=s)
      (Storage.step_next (Proof.Steps.push1 powOp pow)) (by simp;omega) ?_
    exact Storage.one (Storage.step_next (by simp only [EVM.step,shlKey];rfl)) (by simp;omega)
  exact Storage.join (Storage.join arg sizes) (IR.Region.load load (by simp;omega))

theorem encode (i : Input) (e : Storage.Env) (s : Storage.State) (m : EVM.Bytes)
    (asset : Address) (rest : List Nat) (room : rest.length ≤ 1018) :
    Storage.Plain code i e ⟨1445,asset.val::rest,m⟩ s (cost m s)
      ⟨1471,s.current slot::0::36::0::32::rest,payload asset m⟩ (s.touch slot) := by
  exact encodeAt (atPC := 1445) (by rw [encoding,Factory.selector]; decide +kernel) i e s m asset rest room

def fee (p : Process) := cost p.cpu.memory (project p.journal p.env.owner)

def readyAt (gas : Nat) (p : Process) (asset : Address) (ret : Nat) (xs : List Nat) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (fee p)
    ⟨gas,st.current slot::0::36::0::32::ret::xs,payload asset p.cpu.memory⟩ (st.touch slot)

@[simp] theorem readyAt_memory (gas : Nat) (p : Process) (asset : Address) (ret : Nat)
    (xs : List Nat) : (readyAt gas p asset ret xs).cpu.memory = payload asset p.cpu.memory := rfl

def ready := readyAt 1471

variable {p : Process} {asset target : Address} {ret : Nat} {xs : List Nat}

theorem prepare (img : image p = code) (pc : p.cpu.pc = 1445)
    (stack : p.cpu.stack = asset.val::ret::xs) (width : xs.length ≤ 1017) :
    Gate.Linear p (fee p) (ready p asset ret xs) := by
  apply Gate.Linear.storage
  rw [img,show p.cpu = ⟨1445,asset.val::ret::xs,p.cpu.memory⟩ by rw [←pc,←stack]]
  exact encode _ _ _ _ asset _ (by simp;omega)

theorem siteAt {code : EVM.Bytes} {gas : Nat}
    (op : (code[gas]?.getD 0).toNat = 0x5a) (call : code[gas+1]? = some 0xfa)
    (img : image p = code)
    (factory : (project p.journal p.env.owner).current slot = target.val)
    (width : xs.length ≤ 1017) :
    Factory.Site (readyAt gas p asset ret xs) target asset (ret::xs) := by
  have same : image (readyAt gas p asset ret xs) = code := img
  have pos : (readyAt gas p asset ret xs).cpu.pc = gas := rfl
  refine ⟨?_,?_,?_,?_,?_,by simp;omega⟩
  · rw [opcode,same,pos]; exact op
  · rw [same,pos]; exact call
  · simp only [readyAt,applyStorage,factory,Factory.length]
  · exact List.take_left
  · change 32 ≤ (payload asset p.cpu.memory).length
    simp only [payload,List.length_append,Factory.length]
    omega

theorem site (img : image p = code)
    (factory : (project p.journal p.env.owner).current slot = target.val)
    (width : xs.length ≤ 1017) :
    Factory.Site (ready p asset ret xs) target asset (ret::xs) := by
  exact siteAt (gas := 1471) (by decide +kernel) (by decide +kernel) img factory width

end FormalEVM.Market.Find
