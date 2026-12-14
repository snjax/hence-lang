import FormalEVM.IR.Scan
import FormalEVM.World.Send
import FormalEVM.World.StaticAddress

/-! Linking checks for the two external call fragments. Check the common
    rollback arm (including its jump destination) once per image. Every
    site needs just one sequential scan starting at that site's offset. -/
namespace FormalEVM.World.Execution
open IR.Region
variable {c : Bytes} {pc dst : Nat}

def Send.scanSite (c : Bytes) (pc dst : Nat) :=
  scan (c.drop pc) [.op 0xf1,.op 0x15,.lit 1 dst,.op 0x57]

theorem Send.linked (arm : reject c dst = true) (bytes : scanSite c pc dst = true) :
    (c[pc]?.getD 0).toNat = 0xf1 ∧ Guard c pc dst := by
  simp only [scanSite,scan_drop,reject,sees,Bool.and_eq_true,decide_eq_true_eq] at bytes arm
  obtain ⟨op,a,⟨b,d⟩,e,_⟩ := bytes
  obtain ⟨⟨v,w,x,y,_⟩,valid⟩ := arm
  exact ⟨op,a,b,d,e,valid,v,w,x,y⟩

def StaticRead.scanSite (c : Bytes) (pc dst : Nat) :=
  scan (c.drop pc) [.op 0x5a,.op 0xfa,.op 0x15,.lit 1 32,.op 0x3d,.op 0x10,
    .op 0x17,.lit 1 dst,.op 0x57,.op 0x5f,.op 0x51,.op 0x80,.lit 1 160,
    .op 0x1c,.lit 1 dst,.op 0x57]

theorem StaticRead.linked (arm : reject c dst = true) (bytes : scanSite c pc dst = true) :
    (c[pc]?.getD 0).toNat = 0x5a ∧ c[pc+1]? = some 0xfa ∧ Guard c (pc+2) dst := by
  simp only [scanSite,scan_drop,reject,sees,Bool.and_eq_true,decide_eq_true_eq] at bytes arm
  obtain ⟨op,tag,a,⟨b,d⟩,e,f,g,⟨h,i⟩,j,k,l,m,⟨n,o⟩,p,⟨q,r⟩,s,_⟩ := bytes
  obtain ⟨⟨v,w,x,y,_⟩,valid⟩ := arm
  refine ⟨op,?_,a,b,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,valid,v,w,x,y⟩
  cases hx : c[pc+1]? with
  | none => rw [hx] at tag; contradiction
  | some byte =>
    rw [hx] at tag
    exact congrArg some (UInt8.toNat_inj.mp tag)

variable {p : Process} {to : Address} {rest : List Nat}

theorem Send.site {n : Nat} (arm : reject c dst = true) (bytes : scanSite c pc dst = true)
    (img : image p = c) (here : p.cpu.pc = pc)
    (stack : p.cpu.stack = 0::to.val::n::0::0::0::0::rest)
    (aligned : p.cpu.memory.length % 32 = 0) (width : rest.length ≤ 1017) :
    Site p to n rest ∧ Guard (image p) p.cpu.pc dst := by
  subst pc; subst c
  obtain ⟨op,g⟩ := linked arm bytes
  exact ⟨⟨op,stack,aligned,width⟩,g⟩

theorem StaticRead.site {args : Bytes} (arm : reject c dst = true)
    (bytes : scanSite c pc dst = true) (img : image p = c) (here : p.cpu.pc = pc)
    (stack : p.cpu.stack = to.val::0::args.length::0::32::rest)
    (payload : p.cpu.memory.take args.length = args)
    (room : 32 ≤ p.cpu.memory.length) (width : rest.length ≤ 1018) :
    Site p to args rest ∧ Guard (image p) (p.cpu.pc+2) dst := by
  subst pc; subst c
  obtain ⟨op,call,g⟩ := linked arm bytes
  exact ⟨⟨op,call,stack,payload,room,width⟩,g⟩

end FormalEVM.World.Execution
