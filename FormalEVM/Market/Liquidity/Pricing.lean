import FormalEVM.Market.Liquidity.Factory
import FormalEVM.Market.Liquidity.Math

/-! Combine static market observations, checked pricing and state updates. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.LP (supply)
set_option maxRecDepth 48000
set_option maxHeartbeats 650000

variable {o : Origin} {p : Process}

theorem openingReceipt (h : Live o p o.source) (cpu : p.cpu = ⟨1559,[],[]⟩)
    (word : cash p < EVM.modulus) (empty : supply o.source = 0) :
    Checks o p [] (factoryCall o (afterFactory o p)) := by
  apply factoryReceipt h cpu
  intro q live env cost n pc len tr
  have ok := issueReceipt live pc len (cost ▸ word) empty tr
  generalize q.env.gas = g at env
  have eq : afterFactory o q n tr = afterFactory o p n tr := by
    funext rs
    simp only [afterFactory,pull,input,Pure.input,holder,Exchange.ambient,
      DSL.Exchange.Full.Liquidity.collect,cost,env] <;> rfl
  rw [←eq]; exact ok

theorem addingReceipt (h : Live o p o.source) (cpu : p.cpu = ⟨1612,[supply o.source],[]⟩)
    (word : cash p < EVM.modulus) (paid : p.env.value ≤ cash p) :
    Checks o p [] (supplyCall o p (afterAdd o p)) := by
  unfold Checks
  rw [reserveAdd (asset:=⟨_,h.valid.metadata.token⟩) h.img cpu h.rep.token]
  apply queryReceipt h
  intro q live env cost pc len n read tr
  generalize q.env.gas = g at env
  have ok := depositReceipt live pc len (cost ▸ word) (by rw [cost,env]; exact paid) read tr
  have value : q.env.value = p.env.value := by rw [env]
  have same : input q = input p := by rw [input,env];rfl
  have eq : afterAdd o q n tr = afterAdd o p n tr := by
    funext rs
    unfold afterAdd
    rw [cost,same,value]
    split
    · rfl
    split
    · simp only [pull,holder,Exchange.ambient,DSL.Exchange.Full.Liquidity.collect,env]
    · rfl
  rw [←eq]; exact ok

theorem closingReceipt (h : Live o p o.source) (cpu : p.cpu = ⟨1821,[supply o.source],[]⟩)
    (word : cash p < EVM.modulus) :
    Checks o p [] (supplyCall o p (afterRemove o p)) := by
  unfold Checks
  rw [reserveRemove (asset:=⟨_,h.valid.metadata.token⟩) h.img cpu h.rep.token]
  apply queryReceipt h
  intro q live env cost pc len n read tr
  generalize q.env.gas = g at env
  have ok := withdrawReceipt live pc len (cost ▸ word) read tr
  have who : holder q = holder p := by rw [holder,env];rfl
  have same : input q = input p := by rw [input,env];rfl
  have amount : Exchange.amount q.env = Exchange.amount p.env := by rw [env];rfl
  have pays : pay o q = pay o p := by
    funext x y t rs
    unfold pay;rw [amount,who]
  have eq : afterRemove o q n tr = afterRemove o p n tr := by
    unfold afterRemove;rw [cost,same,who,pays]
  rw [←eq]; exact ok

end FormalEVM.Market.Liquidity
