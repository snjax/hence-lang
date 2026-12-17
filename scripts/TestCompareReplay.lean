import FormalEVM.IR.Auto.Batch.CompareReplay

/-! Synthetic observations exercise the comparison policy in isolation.
    Individual receipt validity is checked separately by ValueReplay. -/
namespace TestCompareReplay
open FormalEVM.World FormalEVM.IR.Auto.Batch.ValueReplay FormalEVM.IR.Auto.Batch.CompareReplay

def budgets : Balances := [(20,2000000),(21,0)]
def pay : Transaction := ⟨none, 20, 21, [], 50000, 21000, 2100000000, .returned [],
  [], [], 110, 10, [(20,1789890),(21,110)],[]⟩
def cheap := {pay with price := 1, balances := [(21,110),(20,1978890)]}
def extra := {cheap with balances := [(20,1978880),(21,120)]}
def costly := {pay with used := 22000, balances := [(20,1779890),(21,110)]}
def called := {pay with children := [⟨.call 0,21,20,[],.returned [],2300,0,1⟩]}
def read := {pay with children := [⟨.staticCall,21,20,[],.returned [],2300,0,1⟩]}
def forwarded := {pay with children := [⟨.call 0,21,20,[],.returned [],3200,50,1⟩]}
def missed := {pay with result := .reverted []}

def differ (x y : Transaction) : Bool := (summarize budgets [x] [y]).map (·.differences) == some [1]
def ok (x y : Transaction) : Bool := (summarize budgets [x] [y]).map (·.differences) == some []

#guard differ called {called with children := called.children.map fun c => {c with depth := 2}}
#guard summarize budgets [pay] [] == none
#guard summarize budgets [pay] [{pay with access := [(21,[])]}] == none
#guard summarize budgets [{pay with access := [(21,[1,2])]}]
  [{pay with access := [(21,[2,1])]}] == none
#guard summarize budgets [pay] [{pay with now := 0}] == none
#guard summarize budgets [pay] [{pay with value := 0}] == none
#guard summarize budgets [pay] [{pay with sender := 22}] == none
#guard summarize budgets [pay] [{pay with target := 22}] == none
#guard summarize budgets [pay] [{pay with input := [1]}] == none
#guard summarize budgets [pay] [{pay with limit := 40000}] == none
#guard summarize budgets [pay] [{pay with deploy := some 0}] == none
#guard summarize budgets [pay] [{pay with balances := [(20,0),(20,1)]}] == none
#guard summarize budgets [pay] [{pay with balances := [(20,0)]}] == none
#guard summarize (budgets ++ [(20,1)]) [] [] == none
#guard ok pay cheap
#guard differ cheap extra
#guard differ pay missed
#guard differ pay {pay with logs := [⟨20,[],[]⟩]}
#guard differ pay {pay with result := .returned [0]}
#guard differ called read
#guard ok called forwarded
#guard ok {pay with deploy := some 0} {pay with deploy := some 0, result := .returned [1]}

#guard summarize budgets [costly] [cheap] ==
  some ⟨⟨0,0,0⟩,⟨1,22000,21000⟩,[1],[]⟩
-- A later match stays out of the gas total, while a second difference is still reported.
#guard summarize budgets [pay,missed,pay,called] [pay,pay,pay,read] ==
  some ⟨⟨0,0,0⟩,⟨1,21000,21000⟩,[],[2,4]⟩

end TestCompareReplay
