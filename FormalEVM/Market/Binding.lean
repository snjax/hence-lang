import FormalEVM.LP.Fragment
import FormalEVM.Market.Segments

namespace FormalEVM.Market
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

def fragment : LP.Fragment code where
  reject := 63
  reply := 571
  supply := 584
  total := 586
  owner := 612
  balance := 615
  pair := 645
  limitPC := 663
  spender := 689
  approveWrite := 711
  fromPair := 779
  receiver := 808
  movePC := 812
  funds := 818
  debit := 825
  debitWrite := 829
  current := 835
  creditWrite := 839
  sent := 845
  log := 883
  spend := 896
  ceiling := 915
  deduct := 922
  spendWrite := 926
  approvalData := 715
  transferData := 851
  rejectValid := by decide +kernel
  emitValid := by decide +kernel
  replyDest := by decide +kernel
  replyValid := by decide +kernel
  approvalTopic := by decide +kernel
  transferTopic := by decide +kernel
  totalOp := by decide +kernel
  balanceOp := by decide +kernel
  limitOp := by decide +kernel
  fundsOp := by decide +kernel
  currentOp := by decide +kernel
  ceilingOp := by decide +kernel
  approveWriteOp := by decide +kernel
  debitWriteOp := by decide +kernel
  creditWriteOp := by decide +kernel
  spendWriteOp := by decide +kernel
  getTotal := Paths.getTotal
  sendTotal := Paths.sendTotal
  getBalance := Paths.getBalance
  sendBalance := Paths.sendBalance
  getLimit := Paths.getLimit
  sendLimit := Paths.sendLimit
  setLimit := Paths.setLimit
  approved := Paths.approved
  fromArgs := Paths.fromArgs
  sendArgs := Paths.sendArgs
  getFunds := Paths.getFunds
  enough := Paths.enough
  subtract := Paths.subtract
  getCurrent := Paths.getCurrent
  increase := Paths.increase
  delegated := Paths.delegated
  paid := Paths.paid
  paidFrom := Paths.paidFrom
  getCeiling := Paths.getCeiling
  permitted := Paths.permitted
  decrease := Paths.decrease
  deducted := Paths.deducted

end FormalEVM.Market
