import ir.Bindings
import dispatch.Classification
namespace Proof.Pool
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

-- Read the dispatch blocks and the 22 supported method bodies again
-- from the exact image that includes the precision check.
def gate : Dispatch.Image := blocksFrom "full/curve.runtime.hex" "0:161 161:4 165:37 202:37 239:37 276:37 313:37 350:37 387:37 424:37 461:37 498:37 535:37 572:37 609:37 646:37 683:37 720:37 757:37 1075:12 2647:12 3102:21 3868:12 7208:36 7929:36 8558:36 10713:12 11621:12 15917:24 16027:24 16823:12 17177:12 17306:12 17476:12 17616:12 17646:21 17784:12 17895:12 17925:12 18059:12 18562:12 18725:12 18769:12 18799:12 18845:12 18892:12 18915:12 18938:12 18961:12 18984:12 19007:12 19030:12 19053:12 19076:12 19099:12 19122:12 19145:12"
def bodies : Dispatch.Image := blocksFrom "full/curve.runtime.hex" "19145:21 19122:21 19099:21 19076:21 19053:21 19030:21 19007:21 18984:21 18961:21 18938:21 18915:21 18892:21 18845:26 18799:26 18769:24 18725:24 18562:24 18059:24 17925:50 17895:24 17784:24 17646:36 17616:24 17476:24 17306:24 19169:4 19168:5 18871:19 18825:18 18793:6 18762:7 18749:13 18721:4 18705:20 18692:33 18670:22 18658:12 18637:21 18597:40 18586:51 18558:4 18542:20 18541:21 18540:22 18539:23 18513:26 18500:13 18462:38 18427:35 18425:37 18408:17 18379:29 18197:182 18175:22 18163:12 18110:53 18094:16 18083:27 18029:28 18008:21 17996:12 17975:21 17919:6 17835:60 17822:13 17808:14 17708:76 17696:12 17682:14 17640:6 17527:89 17514:13 17500:14 17380:96 17361:19 17342:19 17330:12"
def program : AMM.Program := ⟨bodies,0,0,0⟩
abbrev invoke := AMM.execute gate Dispatch.curve.plan program

theorem certified : Dispatch.Certified gate Dispatch.curve.plan :=
  Dispatch.curve.certified

theorem classification (d : Dispatch.Input) :
    Dispatch.run gate d 4 0 [] = .revert ↔ ¬ Dispatch.classified Dispatch.curve.plan d :=
  Dispatch.reject_iff certified d

theorem bodiesPreserved : invoke = AMM.Pool.executeCall := by
  change IR.Pool.invoke = AMM.Pool.executeCall
  exact IR.Pool.callBound

theorem reject (e : AMM.Frame) (s m : AMM.Store)
    (bad : ¬ Dispatch.classified Dispatch.curve.plan e.d) :
    invoke e s m = .revert := by
  unfold invoke AMM.execute
  rw [(classification e.d).mpr bad]
end Proof.Pool
