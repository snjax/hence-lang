import Hence.ThreePool.Math.Ramp
import Hence.ThreePool.Math.Auto
import Hence.ThreePool.Code

namespace Hence.ThreePool
open Hence.ThreePool.Math
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

def invUpdate : IR.Checked.Loop.Update := ⟨[99, 111, 110, 116, 114, 97, 99, 116, 32, 73, 110, 118, 97, 114, 105, 97, 110, 116, 32, 123, 10, 32, 32, 101, 120, 116, 101, 114, 110, 97, 108, 32, 99, 104, 101, 99, 107, 101, 100, 32, 114, 101, 102, 105, 110, 101, 68, 40, 100, 58, 32, 85, 73, 110, 116, 44, 32, 97, 58, 32, 85, 73, 110, 116, 44, 32, 98, 58, 32, 85, 73, 110, 116, 44, 32, 99, 58, 32, 85, 73, 110, 116, 44, 32, 117, 58, 32, 85, 73, 110, 116, 44, 32, 118, 58, 32, 85, 73, 110, 116, 41, 32, 61, 10, 32, 32, 32, 32, 105, 116, 101, 114, 97, 116, 101, 40, 100, 44, 32, 50, 53, 53, 44, 10, 32, 32, 32, 32, 32, 32, 40, 117, 32, 43, 32, 51, 32, 42, 32, 40, 100, 32, 42, 32, 100, 32, 47, 32, 97, 32, 42, 32, 100, 32, 47, 32, 98, 32, 42, 32, 100, 32, 47, 32, 99, 41, 41, 32, 42, 32, 100, 32, 47, 10, 32, 32, 32, 32, 32, 32, 40, 118, 32, 42, 32, 100, 32, 43, 32, 52, 32, 42, 32, 40, 100, 32, 42, 32, 100, 32, 47, 32, 97, 32, 42, 32, 100, 32, 47, 32, 98, 32, 42, 32, 100, 32, 47, 32, 99, 41, 41, 41, 10, 125, 10],[.dup 1,.dup 1,.calc .mul false,.dup 6,.swap 1,.calc .div false,.dup 2,.calc .mul true,.dup 7,.swap 1,.calc .div false,.dup 2,.calc .mul true,.dup 8,.swap 1,.calc .div false,.dup 2,.dup 6,.calc .mul false,.dup 2,.const 1 4,.calc .mul false,.calc .add true,.swap 1,.const 1 3,.calc .mul false,.dup 5,.calc .add false,.dup 3,.calc .mul true,.calc .div false]⟩
def outUpdate : IR.Checked.Loop.Update := ⟨[99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 101, 115, 101, 114, 118, 101, 32, 123, 10, 32, 32, 101, 120, 116, 101, 114, 110, 97, 108, 32, 99, 104, 101, 99, 107, 101, 100, 32, 114, 101, 102, 105, 110, 101, 89, 40, 121, 58, 32, 85, 73, 110, 116, 44, 32, 98, 58, 32, 85, 73, 110, 116, 44, 32, 99, 58, 32, 85, 73, 110, 116, 44, 32, 100, 58, 32, 85, 73, 110, 116, 41, 32, 61, 10, 32, 32, 32, 32, 105, 116, 101, 114, 97, 116, 101, 40, 121, 44, 32, 50, 53, 53, 44, 32, 40, 121, 32, 42, 32, 121, 32, 43, 32, 99, 41, 32, 47, 32, 40, 50, 32, 42, 32, 121, 32, 43, 32, 98, 32, 45, 32, 100, 41, 41, 10, 125, 10],[.dup 5,.dup 4,.dup 3,.const 1 2,.calc .mul false,.calc .add false,.calc .sub false,.dup 5,.dup 3,.dup 1,.calc .mul false,.calc .add false,.calc .div false]⟩

theorem checkInv : checkD code 7908 7941 56 (Auto.test invUpdate) = true := by
  verify_regions destinations from regionStart using checkD, initD, Auto.test, IR.Checked.Loop.check, IR.Checked.label, IR.Checked.Within.advance, IR.Checked.Within.check, IR.Checked.finish
theorem checkOut : checkY code 8260 56 (Auto.test outUpdate) = true := by
  verify_regions destinations from regionStart using checkY, Auto.test, IR.Checked.Loop.check, IR.Checked.label, IR.Checked.Within.advance, IR.Checked.Within.check, IR.Checked.finish

theorem compiled : Auto.Certified code 7908 7941 8260 56 invUpdate outUpdate :=
  Auto.certify checkInv checkOut

theorem checkTime :
    checkRamp code 7263 7279 7327 reject = true := by
  verify_regions destinations from regionStart using
    checkRamp, Ramp.liveCheck, IR.Checked.label, IR.Checked.fork, IR.Checked.finish

end Hence.ThreePool
