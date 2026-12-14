import full.Bytes
namespace Proof.Artifact
open IR IR.Pool
set_option maxRecDepth 300000
set_option maxHeartbeats 170000000
def image := Dispatch.fetch (blocksFrom "full/curve.runtime.hex" "all") 0
def initImage := Dispatch.fetch (blocksFrom "full/curve.creation.hex" "all") 0
def decoded : View.Rows := disassemble "full/curve.runtime.hex"

theorem linked :
    image = (runtime.take 7190) ++ [91,80,80,97,74,229,86] ++
      (runtime.drop 7197) ++ [91] ++ Guard.bytes ++
      [97,4,128,81,95,82,95,81,97,2,0,81,86] ∧
    image.length = 19641 ∧ (image.drop 19169).take 4 = [91,95,95,253] ∧
    (initImage.drop 488).take 19641 = image ∧
    emit (decoded.flatMap Prod.snd) = image ∧ View.layout 0 decoded = true := by
  decide +kernel

theorem contract (m : AMM.Store) (s : List Nat) :
    (image.drop 19174).take Guard.bytes.length = Guard.bytes ∧
    let u := Guard.read m
    (Guard.run m s = .ok s ∧ Guard.bounded u ∧
      Curve.point u.a u.x u.y u.z u.d ∧ Curve.point u.a u.w u.v u.z u.d) ∨
    (Guard.run m s = .revert ∧ Guard.valid u = false) := by
  exact ⟨by decide +kernel,Guard.verified m s⟩

def fragment := (image.drop 19174).take Guard.bytes.length
theorem executed (m : AMM.Store) (s : List Nat) :
    let u := Guard.read m
    Guard.exec m fragment s = (if Guard.valid u then Guard.Exit.ok s else .revert) ∧
    (Guard.exec m fragment s = .ok s →
      Curve.point u.a u.x u.y u.z u.d ∧ Curve.point u.a u.w u.v u.z u.d) := by
  have data := contract m s
  unfold fragment
  rw [data.1, Guard.flat]
  refine ⟨Guard.allWords m s,?_⟩
  intro h
  rcases data.2 with good | bad
  · exact good.2.2
  · rw [bad.1] at h
    contradiction

def watch := [6562,7190,19173,7694]
def replay (w : View.World) := View.invoke decoded w watch 7200

theorem balanced : replay world = .ok observed
    [990810042210314007019906,0,255,3000000000000000000000000] := by decide +kernel

theorem skew : replay Skew.env = .ok Skew.quoted
    [Skew.v0,0,255,Skew.d0] := by decide +kernel
end Proof.Artifact
