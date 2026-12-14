"""Untrusted concrete EVM proof steps shared by library layouts."""


def tick(pc, stack, gas=3, mem="[]"):
    return f"refine Runs.next (g := {gas}) (t := ⟨{pc},[{stack}],{mem}⟩) rfl (by simp) ?_"


def fail(pc, rest):
    suffix = "," + rest if rest else ""
    return f"""{tick(pc+1, rest, 1)}
{tick(pc+2, "0"+suffix, 2)}
{tick(pc+3, "0,0"+suffix, 2)}
exact Runs.stop (g := 0) (rev := true) (data := []) rfl"""


def success(pc):
    return f"""{tick(pc+1, "0,v", 2)}
refine Runs.next (g := 6) (t := ⟨{pc+2},[],put [] 0 (write 32 v)⟩) (by
  change Action.next (3+expand [] 0 32) ⟨{pc+2},[],put [] 0 (write 32 v)⟩ = _
  rw [show 3+expand [] 0 32 = 6 by decide +kernel]) (by simp) ?_
rw [show put [] 0 (write 32 v) = write 32 v from by simp [put,slice]]
{tick(pc+4, '32', 3, 'write 32 v')}
{tick(pc+5, '0,32', 2, 'write 32 v')}
exact Runs.stop (g := 0) (rev := false) (data := write 32 v) (by
  change Action.halt (expand (write 32 v) 0 32) false (slice (write 32 v) 0 32) = _
  simp [slice,expand,List.take_of_length_le])"""


def indent(block, spaces=2):
    return block.replace("\n", "\n" + " "*spaces)
