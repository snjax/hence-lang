"""Positive/negative controls for a byte interval and a solver certificate."""
from pathlib import Path
import subprocess

base = Path(".work/amm-negative")
base.mkdir(exist_ok=True)

def check(name, source, expect):
    src = base / (name+".lean")
    src.write_text(source)
    proc = subprocess.run(["lean","-j2","-s","65536",str(src)],text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (base / (name+".log")).write_text(proc.stdout)
    if expect is None:
        if proc.returncode or "sorryAx" in proc.stdout:
            raise RuntimeError(proc.stdout[:1500])
    elif proc.returncode == 0 or expect not in proc.stdout:
        raise RuntimeError("Expected rejection for "+name+"\n"+proc.stdout[:1500])
    print(name,"accepted" if expect is None else "rejected as expected")

runtime = bytearray.fromhex(Path("dispatch/curve.runtime.hex").read_text().strip()[2:])
assert runtime[18904:18907] == bytes.fromhex('600254')
for name,slot in [("Fee",2),("WrongSlot",3)]:
    runtime[18905] = slot
    path = base / (name+".hex")
    path.write_text("0x"+runtime.hex()+"\n")
    source = f'''import amm.Machine
open AMM
def program : Program := ⟨blocksFrom "{path}" "18892:21",0,0,0⟩
example (e : Frame) (s m : Store) :
    body program e s m 18892 18904 512 = .ok s [s 2] [] := by rfl
'''
    check(name,source,None if slot == 2 else "Tactic `rfl` failed")

cert = Path("amm/Certificates.lean").read_text()
assert cert.count("Nat.mul_le_mul_left 3 (Nat.zero_le p)") == 1
check("Weights",cert,None)
check("WrongWeight",cert.replace("Nat.mul_le_mul_left 3 (Nat.zero_le p)",
                                 "Nat.mul_le_mul_left 4 (Nat.zero_le p)"),"unsolved goals")
