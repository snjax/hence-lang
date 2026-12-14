"""Compare two ways to prove the *same* inequalities in one Lean session.
Heartbeats measure elaboration work only. They exclude solver wall time.
"""
import subprocess
from pathlib import Path

cert = Path("amm/Certificates.lean").read_text()
code = "import UniProofs\nnamespace AMM.Timing\n"
for name in ("product", "reserves"):
    body = cert.split("theorem "+name+" ",1)[1].split("\n\n",1)[0].split("#print",1)[0]
    statement = body.split(":= by",1)[0]
    for variant, proof in [("SMT",body),("Omega",statement+":= by omega\n")]:
        code += f'#count_heartbeats in\ntheorem {name}{variant} {proof}\n#print axioms {name}{variant}\n'
code += "end AMM.Timing\n"
path = Path(".work/amm-timing.lean")
path.write_text(code)
subprocess.run(["lean","-j2","-s","65536",str(path)],check=True)
