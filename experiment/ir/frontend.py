"""Build optimized unlinked inputs, in isolation from frozen results."""
from pathlib import Path
import sys
import json

root = Path(__file__).resolve().parents[1]
name = sys.argv[1]
sys.path.insert(0, str(root/name))
if name == "curve":
    import build as pool
    pool.opcodes.active_evm_version = pool.opcodes.EVM_VERSIONS['istanbul']
    source = (pool.HERE / pool.POOL).read_text()
    params = json.loads((root / "generated/curve.json").read_text())
    init, runtime, _ = pool.assemble(pool.CompilerData(pool.specialize(source, params)), True)
else:
    from bench import compile_code
    assert name == "uniswap"
    a,b = compile_code("Exchange.yul", "Yul", 200, (root/name/"Exchange.yul").read_text())["Exchange"]
    init, runtime = bytes.fromhex(a[2:]), bytes.fromhex(b[2:])
for ext,data in [("init" if name=="curve" else "creation",init),("runtime",runtime)]:
    src = root / name / (ext+".hex")
    if bytes.fromhex(src.read_text()[2:]) != data:
        raise ValueError(f"Changed input {src}")
    (root / ".work" / ("ir-"+name+"."+ext+".hex")).write_text("0x"+data.hex()+"\n")
print(name, len(runtime), "bytes before ABI lowering")
