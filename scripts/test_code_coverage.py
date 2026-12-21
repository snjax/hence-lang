"""Check opcode coverage of repository runtimes, including the ThreePool Lean image."""
import re

import lake_build
from verify_market import literal

MODULES = ("Hence.IR.Auto.FrameSupport", "Hence.ThreePool.Code")
LEAVES = {"backend/lp", "backend/token", "Hence/Upgrade/quota",
          "Hence/Upgrade/quota2", "Hence/Upgrade/quota3"}

CONTROLS = """
example : Coverage.accepts ThreePool.code = true := by native_decide
example : FrameSupport.accepts ThreePool.code = true := by native_decide
example : FrameSupport.localOnly ThreePool.code = false := by native_decide
example : FrameSupport.Covers ThreePool.code := FrameSupport.covers (by native_decide)

-- A strict scan still rejects payloads after a terminator. The block
-- policy must decode every instruction to find the next real JUMPDEST.
example : ([0,0x56,0xf3,0xfd,0xfe] : EVM.Bytes).all (fun stop =>
    (List.range 32).all fun n =>
      let op := (0x60+n).toUInt8
      let data := List.replicate n (0x5b : UInt8)
      let dead := [stop,0x5e,op,0x5b] ++ data ++ [0xf1,0x5e]
      let live := dead ++ [0x5b]
      !Coverage.accepts dead && FrameSupport.localOnly dead &&
      FrameSupport.localOnly (stop :: op :: data) &&
      EVM.jumpdests live == [dead.length] &&
      !FrameSupport.accepts (live ++ [0x5e]) &&
      !FrameSupport.accepts (op :: stop :: data ++ [0x5e]) &&
      ([0xf1,0xf4,0xfa] : EVM.Bytes).all fun call =>
        FrameSupport.accepts (live ++ [call]) && !FrameSupport.localOnly (live ++ [call]) &&
        !FrameSupport.accepts (live ++ [call,0x5e])) = true := by native_decide
example : !FrameSupport.accepts [0x57,0x5e] && !FrameSupport.accepts [0x5e,0] &&
    FrameSupport.accepts [0x60,4,0x56,0x5e,0x5b,0] &&
    !FrameSupport.accepts [0x60,4,0x56,0x00,0x5b,0x5e] := by native_decide
example : Coverage.localOnly ThreePool.code = false := by native_decide
example : Coverage.accepts (0x41 :: ThreePool.code.tail) = false := by native_decide

-- No support for COINBASE or CREATE, even if hidden behind a STOP.
example : Coverage.accepts [0x41] = false := by native_decide
example : Coverage.accepts [0x00, 0xf0] = false := by native_decide

-- A call is allowed in the World profile. As PUSH data it is local, too.
example : ([0xf1, 0xf4, 0xfa] : EVM.Bytes).all (fun b =>
    Coverage.accepts [b] && !Coverage.localOnly [b] &&
    Coverage.localOnly [0x60, b]) = true := by native_decide

-- Distinguish the fake destination in the immediate from the real one.
-- Missing trailing bytes of PUSH are legal. The first byte *after* its
-- immediate is always scanned, even for PUSH32.
example : (List.range 32).all (fun n =>
    let op := (0x60+n).toUInt8
    let data := List.replicate n (0xfe : UInt8)
    let full := op :: 0x5b :: data
    Coverage.accepts (op :: data) &&
    Coverage.accepts (full ++ [0x5b]) &&
    EVM.jumpdests (full ++ [0x5b]) == [n+2] &&
    !Coverage.accepts (full ++ [0x41])) = true := by native_decide
"""


def runtimes():
    for folder in ("backend", "Hence/Upgrade"):
        files = sorted((lake_build.ROOT / folder).glob("*.runtime.hex"))
        if not files:
            raise ValueError(f"No runtime fixtures in {folder}")
        for path in files:
            data = bytes.fromhex(path.read_text(encoding="ascii").strip().removeprefix("0x"))
            if not data:
                raise ValueError(f"Empty runtime in {path}")
            yield f"{folder}/{path.name.removesuffix('.runtime.hex')}", data


def main():
    lake_build.build(*MODULES)
    images = dict(runtimes())
    if missing := LEAVES - images.keys():
        raise ValueError(f"Missing leaf runtimes {sorted(missing)}")
    source = ["import Lean.Elab.BuiltinNotation", *(f"import {module}" for module in MODULES),
              "open Hence Hence.World.Execution Hence.IR.Auto", "set_option maxRecDepth 16000"]
    for i, (path, code) in enumerate(images.items()):
        key = f"runtime{i}_" + re.sub(r"[^a-zA-Z0-9_]", "_", path)
        source.append(literal(key, "EVM.Bytes", code))
        source.append(f"example : Coverage.accepts {key} = true := by native_decide")
        source.append(f"example : FrameSupport.accepts {key} = true := by native_decide")
        if path in LEAVES:
            source.append(f"example : FrameSupport.localOnly {key} = true := by native_decide")
            source.append(f"example : Coverage.localOnly {key} = true := by native_decide")
    source.append(CONTROLS)
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   input="\n".join(source), text=True, check=True)
    print(f"Checked {len(images)} runtimes ({len(LEAVES)} leaves), ThreePool and PUSH1–32")


if __name__ == "__main__":
    main()
