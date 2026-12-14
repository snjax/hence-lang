"""Link the certificate at the single shared get_y exit. No other offsets move."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if not __debug__:
    raise RuntimeError("Assertions required")
def code(file):
    return bytes.fromhex(file.read_text().strip()[2:])

def push(x):
    return [97, x//256, x%256]

def load(x):
    return push(x)+[81]

def coin(i):
    return i+[96,32,2]+push(416)+[1,81]

def dup(i):
    assert 1 <= i <= 16
    return 127+i

wide = [95,25,130,130,9,145,144,2,128,130,16,129,131,3,3,145,80]
sat = [129,129,16,21,145,144,3,2]
fail = push(19169)+[87]
def point(post, upper):
    x, y = (6,5) if post else (9,8)
    less = [16] if upper else [144,16]
    return ([dup(y),96,60,28,96,4,1,dup(y+1)]+([1] if upper else sat)
        +[dup(5),dup(5),2,dup(x+2),dup(3),1,dup(10),1,dup(6),2,dup(7),1]+sat
        +[2,96,27,2,dup(8),dup(x+2),2]+wide
        +[131,130]+less+[130,133,20,132,131]+less+[2,1,145,80,80])

def build():
    orig = code(ROOT/"ir/curve.runtime.hex")
    init = code(ROOT/"ir/curve.creation.hex")
    assert len(orig)==19173 and init[488:-24]==orig
    assert orig[7190:7197] == bytes([91,80,80]+load(1152))
    # Retain the loop cleanup, move the original return code to the end.
    stub = [91,80,80]+push(len(orig))+[86]
    guard = [91]+coin(load(320))+coin(load(352))+coin(load(320)+load(352)+[1,96,3,3])
    guard += load(384)+load(1152)+load(640)+load(992)
    for i in range(1,8):
        guard += [dup(i),96,24 if i==1 else 108,28]+fail
    guard += [129,21]+fail+[129,128,2,128]+wide
    for post in [False,True]:
        for upper in [False,True]:
            guard += point(post,upper)+fail
    guard += [80]*9
    new = orig[:7190]+bytes(stub)+orig[7197:]+bytes(guard)+orig[7193:7206]
    assert orig[7205]==86
    # Runtime end appears in the constructor jump and twice in CODECOPY/RETURN.
    end = bytes(push(len(new)+488))
    old = bytes(push(19661))
    assert init[484:487]==old and init[-24:].count(old)==2
    creation = init[:484].replace(bytes(push(len(init))),bytes(push(488+len(new)+24)))+end+bytes([86])+new+init[-24:].replace(old,end)
    for ext, image in [('creation',creation),('runtime',new)]:
        (HERE/f'curve.{ext}.hex').write_text("0x"+image.hex()+"\n")
    print("Curve runtime",len(new),"creation",len(creation),"extra",len(new)-len(orig))

def bench():
    sys.path.insert(0, str(ROOT/"dispatch"))
    sys.path.insert(0, str(ROOT/"curve"))
    import measure
    ref,_,strict = measure.images("curve")
    candidate = {k:(HERE/("curve."+k+".hex")).read_text().strip() for k in strict}
    measure.ROLES = ["original","strict","certified"]
    report = measure.curve([ref,strict,candidate])
    (HERE/"curve.gas.json").write_text(json.dumps(report,indent=2)+"\n")
    print([(v["runtime"]["bytes"],v["deploy"],v["successfulGas"],v["totalGas"])
           for v in report["variants"].values()])

if __name__ == "__main__":
    build()
    if "--bench" in sys.argv:
        bench()
