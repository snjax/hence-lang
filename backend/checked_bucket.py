"""Link checked methods into ordinary gated images before resolving labels.

This is an untrusted producer. The consumer starts from source, an explicit
layout and actual bytes and checks the entire prefix and selected method.
"""
from . import bucket, generate, pipeline


def emit(image, block, *, label, reject="reject", reply="reply", early=()):
    """Fall through from the end of Bucket.gate. Empty stack and memory."""
    image.emit(f"@{reply}")
    for i in reversed(range(block.arity)):
        image.emit(f"{4 + 32*i} LOAD")
    for op, k, other in early:
        if op == 0:
            image.emit(f"DUP{k+1} DUP{other+2} EQ @{reject} JUMPI")
        elif op == 1:
            image.emit(f"DUP{k+1} {other} SHR @{reject} JUMPI")
        else:
            raise ValueError("unsupported argument check")
    block.emit(image, label=label, reject=reject)


def exchange_body(image, name, following, block, *, label, near="done", early=()):
    """Replace one view and move it just after the shared return arm.

    Moving the body toward the front reduces kernel indexing cost. All other
    methods must remain reachable and all cross-references must still resolve.
    """
    src = image.source
    begin = src.index(name + ":")
    cutoff = src.index(name + ".body:", begin) + 1
    stop = src.index(following + ":", cutoff)
    new = generate.Image(source=src[begin:cutoff])
    emit(new, block, label=label, early=early)
    del src[begin:stop]
    here = src.index(near + ":")
    src[here:here] = new.source


def three_pool(details, layout, **options):
    """Specialize the 38-way candidate without changing its reference generator."""
    from . import three_pool as pool, three_math
    methods, events = pool.catalogue()
    name = "get_dy"
    tag, count, view = methods[name]
    if (details["selector"], details["arity"], details["viewOnly"]) != (tag, count, view):
        raise ValueError("expected view get_dy(int128,int128,uint256)")
    block = pipeline.compile_method(details, layout, **options)
    generate.OPS.setdefault("LOG1", 0xa1)
    tags = [v[0] for v in methods.values()]
    mode = bucket.choose(tags, False)
    stub = bucket.prefix(dict.fromkeys(tags, 0), None, mode, gate=True)
    image = generate.Image()
    image.emit("0 " * 56 + "reject: " + "0 " * (len(stub) - 56))
    pool.generate_body(image, methods, events)
    label = "linked." + name
    exchange_body(image, name, "get_dy_underlying", block, label=label, early=details["early"])
    three_math.emit_ramp(image)
    three_math.emit_quote(image)
    three_math.emit_d(image)
    three_math.emit_y(image)
    data = image.link()
    targets = {selector:image.labels[n] for n,(selector,_,_) in methods.items()}
    prefix = bucket.prefix(targets, None, mode, gate=True)
    if len(prefix) != len(stub) or len(data) > 24576:
        raise ValueError("invalid layout")
    plan = dict(plan=block.bind(image.labels, label=label), mode=mode, reply=image.labels["reply"],
                pcs=[targets[t] for t in tags])
    return prefix + data[len(stub):], plan
