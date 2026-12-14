function exactIn(a, x, y) -> q { check(x) check(y) let n := times(a, 997) q := div(times(n, y), plus(times(x, 1000), n)) }
function exactOut(b, x, y) -> q { check(x) check(gt(y, b)) q := plus(div(times(times(x, b), 1000), times(sub(y, b), 997)), 1) }
