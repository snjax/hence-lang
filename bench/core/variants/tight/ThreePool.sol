// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// The pool of examples/core/ThreePool.hence, written by hand for a gas comparison.
// Levels and balances are the exact solutions of the StableSwap equation, rounded as the
// specification rounds them: Newton's method guesses and a comparison of 512-bit products
// decides. Every reentry is refused, views included.
// Three choices make it cheaper than a translation field by field: the addresses and the last
// moment for kill_me are immutable, the reserves share one slot and the fees another, and all
// parameters of a trade share another. For the last one, ramp_A takes only times below 2^56.
contract ThreePool {
    uint256 private constant PARTS = 1e10;
    uint256 private constant CAP = 1e30;
    uint256 private constant SCALE = 1e12;
    uint256 private constant DAY = 86400;
    uint256 private constant LOW = type(uint128).max;

    address private immutable dai;
    address private immutable usdc;
    address private immutable usdt;
    address private immutable shares;
    uint256 private immutable killDeadline;

    uint256 private held;
    uint256 private owed;
    // startA:24 | endA:24 | feeRate:40 | adminShare:40 | startTime:56 | endTime:56 | killed:1
    uint256 private params;
    address private admin;
    // nextFee:40 | nextAdminShare:40 | feeDeadline
    uint256 private feeChange;
    // nextOwner:160 | ownerDeadline
    uint256 private ownerChange;
    uint256 transient private locked;

    event TokenExchange(address indexed buyer, int128 i, uint256 dx, int128 j, uint256 dy);
    event AddLiquidity(address indexed provider, uint256[3] amounts, uint256[3] fees, uint256 level, uint256 supply);
    event RemoveLiquidity(address indexed provider, uint256[3] amounts, uint256[3] fees, uint256 supply);
    event RemoveLiquidityOne(address indexed provider, uint256 burned, uint256 paid);
    event RemoveLiquidityImbalance(address indexed provider, uint256[3] amounts, uint256[3] fees, uint256 level, uint256 supply);
    event CommitNewAdmin(uint256 indexed deadline, address indexed admin);
    event NewAdmin(address indexed admin);
    event CommitNewFee(uint256 indexed deadline, uint256 fee, uint256 share);
    event NewFee(uint256 fee, uint256 share);
    event RampA(uint256 from, uint256 to, uint256 start, uint256 end);
    event StopRampA(uint256 A, uint256 time);

    modifier open() {
        require(locked == 0);
        _;
    }

    modifier owned() {
        require(locked == 0 && msg.sender == admin);
        _;
    }

    constructor(address owner_, address[3] memory tokens, address pool, uint256 a, uint256 rate, uint256 share) {
        require(a != 0 && a < 1e6 && rate <= 5e9 && share <= PARTS);
        require(tokens[0] != address(0) && tokens[1] != address(0) && tokens[2] != address(0));
        (dai, usdc, usdt, shares) = (tokens[0], tokens[1], tokens[2], pool);
        params = a | a << 24 | rate << 48 | share << 88;
        admin = owner_;
        killDeadline = block.timestamp + 60 * DAY;
    }

    function token(uint256 k) private view returns (address) { return k == 0 ? dai : k == 1 ? usdc : usdt; }
    // dai:100 | usdc:60 | usdt:60, for the reserves and for the fees.
    function at(uint256 k) private pure returns (uint256) { return k == 0 ? 0 : k == 1 ? 100 : 160; }
    function mask(uint256 k) private pure returns (uint256) { return k == 0 ? (1 << 100) - 1 : (1 << 60) - 1; }
    function part(uint256 packed, uint256 k) private pure returns (uint256) { return packed >> at(k) & mask(k); }
    function unit(uint256 k) private pure returns (uint256) { return k == 0 ? 1 : SCALE; }
    function distance(uint256 a, uint256 b) private pure returns (uint256) { unchecked { return a < b ? b - a : a - b; } }
    function excess(uint256 a, uint256 b) private pure returns (uint256) { unchecked { return b < a ? a - b : 0; } }

    // ---- Calls. A failed call, a malformed answer or false reverts without data.

    function check(bool ok) private pure {
        assembly ("memory-safe") {
            if or(iszero(ok), or(lt(returndatasize(), 32), xor(mload(0), 1))) { revert(0, 0) }
        }
    }

    function collect(address asset, uint256 amount) private {
        bool ok;
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, 0x23b872dd)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), address())
            mstore(add(p, 96), amount)
            ok := call(gas(), asset, 0, add(p, 28), 100, 0, 32)
        }
        check(ok);
    }

    // transfer, mint and burnFrom have the same arguments.
    function order(address asset, uint256 selector, uint256 amount) private {
        bool ok;
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, selector)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), amount)
            ok := call(gas(), asset, 0, add(p, 28), 68, 0, 32)
        }
        check(ok);
    }

    function pay(uint256 k, uint256 amount) private { order(token(k), 0xa9059cbb, amount); }

    function issued() private view returns (uint256 result) {
        address asset = shares;
        assembly ("memory-safe") {
            mstore(0, 0x18160ddd)
            let ok := staticcall(gas(), asset, 28, 4, 0, 32)
            if or(iszero(ok), lt(returndatasize(), 32)) { revert(0, 0) }
            result := mload(0)
        }
    }

    // ---- The curve: D^4 = (3 a (x + y + z) - (3 a - 1) D) 27 x y z

    function wide(uint256 a, uint256 b) private pure returns (uint256 low, uint256 high) {
        assembly ("memory-safe") {
            let mm := mulmod(a, b, not(0))
            low := mul(a, b)
            high := sub(sub(mm, low), lt(mm, low))
        }
    }

    // Only a guess can meet a zero divisor or an overflow.
    function div0(uint256 n, uint256 d) private pure returns (uint256 q) {
        assembly ("memory-safe") { q := div(n, d) }
    }

    function atLeast(uint256 l, uint256 h, uint256 l2, uint256 h2, bool strictly) private pure returns (bool) {
        return h == h2 ? (strictly ? l > l2 : l >= l2) : h > h2;
    }

    // Whether d is not below the level, or strictly above it. The product of the balances is w, wh.
    function above(uint256 b, uint256 slope, uint256 w, uint256 wh, uint256 d, bool strictly) private pure returns (bool) {
        unchecked {
            uint256 falling = slope * d;
            if (falling >= b) return true;
            b -= falling;
            (d, slope) = wide(d * d, d * d);
            (uint256 r, uint256 rh) = wide(w, b);
            return atLeast(d, slope, r, rh + wh * b, strictly);
        }
    }

    // The level of three balances, up to the next whole unit or down.
    function level(uint256 x, uint256 y, uint256 z, uint256 a, bool up) private pure returns (uint256 d) {
        unchecked {
            if (x == 0 || y == 0 || z == 0) return 0;
            d = x + y + z;
            a *= 3;
            uint256 b = a * d;
            for (uint256 i; i < 32; ++i) {
                uint256 p = d * d / (3 * x) * d / (3 * y) * d / (3 * z);
                uint256 n = div0((b + 3 * p) * d, (a - 1) * d + 4 * p);
                if (n >= d) break;
                d = n;
            }
            (uint256 w, uint256 wh) = wide(27 * x * y, z);
            d = first(b, a - 1, w, wh, d, !up);
            if (!up) --d;
        }
    }

    // The smallest number that `above` accepts. The search starts at hi.
    function first(uint256 b, uint256 slope, uint256 w, uint256 wh, uint256 hi, bool strictly) private pure returns (uint256) {
        unchecked {
            uint256 lo = hi;
            uint256 step = 1;
            if (above(b, slope, w, wh, hi, strictly)) {
                while (above(b, slope, w, wh, lo = hi > step ? hi - step : 0, strictly)) (hi, step) = (lo, 2 * step);
            } else {
                while (!above(b, slope, w, wh, hi = lo + step, strictly)) (lo, step) = (hi, 2 * step);
            }
            while (hi - lo > 1) {
                uint256 m = (lo + hi) / 2;
                if (above(b, slope, w, wh, m, strictly)) hi = m;
                else lo = m;
            }
            return hi;
        }
    }

    // Whether a balance t reaches the level d, where l and h are d^4, q is 27 times the product
    // of the other two balances and base + slope * t is what multiplies q * t.
    function reaches(uint256 q, uint256 base, uint256 slope, uint256 l, uint256 h, uint256 t) private pure returns (bool) {
        unchecked {
            uint256 rate = base + slope * t;
            if (rate == 0 || rate >> 255 != 0) return false;
            (uint256 r, uint256 rh) = wide(rate * t, q);
            return atLeast(r, rh, l, h, false);
        }
    }

    function guess(uint256 u, uint256 z, uint256 t, uint256 slope, uint256 d) private pure returns (uint256) {
        unchecked {
            uint256 p = d * d / (3 * u) * d / (3 * z) * d / 3;
            uint256 c = slope * (u + z) + d - slope * d;
            for (uint256 i; i < 32; ++i) {
                uint256 n = div0(slope * t * t + p, 2 * slope * t + c);
                if (n >= t) break;
                t = n;
            }
            return t;
        }
    }

    // The smallest balance next to u and z that reaches the level d. The search starts at t.
    function balance(uint256 u, uint256 z, uint256 t, uint256 a, uint256 d) private pure returns (uint256) {
        unchecked {
            require(u != 0 && z != 0 && d != 0 && t != 0);
            a *= 3;
            (uint256 l, uint256 h) = wide(d * d, d * d);
            return search(27 * u * z, a * (u + z) + d - a * d, a, l, h, guess(u, z, t, a, d));
        }
    }

    function search(uint256 q, uint256 base, uint256 slope, uint256 l, uint256 h, uint256 hi) private pure returns (uint256) {
        unchecked {
            uint256 lo = hi;
            uint256 step = 1;
            if (reaches(q, base, slope, l, h, hi)) {
                while (reaches(q, base, slope, l, h, lo = hi > step ? hi - step : 0)) (hi, step) = (lo, 2 * step);
            } else {
                while (!reaches(q, base, slope, l, h, hi = lo + step)) (lo, step) = (hi, 2 * step);
            }
            while (hi - lo > 1) {
                uint256 m = (lo + hi) / 2;
                if (reaches(q, base, slope, l, h, m)) hi = m;
                else lo = m;
            }
            return hi;
        }
    }

    function amplification(uint256 all) private view returns (uint256) {
        unchecked {
            uint256 end = all >> 184 & 0xffffffffffffff;
            uint256 from = all & 0xffffff;
            uint256 to = all >> 24 & 0xffffff;
            if (block.timestamp >= end) return to;
            uint256 start = all >> 128 & 0xffffffffffffff;
            uint256 moved = distance(from, to) * (block.timestamp - start) / (end - start);
            return from < to ? from + moved : from - moved;
        }
    }

    // ---- Trading

    // How much of y the level releases when x grows by `added`.
    function released(uint256 x, uint256 y, uint256 z, uint256 a, uint256 added) private pure returns (uint256) {
        unchecked { return excess(y, balance(x + added, z, y, a, level(x, y, z, a, true))); }
    }

    function price(uint256 i, uint256 j, uint256 amount, uint256 all) private view
        returns (uint256 paid, uint256 kept, uint256 packed)
    {
        unchecked {
            require(i < 3 && j < 3 && i != j && amount <= CAP);
            packed = held;
            uint256 z = 3 - i - j;
            z = part(packed, z) * unit(z);
            uint256 packedIn = part(packed, i);
            uint256 packedOut = part(packed, j);
            require(packedIn != 0 && packedOut != 0 && z != 0);
            require((packedIn + part(owed, i) + amount) * unit(i) <= CAP);
            i = unit(i);
            j = unit(j);
            uint256 gross = released(packedIn * i, packedOut * j, z, amplification(all), amount * i);
            uint256 fee = gross * (all >> 48 & 0xffffffffff) / PARTS;
            paid = (gross - fee) / j;
            kept = fee * (all >> 88 & 0xffffffffff) / PARTS / j;
        }
    }

    function index(int128 i) private pure returns (uint256) { return uint256(int256(i)); }

    function get_dy(int128 i, int128 j, uint256 dx) external view open returns (uint256 paid) {
        (paid,,) = price(index(i), index(j), dx, params);
    }

    function exchange(int128 i, int128 j, uint256 dx, uint256 minimum) external open {
        unchecked {
            uint256 all = params;
            require(all >> 240 == 0);
            (uint256 paid, uint256 kept, uint256 packed) = price(index(i), index(j), dx, all);
            require(paid >= minimum, "Exchange resulted in fewer coins than expected");
            locked = 1;
            collect(token(index(i)), dx);
            pay(index(j), paid);
            held = packed + (dx << at(index(i))) - ((paid + kept) << at(index(j)));
            if (kept != 0) owed += kept << at(index(j));
            emit TokenExchange(msg.sender, i, dx, j, paid);
            locked = 0;
        }
    }

    // ---- Liquidity

    function read() private view returns (uint256[3] memory x, uint256[3] memory accrued) {
        (uint256 packed, uint256 due) = (held, owed);
        for (uint256 k; k < 3; ) {
            x[k] = part(packed, k);
            accrued[k] = part(due, k);
            unchecked { ++k; }
        }
    }

    function levelOf(uint256[3] memory x, uint256 a, bool up) private pure returns (uint256) {
        unchecked { return level(x[0], x[1] * SCALE, x[2] * SCALE, a, up); }
    }

    // Fees on the distance from balance, and the level that is left after them.
    function charge(uint256[3] memory x, uint256[3] memory next, uint256 before, uint256 ideal, uint256 all, string memory uneven)
        private pure returns (uint256[3] memory fees)
    {
        unchecked {
            uint256 rate = (all >> 48 & 0xffffffffff) * 3 / 8;
            for (uint256 k; k < 3; ++k) {
                fees[k] = distance(x[k] * ideal / before, next[k]) * rate / PARTS;
                require(fees[k] < next[k], uneven);
            }
        }
    }

    // Keep the share of the administrator out of the reserves.
    function settle(uint256[3] memory next, uint256[3] memory accrued, uint256[3] memory fees, uint256 all) private {
        unchecked {
            uint256 packed;
            uint256 due;
            uint256 share = all >> 88 & 0xffffffffff;
            for (uint256 k; k < 3; ++k) {
                uint256 kept = fees[k] * share / PARTS;
                packed |= (next[k] - kept) << at(k);
                due |= (accrued[k] + kept) << at(k);
            }
            (held, owed) = (packed, due);
        }
    }

    function less(uint256[3] memory x, uint256[3] memory fees) private pure returns (uint256[3] memory) {
        unchecked { return [x[0] - fees[0], x[1] - fees[1], x[2] - fees[2]]; }
    }

    function add_liquidity(uint256[3] calldata amounts, uint256 minimum) external open {
        unchecked {
            uint256 all = params;
            require(all >> 240 == 0);
            uint256 supply = issued();
            (uint256[3] memory x, uint256[3] memory accrued) = read();
            uint256[3] memory next;
            for (uint256 k; k < 3; ++k) {
                require(amounts[k] <= CAP);
                next[k] = x[k] + amounts[k];
                require(next[k] != 0 && (next[k] + accrued[k]) * unit(k) <= CAP);
            }
            uint256 a = amplification(all);
            uint256 before = levelOf(x, a, true);
            uint256 ideal = levelOf(next, a, false);
            uint256[3] memory fees;
            uint256 minted = ideal;
            if (supply == 0) {
                require(before < ideal, "The deposit is too small");
            } else {
                require(before != 0);
                fees = charge(x, next, before, ideal, all, "The deposit is too uneven");
                uint256 rest = levelOf(less(next, fees), a, false);
                require(before < rest, "The deposit is too small");
                minted = supply * (rest - before) / before;
            }
            require(minted >= minimum, "Slippage screwed you");
            locked = 1;
            for (uint256 k; k < 3; ++k) if (amounts[k] != 0) collect(token(k), amounts[k]);
            order(shares, 0x40c10f19, minted);
            settle(next, accrued, fees, all);
            emit AddLiquidity(msg.sender, amounts, fees, ideal, supply + minted);
            locked = 0;
        }
    }

    function remove_liquidity(uint256 burned, uint256[3] calldata minima) external open {
        unchecked {
            uint256 supply = issued();
            require(burned <= supply && supply != 0);
            uint256 packed = held;
            uint256 rest;
            uint256[3] memory amounts;
            for (uint256 k; k < 3; ++k) {
                amounts[k] = part(packed, k) * burned / supply;
                require(amounts[k] >= minima[k], "Withdrawal resulted in fewer coins than expected");
            }
            locked = 1;
            order(shares, 0x79cc6790, burned);
            for (uint256 k; k < 3; ++k) {
                pay(k, amounts[k]);
                rest |= (part(packed, k) - amounts[k]) << at(k);
            }
            held = rest;
            uint256[3] memory none;
            emit RemoveLiquidity(msg.sender, amounts, none, supply - burned);
            locked = 0;
        }
    }

    function remove_liquidity_imbalance(uint256[3] calldata amounts, uint256 maximum) external open {
        unchecked {
            uint256 all = params;
            require(all >> 240 == 0);
            uint256 supply = issued();
            (uint256[3] memory x, uint256[3] memory accrued) = read();
            uint256[3] memory next;
            for (uint256 k; k < 3; ++k) {
                require(amounts[k] < x[k]);
                next[k] = x[k] - amounts[k];
            }
            uint256 a = amplification(all);
            uint256 before = levelOf(x, a, true);
            uint256 ideal = levelOf(next, a, false);
            uint256[3] memory fees = charge(x, next, before, ideal, all, "The withdrawal is too uneven");
            uint256 burned = (supply * (before - levelOf(less(next, fees), a, false)) + before - 1) / before;
            require(burned != 0 && burned <= maximum, "Slippage screwed you");
            require(burned < supply, "The last share leaves with remove_liquidity");
            locked = 1;
            order(shares, 0x79cc6790, burned);
            for (uint256 k; k < 3; ++k) if (amounts[k] != 0) pay(k, amounts[k]);
            settle(next, accrued, fees, all);
            emit RemoveLiquidityImbalance(msg.sender, amounts, fees, ideal, supply - burned);
            locked = 0;
        }
    }

    function withdrawal(uint256 burned, uint256 i, uint256 all) private view returns (uint256 paid, uint256 fee, uint256 packed) {
        unchecked {
            require(i < 3);
            packed = held;
            uint256 j = i == 0 ? 1 : 0;
            (paid, fee) = leave(
                burned,
                part(packed, i) * unit(i),
                part(packed, j) * unit(j),
                part(packed, 3 - i - j) * unit(3 - i - j),
                all
            );
            paid /= unit(i);
            fee /= unit(i);
            require(paid <= fee);
            fee -= paid;
        }
    }

    // What leaves the balance x in total, and without a fee.
    function leave(uint256 burned, uint256 x, uint256 u, uint256 z, uint256 all) private view returns (uint256 paid, uint256 whole) {
        unchecked {
            uint256 a = amplification(all);
            uint256 before = level(x, u, z, a, true);
            uint256 rest = remaining(burned, before);
            uint256 y = balance(u, z, x, a, rest);
            all = (all >> 48 & 0xffffffffff) * 3 / 8;
            whole = excess(x, y);
            x = reduced(x, y, rest, before, all);
            u = reduced(u, u, rest, before, all);
            z = reduced(z, z, rest, before, all);
            paid = excess(x, balance(u, z, x, a, rest));
        }
    }

    function remaining(uint256 burned, uint256 before) private view returns (uint256) {
        unchecked {
            uint256 supply = issued();
            require(burned < supply, "The last share leaves with remove_liquidity");
            require(before != 0);
            return (before * (supply - burned) + supply - 1) / supply;
        }
    }

    function reduced(uint256 x, uint256 ideal, uint256 rest, uint256 before, uint256 rate) private pure returns (uint256) {
        unchecked { return x - distance(x * rest / before, ideal) * rate / PARTS; }
    }

    function calc_withdraw_one_coin(uint256 burned, int128 i) external view open returns (uint256 paid) {
        (paid,,) = withdrawal(burned, index(i), params);
    }

    function remove_liquidity_one_coin(uint256 burned, int128 i, uint256 minimum) external open {
        unchecked {
            uint256 all = params;
            require(all >> 240 == 0);
            (uint256 paid, uint256 fee, uint256 packed) = withdrawal(burned, index(i), all);
            require(paid >= minimum, "Not enough coins removed");
            uint256 kept = fee * (all >> 88 & 0xffffffffff) / PARTS;
            locked = 1;
            order(shares, 0x79cc6790, burned);
            pay(index(i), paid);
            held = packed - ((paid + kept) << at(index(i)));
            if (kept != 0) owed += kept << at(index(i));
            emit RemoveLiquidityOne(msg.sender, burned, paid);
            locked = 0;
        }
    }

    // ---- Quotes

    function get_virtual_price() external view open returns (uint256) {
        (uint256[3] memory x,) = read();
        uint256 supply = issued();
        require(supply != 0);
        unchecked { return levelOf(x, amplification(params), false) * 1e18 / supply; }
    }

    function calc_token_amount(uint256[3] calldata amounts, bool deposit) external view open returns (uint256) {
        unchecked {
            (uint256[3] memory x, uint256[3] memory accrued) = read();
            uint256 a = amplification(params);
            uint256 before = levelOf(x, a, false);
            for (uint256 k; k < 3; ++k) {
                require(amounts[k] <= (deposit ? CAP : x[k]));
                x[k] = deposit ? x[k] + amounts[k] : x[k] - amounts[k];
                require((x[k] + accrued[k]) * unit(k) <= CAP);
            }
            require(before != 0);
            return distance(before, levelOf(x, a, false)) * issued() / before;
        }
    }

    // ---- Administration

    function ramp_A(uint256 target, uint256 until) external owned {
        unchecked {
            uint256 all = params;
            require(block.timestamp >= (all >> 128 & 0xffffffffffffff) + DAY && until >= block.timestamp + DAY && until >> 56 == 0);
            uint256 a = amplification(all);
            require(target != 0 && target < 1e6 && target <= 10 * a && a <= 10 * target);
            params = a | target << 24 | (all >> 48 & 0xffffffffffffffffffff) << 48 | block.timestamp << 128 | until << 184 | all >> 240 << 240;
            emit RampA(a, target, block.timestamp, until);
        }
    }

    function stop_ramp_A() external owned {
        uint256 all = params;
        uint256 a = amplification(all);
        params = a | a << 24 | (all >> 48 & 0xffffffffffffffffffff) << 48 | block.timestamp << 128 | block.timestamp << 184 | all >> 240 << 240;
        emit StopRampA(a, block.timestamp);
    }

    function commit_new_fee(uint256 rate, uint256 share) external owned {
        unchecked {
            require(feeChange >> 80 == 0 && rate <= 5e9 && share <= PARTS);
            uint256 deadline = block.timestamp + 3 * DAY;
            feeChange = rate | share << 40 | deadline << 80;
            emit CommitNewFee(deadline, rate, share);
        }
    }

    function apply_new_fee() external owned {
        uint256 change = feeChange;
        require(change >> 80 != 0 && change >> 80 <= block.timestamp);
        change &= 0xffffffffffffffffffff;
        feeChange = change;
        params = params & ~uint256(0xffffffffffffffffffff << 48) | change << 48;
        emit NewFee(change & 0xffffffffff, change >> 40);
    }

    function revert_new_parameters() external owned { feeChange &= 0xffffffffffffffffffff; }

    function commit_transfer_ownership(address next) external owned {
        unchecked {
            require(ownerChange >> 160 == 0);
            uint256 deadline = block.timestamp + 3 * DAY;
            ownerChange = uint160(next) | deadline << 160;
            emit CommitNewAdmin(deadline, next);
        }
    }

    function apply_transfer_ownership() external owned {
        uint256 change = ownerChange;
        require(change >> 160 != 0 && change >> 160 <= block.timestamp);
        ownerChange = uint160(change);
        admin = address(uint160(change));
        emit NewAdmin(address(uint160(change)));
    }

    function revert_transfer_ownership() external owned { ownerChange = uint160(ownerChange); }

    function withdraw_admin_fees() external owned {
        locked = 1;
        uint256 due = owed;
        owed = 0;
        for (uint256 k; k < 3; ) {
            if (part(due, k) != 0) pay(k, part(due, k));
            unchecked { ++k; }
        }
        locked = 0;
    }

    function donate_admin_fees() external owned {
        unchecked {
            held += owed;
            owed = 0;
        }
    }

    function kill_me() external owned {
        require(block.timestamp < killDeadline);
        params |= 1 << 240;
    }

    function unkill_me() external owned { params &= ~uint256(1 << 240); }

    // ---- Views

    function coins(uint256 k) external view open returns (address) { require(k < 3); return token(k); }
    function balances(uint256 k) external view open returns (uint256) { require(k < 3); return part(held, k); }
    function admin_balances(uint256 k) external view open returns (uint256) { require(k < 3); return part(owed, k); }
    function A() external view open returns (uint256) { return amplification(params); }
    function initial_A() external view open returns (uint256) { return params & 0xffffff; }
    function future_A() external view open returns (uint256) { return params >> 24 & 0xffffff; }
    function initial_A_time() external view open returns (uint256) { return params >> 128 & 0xffffffffffffff; }
    function future_A_time() external view open returns (uint256) { return params >> 184 & 0xffffffffffffff; }
    function fee() external view open returns (uint256) { return params >> 48 & 0xffffffffff; }
    function admin_fee() external view open returns (uint256) { return params >> 88 & 0xffffffffff; }
    function owner() external view open returns (address) { return admin; }
    function future_fee() external view open returns (uint256) { return feeChange & 0xffffffffff; }
    function future_admin_fee() external view open returns (uint256) { return feeChange >> 40 & 0xffffffffff; }
    function admin_actions_deadline() external view open returns (uint256) { return feeChange >> 80; }
    function future_owner() external view open returns (address) { return address(uint160(ownerChange)); }
    function transfer_ownership_deadline() external view open returns (uint256) { return ownerChange >> 160; }
}
