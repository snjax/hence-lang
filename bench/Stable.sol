// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// Same assets, packed storage, exact roots, Newton hints and token callbacks as backend/stable.py.
contract Stable {
    uint256 private constant SCALE = 1e12;
    uint256 private constant CAP = 1 << 241;
    address private constant A = address(30);
    address private constant B = address(40);
    address private constant C = address(50);
    uint256 transient private locked;

    event Seed(address indexed lp, uint256 shares);
    event Exchange(address indexed sender, address indexed input, address indexed output,
                   uint256 amount, uint256 paid, uint256 admin);

    modifier open() {
        require(locked == 0);
        _;
    }

    function coin(address token) private view returns (uint256 packed) {
        assembly ("memory-safe") { packed := sload(token) }
    }

    function set(address token, uint256 packed) private {
        assembly ("memory-safe") { sstore(token, packed) }
    }

    function genesis() private view returns (uint256 result) {
        assembly ("memory-safe") { result := sload(not(0)) }
    }

    function reserves(address token) external view open returns (uint256) { return uint128(coin(token)); }
    function adminFees(address token) external view open returns (uint256) { return coin(token) >> 128; }
    function totalShares() external view open returns (uint256) { return uint96(genesis()); }

    function seed(uint256 lots) external open {
        unchecked {
            require(genesis() == 0 && lots != 0 && msg.sender != address(this));
            locked = 1;
            require(lots <= type(uint256).max / SCALE);
            uint256 q = lots*SCALE;
            collect(A, q);
            collect(B, lots);
            collect(C, lots);
            set(A, q);
            set(B, q);
            set(C, q);
            assembly ("memory-safe") { sstore(not(0), or(shl(96, caller()), mul(q, 3))) }
            emit Seed(msg.sender, 3*q);
            locked = 0;
        }
    }

    function wide(uint256 a, uint256 b) private pure returns (uint256 low, uint256 high) {
        assembly ("memory-safe") {
            let mm := mulmod(a, b, not(0))
            low := mul(a, b)
            high := sub(sub(mm, low), lt(mm, low))
        }
    }

    function ge(uint256 l, uint256 h, uint256 l2, uint256 h2) private pure returns (bool) {
        return h > h2 || (h == h2 && l >= l2);
    }

    // EVM division is total. Only the disposable hints can hit a zero divisor.
    function div0(uint256 n, uint256 d) private pure returns (uint256 q) {
        assembly ("memory-safe") { q := div(n, d) }
    }

    function hintD(uint256 x, uint256 y, uint256 z) private pure returns (uint256) {
        unchecked {
            uint256 t = x+y+z;
            uint256 base = 6000*t;
            for (uint256 i; i < 10; ++i) {
                uint256 p = t*t/(3*x)*t/(3*y)*t/(3*z);
                uint256 n = div0((base+3*p)*t, 5999*t+4*p);
                if (n >= t) break;
                t = n;
            }
            return t+1;
        }
    }

    function testD(uint256 b, uint256 w, uint256 wh, uint256 t) private pure returns (bool) {
        unchecked {
            if (5999*t >= b) return true;
            uint256 rate = b-5999*t;
            (uint256 l, uint256 h) = wide(t*t, t*t);
            (uint256 r, uint256 rh) = wide(w, rate);
            return ge(l, h, r, rh + wh*rate);
        }
    }

    function solveD(uint256 x, uint256 y, uint256 z) private pure returns (uint256) {
        unchecked {
            (uint256 w, uint256 wh) = wide(27*x*y, z);
            uint256 lo;
            uint256 hi = 2*(x+y+z);
            uint256 s = 3000*hi;
            uint256 t = hintD(x,y,z);
            for (uint256 i; hi > lo+1; ++i) {
                if (i > 2 || t <= lo || t >= hi) t = (lo+hi)/2;
                if (testD(s,w,wh,t)) { hi = t; t--; }
                else { lo = t; t++; }
            }
            return hi;
        }
    }

    function hintY(uint256 u, uint256 y, uint256 z, uint256 d) private pure returns (uint256) {
        unchecked {
            uint256 p = d*d/(3*u)*d/(3*z)*d/3;
            uint256 t = y;
            for (uint256 i; i < 10; ++i) {
                uint256 n = div0(6000*t*t+p, 6000*(2*t+u+z)-5999*d);
                if (n >= t) break;
                t = n;
            }
            return t+1;
        }
    }

    function testY(uint256 u, uint256 z, uint256 d, uint256 l, uint256 h, uint256 t)
        private pure returns (bool) {
        unchecked {
            uint256 b = 6000*(u+t+z);
            if (b <= 5999*d) return false;
            uint256 rate = b-5999*d;
            if (u < 1 << 121) {
                (uint256 pl, uint256 ph) = wide(rate*t, 27*u*z);
                return ge(pl,ph,l,h);
            }
            return largeY(rate, 27*t*z, u, l, h);
        }
    }

    function largeY(uint256 rate, uint256 w, uint256 u, uint256 l, uint256 h)
        private pure returns (bool) {
        unchecked {
            (uint256 wl, uint256 wh) = wide(rate, w);
            (uint256 al, uint256 ah) = wide(wl, u);
            (uint256 bl, uint256 bh) = wide(wh, u);
            return bh != 0 || bl+ah < ah || ge(al, bl+ah, l,h);
        }
    }

    function solveY(uint256 u, uint256 y, uint256 z, uint256 d) private pure returns (uint256) {
        unchecked {
            (uint256 l, uint256 h) = wide(d*d,d*d);
            uint256 lo;
            uint256 hi = y;
            uint256 t = hintY(u,y,z,d);
            for (uint256 i; hi > lo+1; ++i) {
                if (i > 2 || t <= lo || t >= hi) t = (lo+hi)/2;
                if (testY(u,z,d,l,h,t)) { hi = t; t--; }
                else { lo = t; t++; }
            }
            return hi;
        }
    }

    function quote(uint256 x, uint256 y, uint256 z, uint256 n, uint256 step, uint256 unit)
        private pure returns (uint256 paid, uint256 admin) {
        unchecked {
            require(x != 0 && y != 0 && z != 0);
            uint256 v = n > (CAP-1)/step ? 1 : solveY(x+step*n,y,z,solveD(x,y,z));
            uint256 gross = y-v;
            uint256 fee = gross/2500;
            paid = (gross-fee)/unit;
            admin = fee/2/unit;
        }
    }

    function exchange(address input, address output, address third, uint256 n, uint256 minimum)
        private open returns (uint256 paid) {
        unchecked {
            require(n != 0 && minimum != 0 && msg.sender != address(this));
            uint256 step = input == A ? 1 : SCALE;
            uint256 unit = output == A ? 1 : SCALE;
            uint256 x = coin(input);
            uint256 y = coin(output);
            uint256 admin;
            (paid,admin) = quote(uint128(x), uint128(y), uint128(coin(third)), n, step, unit);
            require(paid >= minimum);
            locked = 1;
            collect(input,n);
            payout(output,paid);
            set(input,x+step*n);
            set(output,y+(admin << 128)-(paid+admin)*unit);
            emit Exchange(msg.sender,input,output,n,paid,admin);
            locked = 0;
        }
    }

    // Revert with empty data for a failed call, a malformed reply or false.
    function collect(address asset, uint256 amount) private {
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, 0x23b872dd)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), address())
            mstore(add(p, 96), amount)
            let ok := call(gas(), asset, 0, add(p, 28), 100, 0, 32)
            if or(iszero(ok), or(lt(returndatasize(), 32), xor(mload(0), 1))) { revert(0, 0) }
        }
    }

    function payout(address asset, uint256 amount) private {
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, 0xa9059cbb)
            mstore(add(p, 32), caller())
            mstore(add(p, 64), amount)
            let ok := call(gas(), asset, 0, add(p, 28), 68, 0, 32)
            if or(iszero(ok), or(lt(returndatasize(), 32), xor(mload(0), 1))) { revert(0, 0) }
        }
    }

    function swapAB(uint256 amount, uint256 minimum) external returns (uint256) {
        return exchange(A,B,C,amount,minimum);
    }
    function swapAC(uint256 amount, uint256 minimum) external returns (uint256) {
        return exchange(A,C,B,amount,minimum);
    }
    function swapBA(uint256 amount, uint256 minimum) external returns (uint256) {
        return exchange(B,A,C,amount,minimum);
    }
    function swapBC(uint256 amount, uint256 minimum) external returns (uint256) {
        return exchange(B,C,A,amount,minimum);
    }
    function swapCA(uint256 amount, uint256 minimum) external returns (uint256) {
        return exchange(C,A,B,amount,minimum);
    }
    function swapCB(uint256 amount, uint256 minimum) external returns (uint256) {
        return exchange(C,B,A,amount,minimum);
    }
}
