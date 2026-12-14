// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

// The same assets, direct LP slots and 10^36 supply bound as backend/liquidity.py.
contract Liquidity {
    address private constant A = address(30);
    address private constant B = address(40);
    uint256 private reserves;
    uint256 private shares;
    uint256 transient private locked;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Provided(address indexed lp, uint256 units, uint256 a, uint256 b);
    event Removed(address indexed lp, uint256 units, uint256 a, uint256 b);
    event Seed(address indexed lp, uint256 a, uint256 b);
    event Swap(address indexed sender, address indexed input, uint256 dx, uint256 dy);

    modifier open() {
        require(locked == 0);
        _;
    }

    function reservesA() external view open returns (uint256) { return uint128(reserves); }
    function reservesB() external view open returns (uint256) { return reserves >> 128; }
    function totalShares() external view open returns (uint256) { return shares; }

    function balanceOf(address lp) external view open returns (uint256) {
        return unitsOf(lp);
    }

    function unitsOf(address lp) private view returns (uint256 units) {
        assembly ("memory-safe") {
            units := sload(add(2, and(lp, 0xffffffffffffffffffffffffffffffffffffffff)))
        }
    }

    function setUnits(address lp, uint256 units) private {
        assembly ("memory-safe") {
            sstore(add(2, and(lp, 0xffffffffffffffffffffffffffffffffffffffff)), units)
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

    function seed(uint256 a, uint256 b) external open {
        require(shares == 0 && a > 0 && b > 0 && msg.sender != address(0) && msg.sender != address(this));
        locked = 1;
        collect(A, a);
        collect(B, b);
        uint256 packed = a | (b << 128);
        shares = a;
        reserves = packed;
        setUnits(msg.sender, a);
        emit Seed(msg.sender, a, b);
        locked = 0;
    }

    function provide(uint256 units, uint256 maxA, uint256 maxB) external open {
        unchecked {
            uint256 supply = shares;
            require(supply > 0 && units > 0 && units <= 1e36 - supply);
            require(msg.sender != address(0) && msg.sender != address(this));
            uint256 packed = reserves;
            uint256 a = (uint128(packed) * units + supply - 1) / supply;
            uint256 b = ((packed >> 128) * units + supply - 1) / supply;
            require(a <= maxA && b <= maxB);
            locked = 1;
            collect(A, a);
            collect(B, b);
            setUnits(msg.sender, unitsOf(msg.sender) + units);
            shares = supply + units;
            reserves = packed + (a | (b << 128));
            emit Provided(msg.sender, units, a, b);
            locked = 0;
        }
    }

    function remove(uint256 units, uint256 minA, uint256 minB) external open {
        unchecked {
            uint256 held = unitsOf(msg.sender);
            require(units > 0 && units <= held && msg.sender != address(0) && msg.sender != address(this));
            uint256 supply = shares;
            uint256 packed = reserves;
            uint256 a = uint128(packed) * units / supply;
            uint256 b = (packed >> 128) * units / supply;
            require(a >= minA && b >= minB && a + b > 0);
            locked = 1;
            payout(A, a);
            payout(B, b);
            setUnits(msg.sender, held - units);
            shares = supply - units;
            reserves = packed - (a | (b << 128));
            emit Removed(msg.sender, units, a, b);
            locked = 0;
        }
    }

    function transfer(address to, uint256 value) external open returns (bool) {
        unchecked {
            require(msg.sender != address(0) && to != address(0) && to != address(this));
            if (value != 0) {
                uint256 held = unitsOf(msg.sender);
                require(value <= held);
                if (to != msg.sender) {
                    setUnits(msg.sender, held - value);
                    setUnits(to, unitsOf(to) + value);
                }
            }
            emit Transfer(msg.sender, to, value);
            return true;
        }
    }

    function swapA(uint256 amount, uint256 minimum) external open returns (uint256) {
        return trade(A, amount, minimum, false);
    }

    function swapB(uint256 amount, uint256 minimum) external open returns (uint256) {
        return trade(B, amount, minimum, false);
    }

    function buyB(uint256 amount, uint256 maximum) external open returns (uint256) {
        return trade(A, amount, maximum, true);
    }

    function buyA(uint256 amount, uint256 maximum) external open returns (uint256) {
        return trade(B, amount, maximum, true);
    }

    function trade(address input, uint256 amount, uint256 limit, bool buy) private returns (uint256) {
        // The same 1e24 bound and arithmetic preconditions apply to both backends.
        unchecked {
            uint256 x = uint128(reserves);
            uint256 y = reserves >> 128;
            if (input == B) (x, y) = (y, x);
            require(x != 0 && msg.sender != address(this));
            uint256 dx;
            uint256 dy;
            if (buy) {
                dy = amount;
                require(dy > 0 && dy < y);
                dx = 1000 * x * dy / (997 * (y - dy)) + 1;
                require(dx <= limit);
            } else {
                dx = amount;
                require(limit > 0);
                uint256 net = 997 * (dx >> 161 == 0 ? dx : 1 << 161);
                dy = net * y / (1000 * x + net);
                require(dy >= limit);
            }
            locked = 1;
            collect(input, dx);
            payout(input == A ? B : A, dy);
            emit Swap(msg.sender, input, dx, dy);
            x += dx;
            y -= dy;
            reserves = input == A ? x | (y << 128) : y | (x << 128);
            locked = 0;
            return buy ? dx : dy;
        }
    }
}
