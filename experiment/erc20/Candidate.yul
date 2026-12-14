// SPDX-License-Identifier: MIT
object "FixedToken" {
    code {
        if iszero(caller()) {
            mstore(0, 0xec442f05)
            revert(28, 36)
        }
        mstore(0, caller())
        sstore(keccak256(0, 64), 1000000000000000000000000)
        mstore(0, 1000000000000000000000000)
        log3(0, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, 0, caller())
        datacopy(0, dataoffset("Runtime"), datasize("Runtime"))
        return(0, datasize("Runtime"))
    }
    object "Runtime" {
        code {
            function requireSize(n) {
                if lt(calldatasize(), n) { revert(0, 0) }
            }
            function addressAt(i) -> a {
                a := calldataload(i)
                if shr(160, a) { revert(0, 0) }
            }
            function rejectAddress(selector) {
                mstore(0, selector)
                mstore(32, 0)
                revert(28, 36)
            }
            function insufficient(selector, account, available, needed) {
                mstore(0, selector)
                mstore(32, account)
                mstore(64, available)
                mstore(96, needed)
                revert(28, 100)
            }
            function result(v) {
                mstore(0, v)
                return(0, 32)
            }
            function balanceSlot(a) -> key {
                mstore(0, a)
                mstore(32, 0)
                key := keccak256(0, 64)
            }
            function allowanceSlot(owner, spender) -> key {
                mstore(0, owner)
                mstore(32, 1)
                mstore(32, keccak256(0, 64))
                mstore(0, spender)
                key := keccak256(0, 64)
            }
            function move(from, to, amount) {
                if iszero(to) { rejectAddress(0xec442f05) }
                if amount {
                    let src := balanceSlot(from)
                    let funds := sload(src)
                    if lt(funds, amount) { insufficient(0xe450d38c, from, funds, amount) }
                    // При from == to проверили баланс, обе записи лишние.
                    if xor(from, to) {
                        sstore(src, sub(funds, amount))
                        mstore(0, to)
                        let dest := keccak256(0, 64)
                        sstore(dest, add(sload(dest), amount))
                    }
                }
                mstore(0, amount)
                log3(0, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, from, to)
                result(1)
            }
            if callvalue() { revert(0, 0) }
            // Селекторы всех методов оканчиваются ненулевым байтом.
            switch shr(224, calldataload(0))
            case 0xa9059cbb {
                requireSize(68)
                let to := addressAt(4)
                if iszero(caller()) { rejectAddress(0x96c6fd1e) }
                move(caller(), to, calldataload(36))
            }
            case 0x23b872dd {
                requireSize(100)
                let from := addressAt(4)
                let to := addressAt(36)
                let amount := calldataload(68)
                // Для адреса 0 разрешение всегда равно нулю.
                switch amount
                case 0 {
                    if iszero(from) { rejectAddress(0xe602df05) }
                    if iszero(caller()) { rejectAddress(0x94280d62) }
                }
                default {
                    let key := allowanceSlot(from, caller())
                    let limit := sload(key)
                    if lt(limit, amount) {
                        insufficient(0xfb8f41b2, caller(), limit, amount)
                    }
                    if not(limit) { sstore(key, sub(limit, amount)) }
                }
                move(from, to, amount)
            }
            case 0x095ea7b3 {
                requireSize(68)
                let spender := addressAt(4)
                let amount := calldataload(36)
                if iszero(caller()) { rejectAddress(0xe602df05) }
                if iszero(spender) { rejectAddress(0x94280d62) }
                sstore(allowanceSlot(caller(), spender), amount)
                mstore(0, amount)
                log3(0, 32, 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, caller(), spender)
                result(1)
            }
            case 0x70a08231 {
                requireSize(36)
                result(sload(balanceSlot(addressAt(4))))
            }
            case 0xdd62ed3e {
                requireSize(68)
                result(sload(allowanceSlot(addressAt(4), addressAt(36))))
            }
            case 0x18160ddd { result(1000000000000000000000000) }
            case 0x313ce567 { result(18) }
            case 0x06fdde03 { mstore(0, 32) mstore(32, 12) mstore(64, 0x466f726d616c20546f6b656e0000000000000000000000000000000000000000) return(0, 96) }
            case 0x95d89b41 { mstore(0, 32) mstore(32, 3) mstore(64, 0x464d540000000000000000000000000000000000000000000000000000000000) return(0, 96) }
            default { revert(0, 0) }
        }
    }
}
