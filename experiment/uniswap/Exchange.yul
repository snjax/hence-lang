// SPDX-License-Identifier: GPL-3.0-only
// Adapted from Uniswap/v1-contracts, see upstream/uniswap_exchange.vy.
// Memory [0..160) is scratch space. Slots and mapping key order match V1.
object "Exchange" {
    code {
        datacopy(0, dataoffset("Runtime"), datasize("Runtime"))
        return(0, datasize("Runtime"))
    }
    object "Runtime" {
      code {
        function check(x) { if iszero(x) { revert(0, 0) } }
        function nonpayable() { if callvalue() { revert(0, 0) } }
        function answer(x) { mstore(0, x) return(0, 32) }
        function addr(offset) -> a {
            a := calldataload(offset)
            if shr(160, a) { revert(0, 0) }
        }
        function destination(offset) -> a {
            a := addr(offset)
            check(a)
            if eq(a, address()) { revert(0, 0) }
        }
        function plus(x, y) -> z {
            z := add(x, y)
            if lt(z, x) { revert(0, 0) }
        }
        function minus(x, y) -> z {
            if lt(x, y) { revert(0, 0) }
            z := sub(x, y)
        }
        function times(x, y) -> z {
            z := mul(x, y)
            if and(iszero(iszero(x)), iszero(eq(div(z, x), y))) { revert(0, 0) }
        }

        function exactIn(a, x, y) -> q { check(x) check(y) let n := times(a, 997) q := div(times(n, y), plus(times(x, 1000), n)) }
        function exactOut(b, x, y) -> q { check(x) check(gt(y, b)) q := plus(div(times(times(x, b), 1000), times(sub(y, b), 997)), 1) }

        // Vyper V1 hashes the root before the key, including for nested maps.
        function slot(root, key) -> p {
            mstore(0, root)
            mstore(32, key)
            p := keccak256(0, 64)
        }
        function approved(owner, spender) -> p { p := slot(slot(5, owner), spender) }
        function transferLog(owner, to, n) {
            mstore(0, n)
            log3(0, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, owner, to)
        }
        function move(owner, to, n) {
            let fromSlot := slot(4, owner)
            let debited := minus(sload(fromSlot), n)
            if iszero(eq(owner, to)) {
                sstore(fromSlot, debited)
                let toSlot := slot(4, to)
                sstore(toSlot, plus(sload(toSlot), n))
            }
            transferLog(owner, to, n)
        }
        function setup(t) {
            nonpayable()
            check(t)
            if or(sload(6), sload(7)) { revert(0, 0) }
            sstore(7, caller())
            sstore(6, t)
            sstore(0, "Uniswap V1")
            sstore(1, "UNI-V1")
            sstore(2, 18)
        }

        // Match the old compiler's zero-initialised 32-byte return buffers.
        function externalContract(target) {
            check(extcodesize(target))
            if eq(target, address()) { revert(0, 0) }
        }
        function read(target, sig, arg) -> out {
            externalContract(target)
            mstore(0, sig)
            mstore(32, arg)
            mstore(64, 0)
            check(staticcall(gas(), target, 28, 36, 64, 32))
            out := mload(64)
        }
        function reserves(t) -> y { y := read(t, 0x70a08231, address()) }
        function lookup(t) -> pool { pool := read(sload(7), 0x06f2bf62, t) }
        function peer(t) -> pool { nonpayable() pool := lookup(t) }
        function invoke(target, sig, a, b, c, len, value) -> out {
            externalContract(target)
            mstore(0, sig)
            mstore(32, a)
            mstore(64, b)
            mstore(96, c)
            mstore(128, 0)
            check(call(gas(), target, value, 28, len, 128, 32))
            out := mload(128)
        }
        function deposit(t, n) { check(invoke(t, 0x23b872dd, caller(), address(), n, 100, 0)) }
        function pay(t, to, n) { check(invoke(t, 0xa9059cbb, to, n, 0, 68, 0)) }
        function send(to, amount) { check(call(0, to, amount, 0, 0, 0, 0)) }
        function soldTokens(n, eth) {
            log4(0, 0, 0x7f4091b46c33e918a0f3aa42307641d17bb67029427a5369e54b353984238705, caller(), n, eth)
        }
        function boughtTokens(eth, n) {
            log4(0, 0, 0xcd60aa75dea3072fbc07ae6d7d856b5dc5f4eee88854f5b4abf7b680ef8bc50f, caller(), eth, n)
        }

        function addLiquidity() {
            let minLP := calldataload(4)
            let tokens := calldataload(36)
            check(gt(calldataload(68), timestamp()))
            check(tokens)
            check(callvalue())
            let t := sload(6)
            let supply := sload(3)
            let shares := 0
            let account := slot(4, caller())
            switch supply
            case 0 {
                check(sload(7))
                check(t)
                if lt(callvalue(), 1000000000) { revert(0, 0) }
                check(eq(lookup(t), address()))
                shares := selfbalance()
                sstore(3, shares)
                sstore(account, shares)
            }
            default {
                check(minLP)
                let x := sub(selfbalance(), callvalue())
                check(x)
                let needed := plus(div(times(callvalue(), reserves(t)), x), 1)
                shares := div(times(callvalue(), supply), x)
                if or(gt(needed, tokens), lt(shares, minLP)) { revert(0, 0) }
                tokens := needed
                sstore(account, plus(sload(account), shares))
                sstore(3, plus(supply, shares))
            }
            deposit(t, tokens)
            log4(0, 0, 0x06239653922ac7bea6aa2b19dc486b9361821d37712eb796adfd38d81de278ca, caller(), callvalue(), tokens)
            transferLog(0, caller(), shares)
            answer(shares)
        }
        function removeLiquidity() {
            nonpayable()
            let shares := calldataload(4)
            let minETH := calldataload(36)
            let minTokens := calldataload(68)
            check(shares)
            check(gt(calldataload(100), timestamp()))
            check(minETH)
            check(minTokens)
            let supply := sload(3)
            check(supply)
            let t := sload(6)
            let y := reserves(t)
            let eth := div(times(shares, selfbalance()), supply)
            let tokens := div(times(shares, y), supply)
            if or(lt(eth, minETH), lt(tokens, minTokens)) { revert(0, 0) }
            let account := slot(4, caller())
            sstore(account, minus(sload(account), shares))
            sstore(3, minus(supply, shares))
            send(caller(), eth)
            pay(t, caller(), tokens)
            log4(0, 0, 0x0fbf06c058b90cb038a618f8c2acbf6145f8b3570fd1fa56abb8f0f3f05b36e8, caller(), eth, tokens)
            transferLog(caller(), 0, shares)
            mstore(0, eth)
            mstore(32, tokens)
            return(0, 64)
        }

        function timely(deadline) { if lt(deadline, timestamp()) { revert(0, 0) } }
        function ethInput(minTokens, deadline, to) -> bought {
            timely(deadline)
            check(callvalue())
            check(minTokens)
            let t := sload(6)
            bought := exactIn(callvalue(), sub(selfbalance(), callvalue()), reserves(t))
            if lt(bought, minTokens) { revert(0, 0) }
            pay(t, to, bought)
            boughtTokens(callvalue(), bought)
        }
        function ethOutput(to) {
            timely(calldataload(36))
            let bought := calldataload(4)
            check(bought)
            check(callvalue())
            let t := sload(6)
            let eth := exactOut(bought, sub(selfbalance(), callvalue()), reserves(t))
            let refund := minus(callvalue(), eth)
            if refund { send(caller(), refund) }
            pay(t, to, bought)
            boughtTokens(eth, bought)
            answer(eth)
        }
        function tokenSwap(to, output) {
            nonpayable()
            timely(calldataload(68))
            let n := calldataload(4)
            let limit := calldataload(36)
            check(n)
            check(limit)
            let t := sload(6)
            let y := reserves(t)
            let result := 0
            switch output
            case 0 {
                result := exactIn(n, y, selfbalance())
                if lt(result, limit) { revert(0, 0) }
                send(to, result)
                deposit(t, n)
                soldTokens(n, result)
            }
            default {
                result := exactOut(n, y, selfbalance())
                if gt(result, limit) { revert(0, 0) }
                send(to, n)
                deposit(t, result)
                soldTokens(result, n)
            }
            answer(result)
        }
        function route(pool, to, output) {
            nonpayable()
            let n := calldataload(4)
            let limit := calldataload(36)
            let ethLimit := calldataload(68)
            let deadline := calldataload(100)
            timely(deadline)
            check(n)
            check(ethLimit)
            check(pool)
            if eq(pool, address()) { revert(0, 0) }
            let t := sload(6)
            switch output
            case 0 {
                check(limit)
                let eth := exactIn(n, reserves(t), selfbalance())
                if lt(eth, ethLimit) { revert(0, 0) }
                deposit(t, n)
                let bought := invoke(pool, 0xad65d76d, limit, deadline, to, 100, eth)
                soldTokens(n, eth)
                answer(bought)
            }
            default {
                let eth := read(pool, 0x59e94862, n)
                let sold := exactOut(eth, reserves(t), selfbalance())
                if or(gt(sold, limit), gt(eth, ethLimit)) { revert(0, 0) }
                deposit(t, sold)
                pop(invoke(pool, 0x0b573638, n, deadline, to, 100, eth))
                soldTokens(sold, eth)
                answer(sold)
            }
        }
        function quote(reverse, output) {
            nonpayable()
            let n := calldataload(4)
            check(n)
            let x := selfbalance()
            let y := reserves(sload(6))
            if reverse { let tmp := x x := y y := tmp }
            if output { answer(exactOut(n, x, y)) }
            answer(exactIn(n, x, y))
        }

        let sig := shr(224, calldataload(0))
        if lt(sig, 0x966dae0e) {
            if lt(sig, 0x422f1043) {
                if lt(sig, 0x18160ddd) {
                    switch sig
                    case 0x013efd8b { tokenSwap(caller(), 1) }
                    case 0x06fdde03 { nonpayable() answer(sload(0)) }
                    case 0x095ea7b3 {
                        nonpayable()
                        let spender := addr(4)
                        let n := calldataload(36)
                        sstore(approved(caller(), spender), n)
                        mstore(0, n)
                        log3(0, 32, 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, caller(), spender)
                        answer(1)
                    }
                    case 0x0b573638 { ethOutput(destination(68)) }
                    default { pop(ethInput(1, timestamp(), caller())) }
                    stop()
                }
                switch sig
                case 0x18160ddd { nonpayable() answer(sload(3)) }
                case 0x23b872dd {
                    nonpayable()
                    let owner := addr(4)
                    let n := calldataload(68)
                    move(owner, addr(36), n)
                    let p := approved(owner, caller())
                    sstore(p, minus(sload(p), n))
                    answer(1)
                }
                case 0x2640f62c { quote(1, 1) }
                case 0x313ce567 { nonpayable() answer(sload(2)) }
                default { pop(ethInput(1, timestamp(), caller())) }
                stop()
            }
            if lt(sig, 0x70a08231) {
                switch sig
                case 0x422f1043 { addLiquidity() }
                case 0x59e94862 { quote(0, 1) }
                case 0x66d38203 { setup(addr(4)) }
                case 0x6b1d4db7 { ethOutput(caller()) }
                default { pop(ethInput(1, timestamp(), caller())) }
                stop()
            }
            switch sig
            case 0x70a08231 { nonpayable() answer(sload(slot(4, addr(4)))) }
            case 0x7237e031 { tokenSwap(destination(100), 0) }
            case 0x95b68fe7 { quote(1, 0) }
            case 0x95d89b41 { nonpayable() answer(sload(1)) }
            case 0x95e3c50b { tokenSwap(caller(), 0) }
            default { pop(ethInput(1, timestamp(), caller())) }
            stop()
        }
        if lt(sig, 0xd4e4841d) {
            if lt(sig, 0xad65d76d) {
                switch sig
                case 0x966dae0e { nonpayable() answer(sload(7)) }
                case 0x981a1327 {
                    let to := addr(132)
                    if eq(to, address()) { revert(0, 0) }
                    route(addr(164), to, 1)
                }
                case 0x9d76ea58 { nonpayable() answer(sload(6)) }
                case 0xa9059cbb {
                    nonpayable()
                    move(caller(), addr(4), calldataload(36))
                    answer(1)
                }
                default { pop(ethInput(1, timestamp(), caller())) }
                stop()
            }
            switch sig
            case 0xad65d76d { answer(ethInput(calldataload(4), calldataload(36), destination(68))) }
            case 0xb040d545 { route(peer(addr(132)), caller(), 1) }
            case 0xb1cb43bf { route(addr(132), caller(), 0) }
            case 0xcd7724c3 { quote(0, 0) }
            default { pop(ethInput(1, timestamp(), caller())) }
            stop()
        }
        if lt(sig, 0xec384a3e) {
            switch sig
            case 0xd4e4841d { tokenSwap(destination(100), 1) }
            case 0xdd62ed3e { nonpayable() answer(sload(approved(addr(4), addr(36)))) }
            case 0xddf7e1a7 { route(peer(addr(132)), caller(), 0) }
            case 0xea650c7d { route(addr(132), caller(), 1) }
            default { pop(ethInput(1, timestamp(), caller())) }
            stop()
        }
        switch sig
        case 0xec384a3e {
            let to := addr(132)
            if eq(to, address()) { revert(0, 0) }
            route(addr(164), to, 0)
        }
        case 0xf39b5b9b { answer(ethInput(calldataload(4), calldataload(36), caller())) }
        case 0xf3c0efe9 { route(peer(addr(164)), addr(132), 1) }
        case 0xf552d91b { route(peer(addr(164)), addr(132), 0) }
        case 0xf88bf15a { removeLiquidity() }
        default { pop(ethInput(1, timestamp(), caller())) }
      }
    }
}
