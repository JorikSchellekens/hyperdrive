/// @use-src 0:"Counter.sol"
object "Counter_82" {
    code {
        {
            /// @src 0:131:810  "contract Counter {..."
            let _1 := memoryguard(128)
            if callvalue() { revert(0, 0) }
            let programSize := datasize("Counter_82")
            let argSize := sub(codesize(), programSize)
            let newFreePtr := add(_1, and(add(argSize, 31), not(31)))
            if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, _1))
            {
                mstore(/** @src -1:-1:-1 */ 0, /** @src 0:131:810  "contract Counter {..." */ shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(/** @src -1:-1:-1 */ 0, /** @src 0:131:810  "contract Counter {..." */ 0x24)
            }
            mstore(64, newFreePtr)
            codecopy(_1, programSize, argSize)
            if slt(sub(add(_1, argSize), _1), 32)
            {
                revert(/** @src -1:-1:-1 */ 0, 0)
            }
            /// @src 0:131:810  "contract Counter {..."
            sstore(/** @src -1:-1:-1 */ 0, /** @src 0:131:810  "contract Counter {..." */ mload(_1))
            sstore(1, or(and(sload(1), not(sub(shl(160, 1), 1))), /** @src 0:374:384  "msg.sender" */ caller()))
            /// @src 0:131:810  "contract Counter {..."
            let _2 := mload(64)
            let _3 := datasize("Counter_82_deployed")
            codecopy(_2, dataoffset("Counter_82_deployed"), _3)
            return(_2, _3)
        }
    }
    /// @use-src 0:"Counter.sol"
    object "Counter_82_deployed" {
        code {
            {
                /// @src 0:131:810  "contract Counter {..."
                let _1 := memoryguard(128)
                mstore(64, _1)
                if gt(calldatasize(), 3)
                {
                    switch shr(224, calldataload(0))
                    case 0x06661abd {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        mstore(_1, sload(0))
                        return(_1, 32)
                    }
                    case 0x1003e2d2 {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
                        let _2 := sload(0)
                        /// @src 0:606:616  "count += x"
                        let sum := /** @src 0:131:810  "contract Counter {..." */ 0
                        sum := add(_2, calldataload(4))
                        if gt(_2, sum)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, sum)
                        let memPos := mload(64)
                        mstore(memPos, sum)
                        return(memPos, 32)
                    }
                    case 0x8da5cb5b {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let value := and(sload(/** @src 0:180:200  "address public owner" */ 1), /** @src 0:131:810  "contract Counter {..." */ sub(shl(160, 1), 1))
                        let memPos_1 := mload(64)
                        mstore(memPos_1, value)
                        return(memPos_1, 32)
                    }
                    case 0xd09de08a {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        let _3 := sload(0)
                        let sum_1 := add(_3, /** @src 0:464:465  "1" */ 0x01)
                        /// @src 0:131:810  "contract Counter {..."
                        if gt(_3, sum_1)
                        {
                            mstore(0, shl(224, 0x4e487b71))
                            mstore(4, 0x11)
                            revert(0, 0x24)
                        }
                        sstore(0, sum_1)
                        /// @src 0:480:510  "Incremented(msg.sender, count)"
                        let _4 := /** @src 0:131:810  "contract Counter {..." */ mload(64)
                        mstore(_4, sum_1)
                        /// @src 0:480:510  "Incremented(msg.sender, count)"
                        log2(_4, /** @src 0:131:810  "contract Counter {..." */ 32, /** @src 0:480:510  "Incremented(msg.sender, count)" */ 0x38ac789ed44572701765277c4d0970f2db1c1a571ed39e84358095ae4eaa5420, /** @src 0:492:502  "msg.sender" */ caller())
                        /// @src 0:131:810  "contract Counter {..."
                        let memPos_2 := mload(64)
                        mstore(memPos_2, sum_1)
                        return(memPos_2, 32)
                    }
                    case 0xd826f88f {
                        if callvalue() { revert(0, 0) }
                        if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
                        /// @src 0:730:782  "if (msg.sender != owner) revert NotOwner(msg.sender)"
                        if /** @src 0:734:753  "msg.sender != owner" */ iszero(eq(/** @src 0:734:744  "msg.sender" */ caller(), /** @src 0:131:810  "contract Counter {..." */ and(sload(/** @src 0:748:753  "owner" */ 0x01), /** @src 0:131:810  "contract Counter {..." */ sub(shl(160, 1), 1))))
                        /// @src 0:730:782  "if (msg.sender != owner) revert NotOwner(msg.sender)"
                        {
                            /// @src 0:762:782  "NotOwner(msg.sender)"
                            mstore(/** @src 0:131:810  "contract Counter {..." */ 0, /** @src 0:762:782  "NotOwner(msg.sender)" */ shl(224, 0x245aecd3))
                            /// @src 0:131:810  "contract Counter {..."
                            mstore(4, /** @src 0:734:744  "msg.sender" */ caller())
                            /// @src 0:762:782  "NotOwner(msg.sender)"
                            revert(/** @src 0:131:810  "contract Counter {..." */ 0, 36)
                        }
                        sstore(0, 0)
                        return(0, 0)
                    }
                }
                revert(0, 0)
            }
        }
        data ".metadata" hex"a26469706673582212201ba7619ddd991dbe58bbe3cec2e35ed8d90473255a271fd061be5bd6512b216864736f6c63430008260033"
    }
}
