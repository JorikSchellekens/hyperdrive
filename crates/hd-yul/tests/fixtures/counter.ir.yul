
/// @use-src 0:"Counter.sol"
object "Counter_82" {
    code {
        /// @src 0:131:810  "contract Counter {..."
        mstore(64, memoryguard(128))
        if callvalue() { revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() }

        let _1 := copy_arguments_for_constructor_31_object_Counter_82()
        constructor_Counter_82(_1)

        let _2 := allocate_unbounded()
        codecopy(_2, dataoffset("Counter_82_deployed"), datasize("Counter_82_deployed"))

        return(_2, datasize("Counter_82_deployed"))

        function allocate_unbounded() -> memPtr {
            memPtr := mload(64)
        }

        function revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() {
            revert(0, 0)
        }

        function round_up_to_mul_of_32(value) -> result {
            result := and(add(value, 31), not(31))
        }

        function panic_error_0x41() {
            mstore(0, 35408467139433450592217433187231851964531694900788300625387963629091585785856)
            mstore(4, 0x41)
            revert(0, 0x24)
        }

        function finalize_allocation(memPtr, size) {
            let newFreePtr := add(memPtr, round_up_to_mul_of_32(size))
            // protect against overflow
            if or(gt(newFreePtr, 0xffffffffffffffff), lt(newFreePtr, memPtr)) { panic_error_0x41() }
            mstore(64, newFreePtr)
        }

        function allocate_memory(size) -> memPtr {
            memPtr := allocate_unbounded()
            finalize_allocation(memPtr, size)
        }

        function revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b() {
            revert(0, 0)
        }

        function revert_error_c1322bf8034eace5e0b5c7295db60986aa89aae5e0ea0873e4689e076861a5db() {
            revert(0, 0)
        }

        function cleanup_t_uint256(value) -> cleaned {
            cleaned := value
        }

        function validator_revert_t_uint256(value) {
            if iszero(eq(value, cleanup_t_uint256(value))) { revert(0, 0) }
        }

        function abi_decode_t_uint256_fromMemory(offset, end) -> value {
            value := mload(offset)
            validator_revert_t_uint256(value)
        }

        function abi_decode_tuple_t_uint256_fromMemory(headStart, dataEnd) -> value0 {
            if slt(sub(dataEnd, headStart), 32) { revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b() }

            {

                let offset := 0

                value0 := abi_decode_t_uint256_fromMemory(add(headStart, offset), dataEnd)
            }

        }

        function copy_arguments_for_constructor_31_object_Counter_82() -> ret_param_0 {
            let programSize := datasize("Counter_82")
            let argSize := sub(codesize(), programSize)

            let memoryDataOffset := allocate_memory(argSize)
            codecopy(memoryDataOffset, programSize, argSize)

            ret_param_0 := abi_decode_tuple_t_uint256_fromMemory(memoryDataOffset, add(memoryDataOffset, argSize))
        }

        function shift_left_0(value) -> newValue {
            newValue :=

            shl(0, value)

        }

        function update_byte_slice_32_shift_0(value, toInsert) -> result {
            let mask := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            toInsert := shift_left_0(toInsert)
            value := and(value, not(mask))
            result := or(value, and(toInsert, mask))
        }

        function identity(value) -> ret {
            ret := value
        }

        function convert_t_uint256_to_t_uint256(value) -> converted {
            converted := cleanup_t_uint256(identity(cleanup_t_uint256(value)))
        }

        function prepare_store_t_uint256(value) -> ret {
            ret := value
        }

        function update_storage_value_offset_0_t_uint256_to_t_uint256(slot, value_0) {
            let convertedValue_0 := convert_t_uint256_to_t_uint256(value_0)
            sstore(slot, update_byte_slice_32_shift_0(sload(slot), prepare_store_t_uint256(convertedValue_0)))
        }

        function update_byte_slice_20_shift_0(value, toInsert) -> result {
            let mask := 0xffffffffffffffffffffffffffffffffffffffff
            toInsert := shift_left_0(toInsert)
            value := and(value, not(mask))
            result := or(value, and(toInsert, mask))
        }

        function cleanup_t_uint160(value) -> cleaned {
            cleaned := and(value, 0xffffffffffffffffffffffffffffffffffffffff)
        }

        function convert_t_uint160_to_t_uint160(value) -> converted {
            converted := cleanup_t_uint160(identity(cleanup_t_uint160(value)))
        }

        function convert_t_uint160_to_t_address(value) -> converted {
            converted := convert_t_uint160_to_t_uint160(value)
        }

        function convert_t_address_to_t_address(value) -> converted {
            converted := convert_t_uint160_to_t_address(value)
        }

        function prepare_store_t_address(value) -> ret {
            ret := value
        }

        function update_storage_value_offset_0_t_address_to_t_address(slot, value_0) {
            let convertedValue_0 := convert_t_address_to_t_address(value_0)
            sstore(slot, update_byte_slice_20_shift_0(sload(slot), prepare_store_t_address(convertedValue_0)))
        }

        /// @ast-id 31
        /// @src 0:306:391  "constructor(uint256 start) {..."
        function constructor_Counter_82(var_start_18) {

            /// @src 0:306:391  "constructor(uint256 start) {..."

            /// @src 0:351:356  "start"
            let _3 := var_start_18
            let expr_22 := _3
            /// @src 0:343:356  "count = start"
            update_storage_value_offset_0_t_uint256_to_t_uint256(0x00, expr_22)
            let expr_23 := expr_22
            /// @src 0:374:384  "msg.sender"
            let expr_27 := caller()
            /// @src 0:366:384  "owner = msg.sender"
            update_storage_value_offset_0_t_address_to_t_address(0x01, expr_27)
            let expr_28 := expr_27

        }
        /// @src 0:131:810  "contract Counter {..."

    }
    /// @use-src 0:"Counter.sol"
    object "Counter_82_deployed" {
        code {
            /// @src 0:131:810  "contract Counter {..."
            mstore(64, memoryguard(128))

            if gt(calldatasize(), 3)
            {
                let selector := shift_right_224_unsigned(calldataload(0))
                switch selector

                case 0x06661abd
                {
                    // count()

                    external_fun_count_4()
                }

                case 0x1003e2d2
                {
                    // add(uint256)

                    external_fun_add_63()
                }

                case 0x8da5cb5b
                {
                    // owner()

                    external_fun_owner_6()
                }

                case 0xd09de08a
                {
                    // increment()

                    external_fun_increment_49()
                }

                case 0xd826f88f
                {
                    // reset()

                    external_fun_reset_81()
                }

                default {}
            }

            revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()

            function shift_right_224_unsigned(value) -> newValue {
                newValue :=

                shr(224, value)

            }

            function allocate_unbounded() -> memPtr {
                memPtr := mload(64)
            }

            function revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() {
                revert(0, 0)
            }

            function revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b() {
                revert(0, 0)
            }

            function abi_decode_tuple_(headStart, dataEnd)   {
                if slt(sub(dataEnd, headStart), 0) { revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b() }

            }

            function shift_right_unsigned_dynamic(bits, value) -> newValue {
                newValue :=

                shr(bits, value)

            }

            function cleanup_from_storage_t_uint256(value) -> cleaned {
                cleaned := value
            }

            function extract_from_storage_value_dynamict_uint256(slot_value, offset) -> value {
                value := cleanup_from_storage_t_uint256(shift_right_unsigned_dynamic(mul(offset, 8), slot_value))
            }

            function read_from_storage_split_dynamic_t_uint256(slot, offset) -> value {
                value := extract_from_storage_value_dynamict_uint256(sload(slot), offset)

            }

            /// @ast-id 4
            /// @src 0:154:174  "uint256 public count"
            function getter_fun_count_4() -> ret {

                let slot := 0
                let offset := 0

                ret := read_from_storage_split_dynamic_t_uint256(slot, offset)

            }
            /// @src 0:131:810  "contract Counter {..."

            function cleanup_t_uint256(value) -> cleaned {
                cleaned := value
            }

            function abi_encode_t_uint256_to_t_uint256_fromStack(value, pos) {
                mstore(pos, cleanup_t_uint256(value))
            }

            function abi_encode_tuple_t_uint256__to_t_uint256__fromStack(headStart , value0) -> tail {
                tail := add(headStart, 32)

                abi_encode_t_uint256_to_t_uint256_fromStack(value0,  add(headStart, 0))

            }

            function external_fun_count_4() {

                if callvalue() { revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() }
                abi_decode_tuple_(4, calldatasize())
                let ret_0 :=  getter_fun_count_4()
                let memPos := allocate_unbounded()
                let memEnd := abi_encode_tuple_t_uint256__to_t_uint256__fromStack(memPos , ret_0)
                return(memPos, sub(memEnd, memPos))

            }

            function revert_error_c1322bf8034eace5e0b5c7295db60986aa89aae5e0ea0873e4689e076861a5db() {
                revert(0, 0)
            }

            function validator_revert_t_uint256(value) {
                if iszero(eq(value, cleanup_t_uint256(value))) { revert(0, 0) }
            }

            function abi_decode_t_uint256(offset, end) -> value {
                value := calldataload(offset)
                validator_revert_t_uint256(value)
            }

            function abi_decode_tuple_t_uint256(headStart, dataEnd) -> value0 {
                if slt(sub(dataEnd, headStart), 32) { revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b() }

                {

                    let offset := 0

                    value0 := abi_decode_t_uint256(add(headStart, offset), dataEnd)
                }

            }

            function external_fun_add_63() {

                if callvalue() { revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() }
                let param_0 :=  abi_decode_tuple_t_uint256(4, calldatasize())
                let ret_0 :=  fun_add_63(param_0)
                let memPos := allocate_unbounded()
                let memEnd := abi_encode_tuple_t_uint256__to_t_uint256__fromStack(memPos , ret_0)
                return(memPos, sub(memEnd, memPos))

            }

            function cleanup_from_storage_t_address(value) -> cleaned {
                cleaned := and(value, 0xffffffffffffffffffffffffffffffffffffffff)
            }

            function extract_from_storage_value_dynamict_address(slot_value, offset) -> value {
                value := cleanup_from_storage_t_address(shift_right_unsigned_dynamic(mul(offset, 8), slot_value))
            }

            function read_from_storage_split_dynamic_t_address(slot, offset) -> value {
                value := extract_from_storage_value_dynamict_address(sload(slot), offset)

            }

            /// @ast-id 6
            /// @src 0:180:200  "address public owner"
            function getter_fun_owner_6() -> ret {

                let slot := 1
                let offset := 0

                ret := read_from_storage_split_dynamic_t_address(slot, offset)

            }
            /// @src 0:131:810  "contract Counter {..."

            function cleanup_t_uint160(value) -> cleaned {
                cleaned := and(value, 0xffffffffffffffffffffffffffffffffffffffff)
            }

            function cleanup_t_address(value) -> cleaned {
                cleaned := cleanup_t_uint160(value)
            }

            function abi_encode_t_address_to_t_address_fromStack(value, pos) {
                mstore(pos, cleanup_t_address(value))
            }

            function abi_encode_tuple_t_address__to_t_address__fromStack(headStart , value0) -> tail {
                tail := add(headStart, 32)

                abi_encode_t_address_to_t_address_fromStack(value0,  add(headStart, 0))

            }

            function external_fun_owner_6() {

                if callvalue() { revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() }
                abi_decode_tuple_(4, calldatasize())
                let ret_0 :=  getter_fun_owner_6()
                let memPos := allocate_unbounded()
                let memEnd := abi_encode_tuple_t_address__to_t_address__fromStack(memPos , ret_0)
                return(memPos, sub(memEnd, memPos))

            }

            function external_fun_increment_49() {

                if callvalue() { revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() }
                abi_decode_tuple_(4, calldatasize())
                let ret_0 :=  fun_increment_49()
                let memPos := allocate_unbounded()
                let memEnd := abi_encode_tuple_t_uint256__to_t_uint256__fromStack(memPos , ret_0)
                return(memPos, sub(memEnd, memPos))

            }

            function abi_encode_tuple__to__fromStack(headStart ) -> tail {
                tail := add(headStart, 0)

            }

            function external_fun_reset_81() {

                if callvalue() { revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb() }
                abi_decode_tuple_(4, calldatasize())
                fun_reset_81()
                let memPos := allocate_unbounded()
                let memEnd := abi_encode_tuple__to__fromStack(memPos  )
                return(memPos, sub(memEnd, memPos))

            }

            function revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74() {
                revert(0, 0)
            }

            function zero_value_for_split_t_uint256() -> ret {
                ret := 0
            }

            function shift_right_0_unsigned(value) -> newValue {
                newValue :=

                shr(0, value)

            }

            function extract_from_storage_value_offset_0_t_uint256(slot_value) -> value {
                value := cleanup_from_storage_t_uint256(shift_right_0_unsigned(slot_value))
            }

            function read_from_storage_split_offset_0_t_uint256(slot) -> value {
                value := extract_from_storage_value_offset_0_t_uint256(sload(slot))

            }

            function panic_error_0x11() {
                mstore(0, 35408467139433450592217433187231851964531694900788300625387963629091585785856)
                mstore(4, 0x11)
                revert(0, 0x24)
            }

            function checked_add_t_uint256(x, y) -> sum {
                x := cleanup_t_uint256(x)
                y := cleanup_t_uint256(y)
                sum := add(x, y)

                if gt(x, sum) { panic_error_0x11() }

            }

            function shift_left_0(value) -> newValue {
                newValue :=

                shl(0, value)

            }

            function update_byte_slice_32_shift_0(value, toInsert) -> result {
                let mask := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                toInsert := shift_left_0(toInsert)
                value := and(value, not(mask))
                result := or(value, and(toInsert, mask))
            }

            function identity(value) -> ret {
                ret := value
            }

            function convert_t_uint256_to_t_uint256(value) -> converted {
                converted := cleanup_t_uint256(identity(cleanup_t_uint256(value)))
            }

            function prepare_store_t_uint256(value) -> ret {
                ret := value
            }

            function update_storage_value_offset_0_t_uint256_to_t_uint256(slot, value_0) {
                let convertedValue_0 := convert_t_uint256_to_t_uint256(value_0)
                sstore(slot, update_byte_slice_32_shift_0(sload(slot), prepare_store_t_uint256(convertedValue_0)))
            }

            /// @ast-id 63
            /// @src 0:545:688  "function add(uint256 x) external returns (uint256) {..."
            function fun_add_63(var_x_51) -> var__54 {
                /// @src 0:587:594  "uint256"
                let zero_t_uint256_1 := zero_value_for_split_t_uint256()
                var__54 := zero_t_uint256_1

                /// @src 0:615:616  "x"
                let _2 := var_x_51
                let expr_57 := _2
                /// @src 0:606:616  "count += x"
                let _3 := read_from_storage_split_offset_0_t_uint256(0x00)
                let expr_58 := checked_add_t_uint256(_3, expr_57)

                update_storage_value_offset_0_t_uint256_to_t_uint256(0x00, expr_58)
                /// @src 0:676:681  "count"
                let _4 := read_from_storage_split_offset_0_t_uint256(0x00)
                let expr_60 := _4
                /// @src 0:669:681  "return count"
                var__54 := expr_60
                leave

            }
            /// @src 0:131:810  "contract Counter {..."

            function cleanup_t_rational_1_by_1(value) -> cleaned {
                cleaned := value
            }

            function convert_t_rational_1_by_1_to_t_uint256(value) -> converted {
                converted := cleanup_t_uint256(identity(cleanup_t_rational_1_by_1(value)))
            }

            function convert_t_uint160_to_t_uint160(value) -> converted {
                converted := cleanup_t_uint160(identity(cleanup_t_uint160(value)))
            }

            function convert_t_uint160_to_t_address(value) -> converted {
                converted := convert_t_uint160_to_t_uint160(value)
            }

            function convert_t_address_to_t_address(value) -> converted {
                converted := convert_t_uint160_to_t_address(value)
            }

            /// @ast-id 49
            /// @src 0:397:539  "function increment() external returns (uint256) {..."
            function fun_increment_49() -> var__34 {
                /// @src 0:436:443  "uint256"
                let zero_t_uint256_5 := zero_value_for_split_t_uint256()
                var__34 := zero_t_uint256_5

                /// @src 0:464:465  "1"
                let expr_37 := 0x01
                /// @src 0:455:465  "count += 1"
                let _6 := convert_t_rational_1_by_1_to_t_uint256(expr_37)
                let _7 := read_from_storage_split_offset_0_t_uint256(0x00)
                let expr_38 := checked_add_t_uint256(_7, _6)

                update_storage_value_offset_0_t_uint256_to_t_uint256(0x00, expr_38)
                /// @src 0:492:502  "msg.sender"
                let expr_42 := caller()
                /// @src 0:504:509  "count"
                let _8 := read_from_storage_split_offset_0_t_uint256(0x00)
                let expr_43 := _8
                /// @src 0:480:510  "Incremented(msg.sender, count)"
                let _9 := 0x38ac789ed44572701765277c4d0970f2db1c1a571ed39e84358095ae4eaa5420
                let _10 := convert_t_address_to_t_address(expr_42)
                {
                    let _11 := allocate_unbounded()
                    let _12 := abi_encode_tuple_t_uint256__to_t_uint256__fromStack(_11 , expr_43)
                    log2(_11, sub(_12, _11) , _9, _10)
                }/// @src 0:527:532  "count"
                let _13 := read_from_storage_split_offset_0_t_uint256(0x00)
                let expr_46 := _13
                /// @src 0:520:532  "return count"
                var__34 := expr_46
                leave

            }
            /// @src 0:131:810  "contract Counter {..."

            function extract_from_storage_value_offset_0_t_address(slot_value) -> value {
                value := cleanup_from_storage_t_address(shift_right_0_unsigned(slot_value))
            }

            function read_from_storage_split_offset_0_t_address(slot) -> value {
                value := extract_from_storage_value_offset_0_t_address(sload(slot))

            }

            function cleanup_t_rational_0_by_1(value) -> cleaned {
                cleaned := value
            }

            function convert_t_rational_0_by_1_to_t_uint256(value) -> converted {
                converted := cleanup_t_uint256(identity(cleanup_t_rational_0_by_1(value)))
            }

            /// @ast-id 81
            /// @src 0:694:808  "function reset() external {..."
            function fun_reset_81() {

                /// @src 0:734:744  "msg.sender"
                let expr_67 := caller()
                /// @src 0:748:753  "owner"
                let _14 := read_from_storage_split_offset_0_t_address(0x01)
                let expr_68 := _14
                /// @src 0:734:753  "msg.sender != owner"
                let expr_69 := iszero(eq(cleanup_t_address(expr_67), cleanup_t_address(expr_68)))
                /// @src 0:730:782  "if (msg.sender != owner) revert NotOwner(msg.sender)"
                if expr_69 {
                    /// @src 0:771:781  "msg.sender"
                    let expr_72 := caller()
                    /// @src 0:762:782  "NotOwner(msg.sender)"
                    {

                        let _15 := 0

                        mstore(_15, 0x245aecd300000000000000000000000000000000000000000000000000000000)
                        let _16 := abi_encode_tuple_t_address__to_t_address__fromStack(add(_15, 4) , expr_72)
                        revert(_15, sub(_16, _15))
                    }/// @src 0:730:782  "if (msg.sender != owner) revert NotOwner(msg.sender)"
                }
                /// @src 0:800:801  "0"
                let expr_77 := 0x00
                /// @src 0:792:801  "count = 0"
                let _17 := convert_t_rational_0_by_1_to_t_uint256(expr_77)
                update_storage_value_offset_0_t_uint256_to_t_uint256(0x00, _17)
                let expr_78 := _17

            }
            /// @src 0:131:810  "contract Counter {..."

        }

        data ".metadata" hex"a26469706673582212201ba7619ddd991dbe58bbe3cec2e35ed8d90473255a271fd061be5bd6512b216864736f6c63430008260033"
    }

}

