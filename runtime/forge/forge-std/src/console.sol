// SPDX-License-Identifier: MIT
pragma solidity >=0.4.22 <0.9.0;

/// console.log, as in forge-std: a staticcall to the console address.
/// `hyperdrive test` prints these under each test.
library console {
    address constant CONSOLE_ADDRESS = 0x000000000000000000636F6e736F6c652e6c6f67;

    function _send(bytes memory payload) private view {
        address a = CONSOLE_ADDRESS;
        assembly ("memory-safe") {
            pop(staticcall(gas(), a, add(payload, 32), mload(payload), 0, 0))
        }
    }

    function log() internal view { _send(abi.encodeWithSignature("log()")); }
    function log(string memory p0) internal view { _send(abi.encodeWithSignature("log(string)", p0)); }
    function log(uint256 p0) internal view { _send(abi.encodeWithSignature("log(uint256)", p0)); }
    function log(int256 p0) internal view { _send(abi.encodeWithSignature("log(int256)", p0)); }
    function log(bool p0) internal view { _send(abi.encodeWithSignature("log(bool)", p0)); }
    function log(address p0) internal view { _send(abi.encodeWithSignature("log(address)", p0)); }
    function log(bytes32 p0) internal view { _send(abi.encodeWithSignature("log(bytes32)", p0)); }
    function log(string memory p0, uint256 p1) internal view { _send(abi.encodeWithSignature("log(string,uint256)", p0, p1)); }
    function log(string memory p0, int256 p1) internal view { _send(abi.encodeWithSignature("log(string,int256)", p0, p1)); }
    function log(string memory p0, bool p1) internal view { _send(abi.encodeWithSignature("log(string,bool)", p0, p1)); }
    function log(string memory p0, address p1) internal view { _send(abi.encodeWithSignature("log(string,address)", p0, p1)); }
    function log(string memory p0, string memory p1) internal view { _send(abi.encodeWithSignature("log(string,string)", p0, p1)); }
    function log(string memory p0, bytes32 p1) internal view { _send(abi.encodeWithSignature("log(string,bytes32)", p0, p1)); }
    function log(string memory p0, uint256 p1, uint256 p2) internal view { _send(abi.encodeWithSignature("log(string,uint256,uint256)", p0, p1, p2)); }
    function log(string memory p0, address p1, uint256 p2) internal view { _send(abi.encodeWithSignature("log(string,address,uint256)", p0, p1, p2)); }
}
