// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

contract ParcelIndex {
    function district(uint256 parcel) external view returns (uint256) {
        return parcel >> 160;
    }

    function batch(uint256 parcel) external view returns (uint256) {
        return parcel >> 8;
    }

    function page(uint256 parcel) external view returns (uint256) {
        return parcel / 100;
    }
}
