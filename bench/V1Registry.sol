// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

interface IExchange {
    function setup(address token) external;
}

// Local registry for the historical exchange's setup and first LP deposit.
contract V1Registry {
    mapping(address => address) public getExchange;

    function register(address asset, address exchange) external {
        require(getExchange[asset] == address(0));
        getExchange[asset] = exchange;
        IExchange(exchange).setup(asset);
    }
}
