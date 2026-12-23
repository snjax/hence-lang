// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;

interface Registry {
    function getExchange(address token) external view returns (address);
}

interface Market {
    function getEthToTokenOutputPrice(uint256 bought) external view returns (uint256);
    function ethToTokenTransferInput(uint256 minTokens, uint256 deadline, address recipient) external payable returns (uint256);
    function ethToTokenTransferOutput(uint256 bought, uint256 deadline, address recipient) external payable returns (uint256);
}

// The market of examples/core/uniswap/Exchange.hence, written by hand for a gas comparison.
// It rounds as the specification does and refuses every reentry, views included.
// Two choices make it cheaper than an exact equivalent: both addresses are immutable, and
// reserves, shares and traded amounts of 2^122 or more revert, where the specification
// has an answer.
contract Exchange {
    address private immutable token;
    address private immutable factory;
    uint256 private shares;
    mapping(address => uint256) private units;
    mapping(address => mapping(address => uint256)) private limits;
    uint256 transient private locked;

    event Transfer(address indexed from, address indexed to, uint256 amount);
    event Approval(address indexed owner, address indexed spender, uint256 amount);
    event TokenPurchase(address indexed buyer, uint256 indexed sold, uint256 indexed bought);
    event EthPurchase(address indexed buyer, uint256 indexed sold, uint256 indexed bought);
    event AddLiquidity(address indexed provider, uint256 indexed eth, uint256 indexed tokens);
    event RemoveLiquidity(address indexed provider, uint256 indexed eth, uint256 indexed tokens);

    modifier open() {
        require(locked == 0);
        _;
    }

    constructor(address asset) {
        require(asset != address(0));
        token = asset;
        factory = msg.sender;
    }

    // ---- Shares

    function name() external view open returns (bytes32) { return "Uniswap V1"; }
    function symbol() external view open returns (bytes32) { return "UNI-V1"; }
    function decimals() external view open returns (uint256) { return 18; }
    function totalSupply() external view open returns (uint256) { return shares; }
    function balanceOf(address owner) external view open returns (uint256) { return units[owner]; }
    function allowance(address owner, address spender) external view open returns (uint256) { return limits[owner][spender]; }
    function tokenAddress() external view open returns (address) { return token; }
    function factoryAddress() external view open returns (address) { return factory; }

    function move(address from, address to, uint256 amount) private returns (bool) {
        uint256 owned = units[from];
        require(amount <= owned);
        // The sum of all units is a number below 2^256.
        unchecked {
            units[from] = owned - amount;
            units[to] += amount;
        }
        emit Transfer(from, to, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external open returns (bool) { return move(msg.sender, to, amount); }

    function approve(address spender, uint256 amount) external open returns (bool) {
        limits[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transferFrom(address owner, address to, uint256 amount) external open returns (bool) {
        uint256 limit = limits[owner][msg.sender];
        require(amount <= limit);
        unchecked { limits[owner][msg.sender] = limit - amount; }
        return move(owner, to, amount);
    }

    // ---- Calls. A failed call, a malformed answer or false reverts without data.

    function inventory() private view returns (uint256 result) {
        address asset = token;
        assembly ("memory-safe") {
            mstore(0, 0x70a08231)
            mstore(32, address())
            let ok := staticcall(gas(), asset, 28, 36, 0, 32)
            if or(iszero(ok), lt(returndatasize(), 32)) { revert(0, 0) }
            result := mload(0)
        }
    }

    function collect(uint256 amount) private {
        address asset = token;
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

    function payout(address to, uint256 amount) private {
        address asset = token;
        assembly ("memory-safe") {
            let p := mload(0x40)
            mstore(p, 0xa9059cbb)
            mstore(add(p, 32), to)
            mstore(add(p, 64), amount)
            let ok := call(gas(), asset, 0, add(p, 28), 68, 0, 32)
            if or(iszero(ok), or(lt(returndatasize(), 32), xor(mload(0), 1))) { revert(0, 0) }
        }
    }

    function send(address to, uint256 amount) private {
        assembly ("memory-safe") { if iszero(call(gas(), to, amount, 0, 0, 0, 0)) { revert(0, 0) } }
    }

    // ---- Prices

    // The most that `sold` buys, with 0.3% left out of it.
    function receives(uint256 x, uint256 y, uint256 sold) private pure returns (uint256) {
        unchecked {
            require((x | y | sold) >> 122 == 0 && x != 0 && y != 0 && sold != 0);
            uint256 net = 997 * sold;
            return net * y / (1000 * x + net);
        }
    }

    // The least that pays for `bought`.
    function costs(uint256 x, uint256 y, uint256 bought) private pure returns (uint256) {
        unchecked {
            require((x | y) >> 122 == 0 && x != 0 && bought != 0 && bought < y);
            return (1000 * x * bought - 1) / (997 * (y - bought)) + 1;
        }
    }

    function getEthToTokenInputPrice(uint256 sold) external view open returns (uint256) {
        return receives(address(this).balance, inventory(), sold);
    }

    function getEthToTokenOutputPrice(uint256 bought) external view open returns (uint256) {
        return costs(address(this).balance, inventory(), bought);
    }

    function getTokenToEthInputPrice(uint256 sold) external view open returns (uint256) {
        return receives(inventory(), address(this).balance, sold);
    }

    function getTokenToEthOutputPrice(uint256 bought) external view open returns (uint256) {
        return costs(inventory(), address(this).balance, bought);
    }

    // ---- Liquidity

    function mint(uint256 minted, uint256 tokens, uint256 supply) private returns (uint256) {
        unchecked {
            locked = 1;
            collect(tokens);
            units[msg.sender] += minted;
            shares = supply + minted;
            emit AddLiquidity(msg.sender, msg.value, tokens);
            emit Transfer(address(0), msg.sender, minted);
            locked = 0;
            return minted;
        }
    }

    function addLiquidity(uint256 minLiquidity, uint256 maxTokens, uint256 deadline) external payable open returns (uint256) {
        unchecked {
            require(deadline > block.timestamp && maxTokens != 0 && msg.value != 0);
            uint256 supply = shares;
            if (supply == 0) {
                require(msg.value >= 1e9 && Registry(factory).getExchange(token) == address(this));
                return mint(address(this).balance, maxTokens, 0);
            }
            uint256 eth = address(this).balance - msg.value;
            uint256 reserve = inventory();
            require((eth | msg.value | reserve | supply) >> 122 == 0 && minLiquidity != 0);
            uint256 tokens = (msg.value * reserve + eth - 1) / eth;
            uint256 minted = msg.value * supply / eth;
            require(tokens <= maxTokens && minted >= minLiquidity);
            return mint(minted, tokens, supply);
        }
    }

    function removeLiquidity(uint256 amount, uint256 minEth, uint256 minTokens, uint256 deadline)
        external open returns (uint256 eth, uint256 tokens)
    {
        unchecked {
            require(amount != 0 && deadline > block.timestamp && minEth != 0 && minTokens != 0);
            uint256 supply = shares;
            uint256 owned = units[msg.sender];
            uint256 balance = address(this).balance;
            uint256 reserve = inventory();
            require(amount <= owned && (balance | reserve | supply) >> 122 == 0);
            eth = balance * amount / supply;
            tokens = reserve * amount / supply;
            require(eth >= minEth && tokens >= minTokens);
            locked = 1;
            units[msg.sender] = owned - amount;
            shares = supply - amount;
            send(msg.sender, eth);
            payout(msg.sender, tokens);
            emit RemoveLiquidity(msg.sender, eth, tokens);
            emit Transfer(msg.sender, address(0), amount);
            locked = 0;
        }
    }

    // ---- Ether to token

    function outside(address recipient) private view {
        require(recipient != address(this) && recipient != address(0));
    }

    function ethInput(uint256 minTokens, uint256 deadline, address recipient) private returns (uint256 tokens) {
        require(deadline >= block.timestamp && minTokens != 0);
        unchecked { tokens = receives(address(this).balance - msg.value, inventory(), msg.value); }
        require(tokens >= minTokens);
        locked = 1;
        payout(recipient, tokens);
        emit TokenPurchase(msg.sender, msg.value, tokens);
        locked = 0;
    }

    function ethOutput(uint256 bought, uint256 deadline, address recipient) private returns (uint256 sold) {
        require(deadline >= block.timestamp && msg.value != 0);
        unchecked {
            sold = costs(address(this).balance - msg.value, inventory(), bought);
            require(sold <= msg.value);
            locked = 1;
            if (sold < msg.value) send(msg.sender, msg.value - sold);
        }
        payout(recipient, bought);
        emit TokenPurchase(msg.sender, sold, bought);
        locked = 0;
    }

    receive() external payable open { ethInput(1, block.timestamp, msg.sender); }

    function ethToTokenSwapInput(uint256 minTokens, uint256 deadline) external payable open returns (uint256) {
        return ethInput(minTokens, deadline, msg.sender);
    }

    function ethToTokenTransferInput(uint256 minTokens, uint256 deadline, address recipient) external payable open returns (uint256) {
        outside(recipient);
        return ethInput(minTokens, deadline, recipient);
    }

    function ethToTokenSwapOutput(uint256 bought, uint256 deadline) external payable open returns (uint256) {
        return ethOutput(bought, deadline, msg.sender);
    }

    function ethToTokenTransferOutput(uint256 bought, uint256 deadline, address recipient) external payable open returns (uint256) {
        outside(recipient);
        return ethOutput(bought, deadline, recipient);
    }

    // ---- Token to ether

    function trade(uint256 sold, uint256 eth, address recipient) private {
        locked = 1;
        send(recipient, eth);
        collect(sold);
        emit EthPurchase(msg.sender, sold, eth);
        locked = 0;
    }

    function tokenInput(uint256 sold, uint256 minEth, uint256 deadline, address recipient) private returns (uint256 eth) {
        require(deadline >= block.timestamp && minEth != 0);
        eth = receives(inventory(), address(this).balance, sold);
        require(eth >= minEth);
        trade(sold, eth, recipient);
    }

    function tokenOutput(uint256 bought, uint256 maxTokens, uint256 deadline, address recipient) private returns (uint256 sold) {
        require(deadline >= block.timestamp);
        sold = costs(inventory(), address(this).balance, bought);
        require(sold <= maxTokens);
        trade(sold, bought, recipient);
    }

    function tokenToEthSwapInput(uint256 sold, uint256 minEth, uint256 deadline) external open returns (uint256) {
        return tokenInput(sold, minEth, deadline, msg.sender);
    }

    function tokenToEthTransferInput(uint256 sold, uint256 minEth, uint256 deadline, address recipient) external open returns (uint256) {
        outside(recipient);
        return tokenInput(sold, minEth, deadline, recipient);
    }

    function tokenToEthSwapOutput(uint256 bought, uint256 maxTokens, uint256 deadline) external open returns (uint256) {
        return tokenOutput(bought, maxTokens, deadline, msg.sender);
    }

    function tokenToEthTransferOutput(uint256 bought, uint256 maxTokens, uint256 deadline, address recipient) external open returns (uint256) {
        outside(recipient);
        return tokenOutput(bought, maxTokens, deadline, recipient);
    }

    // ---- Token to another token, through the ether of both markets

    function checkRoute(uint256 deadline, address recipient, address peer) private view {
        require(deadline >= block.timestamp && peer != address(this) && peer != address(0) && recipient != address(this));
    }

    function routeInput(uint256 sold, uint256 minTokens, uint256 minEth, uint256 deadline, address recipient, address peer)
        private returns (uint256 tokens)
    {
        checkRoute(deadline, recipient, peer);
        require(minTokens != 0 && minEth != 0);
        uint256 eth = receives(inventory(), address(this).balance, sold);
        require(eth >= minEth);
        locked = 1;
        collect(sold);
        tokens = Market(peer).ethToTokenTransferInput{value: eth}(minTokens, deadline, recipient);
        emit EthPurchase(msg.sender, sold, eth);
        locked = 0;
    }

    function routeOutput(uint256 bought, uint256 maxTokens, uint256 maxEth, uint256 deadline, address recipient, address peer)
        private returns (uint256 sold)
    {
        checkRoute(deadline, recipient, peer);
        uint256 eth = Market(peer).getEthToTokenOutputPrice(bought);
        sold = costs(inventory(), address(this).balance, eth);
        require(sold <= maxTokens && eth <= maxEth);
        locked = 1;
        collect(sold);
        Market(peer).ethToTokenTransferOutput{value: eth}(bought, deadline, recipient);
        emit EthPurchase(msg.sender, sold, eth);
        locked = 0;
    }

    function market(address asset) private view returns (address) { return Registry(factory).getExchange(asset); }

    function tokenToTokenSwapInput(uint256 sold, uint256 minTokens, uint256 minEth, uint256 deadline, address asset)
        external open returns (uint256)
    {
        return routeInput(sold, minTokens, minEth, deadline, msg.sender, market(asset));
    }

    function tokenToTokenTransferInput(uint256 sold, uint256 minTokens, uint256 minEth, uint256 deadline, address recipient, address asset)
        external open returns (uint256)
    {
        return routeInput(sold, minTokens, minEth, deadline, recipient, market(asset));
    }

    function tokenToTokenSwapOutput(uint256 bought, uint256 maxTokens, uint256 maxEth, uint256 deadline, address asset)
        external open returns (uint256)
    {
        return routeOutput(bought, maxTokens, maxEth, deadline, msg.sender, market(asset));
    }

    function tokenToTokenTransferOutput(uint256 bought, uint256 maxTokens, uint256 maxEth, uint256 deadline, address recipient, address asset)
        external open returns (uint256)
    {
        return routeOutput(bought, maxTokens, maxEth, deadline, recipient, market(asset));
    }

    function tokenToExchangeSwapInput(uint256 sold, uint256 minTokens, uint256 minEth, uint256 deadline, address peer)
        external open returns (uint256)
    {
        return routeInput(sold, minTokens, minEth, deadline, msg.sender, peer);
    }

    function tokenToExchangeTransferInput(uint256 sold, uint256 minTokens, uint256 minEth, uint256 deadline, address recipient, address peer)
        external open returns (uint256)
    {
        return routeInput(sold, minTokens, minEth, deadline, recipient, peer);
    }

    function tokenToExchangeSwapOutput(uint256 bought, uint256 maxTokens, uint256 maxEth, uint256 deadline, address peer)
        external open returns (uint256)
    {
        return routeOutput(bought, maxTokens, maxEth, deadline, msg.sender, peer);
    }

    function tokenToExchangeTransferOutput(uint256 bought, uint256 maxTokens, uint256 maxEth, uint256 deadline, address recipient, address peer)
        external open returns (uint256)
    {
        return routeOutput(bought, maxTokens, maxEth, deadline, recipient, peer);
    }
}
