# Cellar

Savers own shares of one stock of a token. A deposit buys the greatest number of shares that is not worth more than the deposit. A withdrawal pays 98% of the value of the shares, rounded down, and the rest stays for the other savers. The keeper can write off a loss.

Example. Alice deposits 100 and gets 100 shares, and Bob deposits 50 and gets 50. Alice returns 40 shares. Their value is 40 of 150 units. She gets 39, because 98% of 40 is 39.2.

A call fails if

* a deposit buys no share
* somebody redeems more shares than they own
* somebody other than the keeper reports a loss, or the loss exceeds the stock
* the token refuses a transfer
