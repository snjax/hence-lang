# Pledge

A bank lends coins against gold. The gold must be worth at least one and a half times the debt. Borrowing costs one percent, rounded up and added to the debt. It stops 30 days after the deployment. If the price falls and a loan is no longer covered, anybody can pay the debt and keep the gold.

The price of gold in coins comes from a contract chosen at deployment. The market trusts its answer. Without an answer nobody can borrow, take back gold or seize a loan.

Example. Gold costs 30 coins. Alice pledges 100 and borrows 1980. She owes 2000, the most that this gold covers. At a price of 29 Bob pays 2000 coins and gets 100 gold.

A call fails if

* a loan would not be covered after borrowing or taking back gold
* somebody seizes a covered loan
* somebody borrows after closing
* somebody repays more than they owe or takes back more than they pledged
* the market has too few coins, a token refuses a transfer or the price is missing
