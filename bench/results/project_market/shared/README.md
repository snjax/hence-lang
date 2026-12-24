# General verification of response to payments of different lengths

[MarketShared](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketShared.json) adds to [MarketCompact](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketCompact.json) one option `sharePayments` at the pool. The token code is the same. `transfer` and `transferFrom` retain their own selectors, arguments, and return addresses. The common section performs CALL and checks the success, length, and value of the response. The optimizer evaluates additional transitions taking into account the forecast of the number of calls. Lean checks the tracks of each method on the final bytes.

| Assembly | Runtime pool size | Pool deployment | All four deployments | 59 calls | Totally. |
|---|---:|---:|---:|---:|---:|
| MarketCompact | 995 | 337 611 | 919 515 | 2 838 568 | 3 758 083 |
| MarketShared | 976 | 333 501 | 915 405 | 2 838 775 | 3 754 180 |

On the [history](../history.jsonl), the creation savings were 4 110 gas, while the call costs increased on the 207. [Table](settings.tsv) includes eight pairs of external compiler settings selected from [basic comparison rules](../README.md). The profile is selected taking into account this load. [Transaction costs](gas.tsv) is measured in Anvil. Image hashes, terms and versions of tools are listed in [inputs.json](inputs.json).

Prepare three basic [instruction](../README.md#reproduction) packages and run from the root of the repository

```sh
python3 -B scripts/hence_alpha.py build examples/fixed/MarketShared.json .work/MarketShared --engine project --trust native
python3 -B scripts/hence_alpha.py verify examples/fixed/MarketShared.json .work/MarketShared --engine project --trust native
python3 -B bench/project_market.py .work/Market .work/MarketProfiled .work/MarketCompact --shared .work/MarketShared --check
```
