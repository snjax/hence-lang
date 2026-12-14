"""Compile independent decoder oracles with the same ABI, using all arguments."""
import json
import os
import subprocess
from pathlib import Path
from link import FILES, HERE, external, payable, write

SOLC = os.environ.get('SOLC', str(Path.home()/'.svm/0.8.34/solc-0.8.34'))


def oracle(name):
    source = 'pragma solidity 0.8.34; contract Oracle {\n'
    for e in external(name):
        args, ids = [], []
        for i, x in enumerate(e["inputs"]):
            t = x["type"]
            ids.append("a"+str(i))
            args.append(t+(" calldata" if "[" in t else "")+" "+ids[-1])
        mut = "payable" if payable(e) else "pure"
        source += f'function {e["name"]}({",".join(args)}) external {mut} returns(bytes memory) {{return abi.encode({",".join(ids)});}}\n'
    if name=='uniswap':
        source += 'receive() external payable {}\n'
    args = dict(language='Solidity',sources={'Oracle.sol':{'content':source+'}'}},
                settings=dict(optimizer=dict(enabled=True,runs=200),viaIR=True,evmVersion="cancun",
                              outputSelection={'*':{'*':['evm.methodIdentifiers','evm.deployedBytecode.object']}}))
    out = json.loads(subprocess.check_output([SOLC,"--standard-json"],input=json.dumps(args),text=True))
    if 'contracts' not in out:
        raise ValueError(out['errors'])
    evm = out['contracts']['Oracle.sol']['Oracle']['evm']
    write(HERE/(name+".selectors.json"),json.dumps(evm['methodIdentifiers'],indent=2,sort_keys=True)+"\n")
    return '0x'+evm["deployedBytecode"]["object"]


if __name__=='__main__':
    for name in FILES:
        oracle(name)
