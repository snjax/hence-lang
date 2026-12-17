"""Render independent Fixed gas forecasts from strict JSON inputs, without supplied answers."""
import json

from bundle import fields, nat
from market_history import _array, _bytes, _seeds
from verify import unique


def _request(item):
    fields(item, ("sender", "data"), ("timestamp",))
    return (f"{{ sender := {nat(item['sender'], 160)}, data := {_bytes(item['data'])}, "
            f"timestamp := {nat(item.get('timestamp', 0), 256)} }}")


def render(data: bytes) -> str:
    batch = json.loads(data.decode("utf-8"), object_pairs_hook=unique)
    fields(batch, ("client", "creator", "args", "certifiedTokens", "requests"), ("timestamp",))
    args = [nat(n, 256) for n in _array(batch["args"])]
    seeds = _seeds(batch["certifiedTokens"])
    # Market allows selecting seeds to materialize. Forecasts always use the full book.
    if any("materialize" in token for token in batch["certifiedTokens"]):
        raise ValueError("materialize is not a Fixed forecast input")
    requests = [_request(item) for item in _array(batch["requests"])]
    if not requests:
        raise ValueError("Expected at least one Fixed forecast request")
    return f"""namespace FormalEVM.FixedGas
open IR.Auto.Batch.Timed
def forecast : Calls.Forecast.Batch := {{
  client := {nat(batch['client'], 160)}
  creator := {nat(batch['creator'], 160)}
  args := {args}
  timestamp := {nat(batch.get('timestamp', 0), 256)}
  certifiedTokens := [{', '.join(seeds.values())}]
  requests := [{', '.join(requests)}]
}}
end FormalEVM.FixedGas
"""
