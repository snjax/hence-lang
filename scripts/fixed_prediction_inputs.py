"""Render Fixed gas forecasts from strict JSON inputs, without supplied answers."""
import json

from bundle import fields, nat
from market_history import _array, _bytes, _seeds
from verify import unique


def _request(item):
    fields(item, ("sender", "data"), ("timestamp",))
    time = nat(item.get("timestamp", 0), 256)
    return time, (f"{{ sender := {nat(item['sender'], 160)}, data := {_bytes(item['data'])}, "
                  f"timestamp := {time} }}")


def parse(data: bytes) -> tuple[str, bool]:
    """Produce the same Lean Batch for either mode and select its checking rule separately."""
    batch = json.loads(data.decode("utf-8"), object_pairs_hook=unique)
    fields(batch, ("client", "creator", "args", "certifiedTokens", "requests"), ("timestamp", "sequential"))
    sequential = batch.get("sequential", False)
    if type(sequential) is not bool:
        raise ValueError("Expected a boolean for sequential")
    start = nat(batch.get("timestamp", 0), 256)
    args = [nat(n, 256) for n in _array(batch["args"])]
    seeds = _seeds(batch["certifiedTokens"])
    # Market allows selecting seeds to materialize. Forecasts always use the full book.
    if any("materialize" in token for token in batch["certifiedTokens"]):
        raise ValueError("materialize is not a Fixed forecast input")
    requests = []
    previous = start
    for i, item in enumerate(_array(batch["requests"])):
        time, row = _request(item)
        if sequential and time < previous:
            raise ValueError(f"Sequential requests[{i}].timestamp is {time}, expected at least {previous}")
        requests.append(row)
        previous = time
    if not requests:
        raise ValueError("Expected at least one Fixed forecast request")
    return f"""namespace FormalEVM.FixedGas
open IR.Auto.Batch.Timed
def forecast : Calls.Forecast.Batch := {{
  client := {nat(batch['client'], 160)}
  creator := {nat(batch['creator'], 160)}
  args := {args}
  timestamp := {start}
  certifiedTokens := [{', '.join(seeds.values())}]
  requests := [{', '.join(requests)}]
}}
end FormalEVM.FixedGas
""", sequential


def render(data: bytes) -> str:
    return parse(data)[0]
