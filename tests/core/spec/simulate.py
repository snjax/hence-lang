"""The interpreter of specifications. The command `hence prove` uses it too, so it stands with the scripts."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "scripts"))
import core_simulate

# The same module under its old name: some tests replace parts of it.
sys.modules[__name__] = core_simulate
