"""Bridge parsed source data to Fixed. Only decimal byte literals enter the Lean template."""
from pathlib import Path

MODULE = "Hence.IR.Auto.SourceBook"
MODEL_MODULE = "Hence.DSL.Fixed.BookSource"
NAMESPACE = "HenceSourceBook"


def profile(program: str) -> bool:
    return f"import {MODULE}\n" in program


def declarations(raw: bytes, *, model_only=False) -> str:
    return f"""import {MODEL_MODULE if model_only else MODULE}

namespace {NAMESPACE}
open Hence DSL.Fixed
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
def raw : List Nat := {list(raw)}
def model : Model := book_model% raw
def methods : List (Endpoint State) := book_methods% raw
def events : List Event := model.events
def errors : List ErrorDecl := model.errors
end {NAMESPACE}
"""


def materialize(source: Path) -> Path:
    path = source.with_name(f"{NAMESPACE}.lean")
    path.write_text(declarations(source.read_bytes()))
    return path
