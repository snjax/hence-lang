"""One immutable import set for a Fixed mutation test, never shared with the CLI."""
from contextlib import contextmanager
from copy import deepcopy
from functools import cache
from unittest.mock import patch

import fixed_views as compiler


@contextmanager
def fixed_builds(*extra, mixed=True):
    """Reuse only the untrusted DSL proposal, never generated code or proof results."""
    lake = compiler.fixed.lake_build
    run = compiler.fixed._lake
    imports = set()
    infer = cache(compiler.propose)

    def propose(source, ns):
        # The same namespace can have different source text in a single test.
        # Mutating the producer's lists must not affect the next candidate.
        return deepcopy(infer(source, ns))

    def invoke(*args, source=None):
        if args[:1] != ("build",):
            return run(*args, source=source)
        modules = args[1:]
        if not imports:
            # Run the compiler's own dependency selection and a real Lake build
            # before entering prebuilt_imports, even on a warm checkout.
            result = run(*args, source=source)
            imports.update(modules)
            return result
        if missing := set(modules) - imports:
            raise ValueError(f"Fixed fixture did not build {sorted(missing)}")
        lake.build(*modules)  # Check the frozen .olean files still exist.
        return ""

    with patch.object(compiler.fixed, "_lake", invoke):
        compiler.build_modules(*(compiler.MIXED if mixed else ()), *extra)
        with lake.prebuilt_imports(), patch.object(compiler, "propose", propose):
            yield infer.cache_info
