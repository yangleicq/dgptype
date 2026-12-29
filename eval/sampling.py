"""Time the paper's clustered regression and fingerprint its seeded datasets.

From python/: uv run python ../eval/sampling.py
To repeat with the former sampler in the same environment, set PYTHONPATH to
python/src of a separate checkout at c0b06a3 and use .venv/bin/python.
"""

import hashlib
import json
from fractions import Fraction
from importlib import import_module
from statistics import median
from time import perf_counter_ns

import numpy as np
from dgptype import sample
from mistarget import SEED, dgp


def main() -> None:
    q = dgp(Fraction(0))
    rng = np.random.default_rng(SEED)
    # The former sampler had no instruction cache.
    compiler = getattr(import_module("dgptype.sample"), "_compile_plan", None)
    cold = []
    if compiler is not None:
        sample(q, rng)  # warm the executable and libraries, not the plan cache
        for _ in range(21):
            compiler.cache_clear()
            start = perf_counter_ns()
            sample(q, rng)
            cold.append(perf_counter_ns() - start)

    sample(q, rng)
    rng = np.random.default_rng(SEED)
    blocks = []
    for _ in range(21):
        start = perf_counter_ns()
        for _ in range(100):
            sample(q, rng)
        blocks.append((perf_counter_ns() - start) / 100)

    digest = hashlib.sha256()
    rng = np.random.default_rng(SEED)
    for _ in range(100):
        data = sample(q, rng)
        for column in (data.cluster, data.x, data.y):
            digest.update(column)
    print(json.dumps({"uncached_ms": median(cold) / 1e6 if cold else None,
                      "repeated_us": median(blocks) / 1e3, "sha256": digest.hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
