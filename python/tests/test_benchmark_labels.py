"""The benchmark's Monte Carlo check must report a wrong label."""

import importlib
import pathlib
from dataclasses import replace

import numpy as np
import pytest

EVAL = pathlib.Path(__file__).resolve().parents[2] / "eval"


@pytest.mark.parametrize("wrong", [False, True])
def test_wrong_slope_label_is_a_conflict(monkeypatch, wrong):
    monkeypatch.syspath_prepend(str(EVAL))
    rq = importlib.import_module("rq1_rq2")
    case = next(c for c in rq.CASES if c.id == "ols-fam-a-cubic")
    assert case.label == "fails"
    if wrong:
        case = replace(case, label="holds")
    rows = [{"id": case.id, "mc": rq.mc_slope(case, np.random.default_rng(1))}]
    assert rq.label_conflicts(rows) == ([case.id] if wrong else [])
