"""Check the interval masses, recover all widths, and enclose the packing exponent."""
from fractions import Fraction
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
source = HERE.parent / "rho3-matched-triples-2026-12-03" / "verify_lower.py"
spec = spec_from_file_location("interval_weights", source)
weights = module_from_spec(spec)
spec.loader.exec_module(weights)


def marker_update(interval_file, atom_file):
    old = weights.read(weights.PREVIOUS / "lower.json.gz")
    new = weights.read(atom_file)
    assert old["denominator"] == new["denominator"]
    def amounts(data):
        entries = {tuple(row[:3]): row[3] for row in data["atoms"]}
        assert len(entries) == len(data["atoms"])
        return entries
    a, b = amounts(old), amounts(new)
    changes = {key: b.get(key, 0)-a.get(key, 0) for key in a.keys() | b.keys()
               if b.get(key, 0) != a.get(key, 0)}
    assert len(changes) == 2245 and all(key[1] in ("tag", "fresh") for key in changes)
    assert sum(delta < 0 for delta in changes.values()) == 171

    def reweight(*args):
        totals, widths, _ = weights.reweight_intervals(*args, certificate=interval_file,
                                                       previous_cert=atom_file)
        return totals, widths, new["exponent_interval"]
    return reweight


def refine_root(result):
    lo, hi, excess, deficit = result
    # The moment verifier checks S = -log(V)/3 < 31 and E_root S < 8.15.
    # For 0 <= x < 1, exp(x) <= 1/(1-x).
    mean_upper = Fraction(163, 20)
    assert 0 < 31*(hi-lo) < 1
    lower = lo + excess*(1-31*(hi-lo))/mean_upper
    upper = hi - deficit/mean_upper
    reported = Fraction("1.56004835494")
    assert reported + Fraction(3, 10**14) < lower < upper < Fraction("1.560048354944")
    assert 27**37 > 8*10**15 * 10**37
    print("Refined root in (1.56004835494, 1.560048354944), lower slack > 3e-14.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    interval_file = HERE / "lower.json.gz"
    if sys.argv[1:] == ["--intervals"]:
        reweight = partial(weights.reweight_intervals, certificate=interval_file)
    elif not sys.argv[1:]:
        reweight = marker_update(interval_file, HERE / "lower-atoms.json.gz")
    else:
        raise SystemExit("Usage: verify_lower.py [--intervals]")
    result = weights.base.verify(extend=partial(weights.packing.widened.check_unions, reweight=reweight))
    if not sys.argv[1:]:
        refine_root(result)
