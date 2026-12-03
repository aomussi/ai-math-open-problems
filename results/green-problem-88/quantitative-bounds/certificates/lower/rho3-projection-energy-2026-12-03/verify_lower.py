"""Recover every box incidence and certify the critical exponent and the all-side bound."""
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


HERE = Path(__file__).resolve().parent
source = HERE.parent / "rho3-paired-cycles-2026-12-03" / "verify_lower.py"
spec = spec_from_file_location("weighted_packing", source)
packing = module_from_spec(spec)
spec.loader.exec_module(packing)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    update = partial(packing.reweight, certificate=HERE / "lower.json.gz")
    packing.widened.base.verify(extend=partial(packing.widened.check_unions, reweight=update))
