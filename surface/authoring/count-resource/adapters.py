"""Separate cost-close-payload-v1 scripted provider; never a client oracle.

The reviewed legacy helper supplies all validation and raw-leaf substitutions.
Only the successful raw_close payload changes in this explicit REPORT profile.
The physical native observer and this scripted state model qualify separately.
"""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys


PROFILE = "cost-close-payload-v1"
LEGACY_PATH = (Path(__file__).resolve().parents[2] /
               "tests/resources/count-iteration/reference.py")
_NAME = "vive_count_resource_cost_legacy_reference"
_spec = spec_from_file_location(_NAME, LEGACY_PATH)
if _spec is None or _spec.loader is None:
    raise ImportError(f"cannot load legacy raw-leaf adapter: {LEGACY_PATH}")
_legacy = module_from_spec(_spec)
sys.modules[_NAME] = _legacy
_spec.loader.exec_module(_legacy)


def transform_provider(source, controls):
    """Substitute raw leaves, with close_code on either ordinary close exit.

    This is intentionally restricted to the Reader provider's vloop family.
    It does not change the old helper, caller source, custody or public API.
    A zero success code, open refusal or close refusal is byte-identical to
    the legacy transformation. Unexpected generated shapes fail closed.
    """
    script = _legacy.validate_script(controls)
    result = _legacy.transform_provider(source, controls, family="vloop")
    if script.open_refused or script.close_refused or script.close_code == 0:
        return result
    header = f"private proc raw_close {_legacy.SIGNATURES['raw_close']}\n"
    if result.count(header) != 1:
        raise ValueError("expected one exact scripted raw_close declaration")
    start = result.index(header) + len(header)
    end = result.find("\nend\n", start)
    if end == -1:
        raise ValueError("missing scripted raw_close terminator")
    suffix = "\n  set data 0\n  return ok"
    body = result[start:end]
    if not body.endswith(suffix):
        raise ValueError("unexpected scripted raw_close success leaf")
    replacement = body[:-len(suffix)] + (
        f"\n  set data {script.close_code}\n  return ok")
    return result[:start] + replacement + result[end:]
