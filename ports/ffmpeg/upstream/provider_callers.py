"""Resolve a registered provider's active checks against the configured FFmpeg objects."""
from collections.abc import Mapping
import subprocess

from .provider_delivery import qualify


def active_roots(target, providers, callers=None, excluded=()):
    config = {line for header in ("config.h", "config_components.h")
              for line in (target / header).read_text().splitlines()}
    def enabled_flag(flags):
        atoms = (flags,) if isinstance(flags, str) else flags
        return all((f"#define {name.removeprefix('!')} 1" in config) != name.startswith("!")
                   for name in atoms)

    conditions, configured, names = {}, {}, {}
    for provider in providers:
        for unit, roots in provider["callers"].items():
            names.setdefault(unit, []).extend(roots)
        for unit, flags in provider["conditions"]:
            conditions.setdefault(unit, []).append(flags)
        for unit, flags, roots in provider["configured"]:
            names.setdefault(unit, [])
            if enabled_flag(flags):
                configured.setdefault(unit, []).extend(roots)
    if isinstance(callers, Mapping):
        names = callers
    expected = {}
    for unit in names if callers is None else callers:
        if unit in excluded or (unit in conditions and not any(map(enabled_flag, conditions[unit]))):
            continue
        expected[unit] = {"vive_" + root for root in (*names[unit], *configured.get(unit, ()))}
    return expected


def inspect_callers(target, providers, *, selected=True, callers=None, excluded=(),
                    local_evidence=None, jobs=1, exact=True):
    expected = active_roots(target, providers, callers, excluded)
    if not selected:
        expected = {unit: set() for unit in expected}
    found = {}
    local = qualify(target, expected, providers, jobs) if selected else {}
    if local_evidence is not None:
        local_evidence.update(local)
    for unit, roots in expected.items():
        lines = subprocess.check_output(["nm", "-u", target / (unit + ".o")], text=True).splitlines()
        observed = {name for line in lines if line.split()
                    if (name := line.split()[-1].lstrip("_")).startswith("vive_")}
        wanted = roots - set(local[unit]["roots"]) if unit in local else roots
        if not exact:
            observed &= wanted
        if observed != wanted:
            raise RuntimeError(f"{unit}: found {sorted(observed)}, expected {sorted(wanted)} external roots")
        found[unit] = sorted(observed)
    return found
