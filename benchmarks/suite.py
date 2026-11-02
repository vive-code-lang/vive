"""Select maintained workloads and launch their standalone studies."""
from pathlib import Path
import subprocess
import sys
import tomllib

from .catalog import MODULE, ROOT, selected


MANIFEST = MODULE / "suite.toml"


def entries(section, areas):
    with MANIFEST.open("rb") as stream:
        manifest = tomllib.load(stream)
    if areas:
        available = {row["area"] for kind in ("workload", "study") for row in manifest.get(kind, ())}
        unknown = set(areas) - available
        if unknown:
            raise ValueError("unknown suite area: " + ", ".join(sorted(unknown)))
    return [row for row in manifest.get(section, ()) if not areas or row["area"] in areas]


def native_cases(catalog, patterns, areas, representative=False, *, saved=False):
    if patterns and not areas:
        return selected(catalog, patterns, representative)
    maintained = {}
    for workload in entries("workload", areas):
        for name in workload["cases"]:
            if name in catalog:
                maintained[name] = catalog[name]
            elif not saved:
                raise ValueError(f"unknown case {name!r} in suite workload {workload['name']!r}")
    if not maintained:
        raise ValueError("no maintained native cases are available for this selection")
    return selected(maintained, patterns, representative)


def study(name, areas, extra):
    studies = entries("study", areas)
    if not name:
        for row in studies:
            print(f'{row["id"]}\t{row["area"]}\t{row["purpose"]}')
        return
    row = next((row for row in studies if row["id"] == name), None)
    if row is None:
        raise ValueError(f"no maintained study named {name!r}. Run ./benchmarks/bench study to list them")
    argv = list(row["argv"])
    if argv[0] == "python3":
        argv[0] = sys.executable
        script = 1
        while script < len(argv) and argv[script] in ("-I", "-S", "-B"):
            script += 1
        if script < len(argv) and Path(argv[script]).suffix == ".py":
            flags = ["-I", "-S"]
            if "-B" in argv[1:script]:
                flags.append("-B")
            argv[1:script] = [*flags, str(MODULE / "run_study.py")]
    result = subprocess.run([*argv, *extra], cwd=ROOT / row["cwd"])
    if result.returncode:
        raise SystemExit(result.returncode)
