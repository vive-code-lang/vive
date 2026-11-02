from dataclasses import asdict, dataclass
from pathlib import Path
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "benchmarks"


@dataclass(frozen=True)
class Case:
    name: str
    kernel: str
    shape: str
    unit: str
    units_per_call: int
    probe_calls: int


@dataclass(frozen=True)
class Kernel:
    key: str
    source: str
    procedure: str
    legacy_storage: bool
    cpp: Path
    rust: Path
    support: tuple[Path, ...]
    directory: Path
    description: str
    evidence: str


def load_catalog():
    kernels, cases = {}, {}
    for manifest in sorted((MODULE / "cases").glob("*/case.toml")):
        data = tomllib.loads(manifest.read_text())
        folder, key = manifest.parent, manifest.parent.name
        def source(language, default):
            return ROOT / data[language] if language in data else folder / default
        kernels[key] = Kernel(key, data["source"], data["procedure"], data.get("legacy_storage", True),
                              source("cpp", "baseline.cpp"), source("rust", "baseline.rs"),
                              tuple(ROOT / p for p in data.get("support", [])), folder,
                              data["description"], data["evidence"])
        for row in data["cases"]:
            case = Case(kernel=key, **row)
            if case.name in cases:
                raise ValueError(f"duplicate benchmark {case.name}")
            cases[case.name] = case
    return kernels, cases


def selected(cases, names):
    missing = set(names) - cases.keys()
    if missing:
        raise ValueError("unknown benchmark: " + ", ".join(sorted(missing)))
    return [cases[n] for n in dict.fromkeys(names or cases)]


def case_rows(cases):
    return [asdict(case) for case in cases]
