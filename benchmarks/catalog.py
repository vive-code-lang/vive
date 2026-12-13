from dataclasses import asdict, dataclass, replace
from fnmatch import fnmatchcase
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
    max_calls: int | None = None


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
    files: dict[str, Path]
    source_builder: Path | None
    symbols: dict[str, str]
    cpp_standard: str
    rust_cfg: tuple[str, ...]
    rust_static_host: bool
    trusted_modules: tuple[str, ...]
    runtime_sources: tuple[str, ...]
    providers: tuple[Path, ...]
    application: str | None = None
    application_imports: tuple[str, ...] = ()
    assembly: tuple[str, ...] = ()
    module_choices: tuple[tuple[str, str], ...] = ()


def load_catalog():
    kernels, cases = {}, {}
    for manifest in sorted((MODULE / "cases").rglob("case.toml")):
        data = tomllib.loads(manifest.read_text())
        folder, key = manifest.parent, manifest.parent.name
        def source(language, default):
            return ROOT / data[language] if language in data else folder / default
        if key in kernels:
            raise ValueError(f"duplicate kernel key {key!r} in {kernels[key].directory} and {folder}")
        kernels[key] = Kernel(
            key=key, source=data["source"], procedure=data["procedure"],
            application=data.get("application"),
            application_imports=tuple(data.get("application_imports", [])),
            legacy_storage=data.get("legacy_storage", True),
            cpp=source("cpp", "baseline.cpp"), rust=source("rust", "baseline.rs"),
            support=tuple(ROOT / p for p in data.get("support", [])), directory=folder,
            description=data["description"], evidence=data["evidence"],
            files={dest: ROOT / path for dest, path in data.get("files", {}).items()},
            source_builder=folder / data["source_builder"] if "source_builder" in data else None,
            symbols={arm: data.get(arm + "_symbol", arm + "_" + key) for arm in ("cpp", "rust")},
            cpp_standard=data.get("cpp_standard", "c++17"), rust_cfg=tuple(data.get("rust_cfg", [])),
            rust_static_host=data.get("rust_static_host", False),
            trusted_modules=tuple(data.get("trusted_modules", [])),
            runtime_sources=tuple(data.get("runtime_sources", [])),
            providers=tuple(ROOT / p for p in data.get("providers", [])),
        )
        variants = [(kernels[key], "")]
        if native := data.get("native"):
            choices = tuple(native["modules"].items())
            sources = tuple(ROOT / p for p in native["control_sources"])
            base = kernels[key]
            selected = replace(base, key=key+"_native", module_choices=choices,
                               assembly=tuple(native["assembly"]),
                               support=tuple(dict.fromkeys((*base.support, *sources))),
                               rust_cfg=(*base.rust_cfg, "vive_native_providers"))
            if selected.key in kernels:
                raise ValueError(f"duplicate kernel key {selected.key!r}")
            kernels[selected.key] = selected
            variants.append((selected, "-native"))
        for kernel, suffix in variants:
            for row in data["cases"]:
                case = Case(kernel=kernel.key, **{**row, "name": row["name"] + suffix})
                if case.name in cases:
                    raise ValueError(f"duplicate case {case.name!r}")
                cases[case.name] = case
    return kernels, cases


def selected(cases, names, representative=False):
    matches = {}
    for pattern in names or ["*"]:
        group = {name: case for name, case in cases.items() if fnmatchcase(name, pattern)}
        if not group:
            raise ValueError(f"no cases match {pattern!r}")
        matches.update(group)
    if representative:
        kernels = {}
        for case in matches.values():
            kernels.setdefault(case.kernel, case)
        return list(kernels.values())
    return list(matches.values())


def case_rows(cases):
    return [asdict(case) for case in cases]
