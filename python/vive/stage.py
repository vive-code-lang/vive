"""Stage generated C, its runtime and a relocatable CMake source list."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from . import _api

from .tools.native_build_inputs import publish_if_changed, watched_inputs


def _dep(path: Path) -> str:
    return (str(path).replace("$", "$$").replace("#", "\\#")
            .replace(" ", "\\ ").replace(":", "\\:"))


def _source_inputs(paths):
    """Timestamp-based builds follow symlinks. Watch each link for replacement too."""
    pending = list(map(Path, paths))
    yield from pending
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        pending.append(path.parent)
        if path.is_symlink():
            # A relative target's ".." follows directory links first.
            # Walk the spelling too, so each intermediate link stays watched.
            parent = Path(os.path.realpath(path.parent))
            yield parent
            target = parent / path.readlink()
            yield Path(os.path.realpath(target))
            pending.append(target)


def _cmake(name: str, paths: list[str]) -> str:
    entries = "".join(f'  "${{CMAKE_CURRENT_LIST_DIR}}/{path}"\n' for path in paths)
    return f"set({name}\n{entries})\n"


def _literal(value: str) -> str:
    fence = "="
    while f"]{fence}]" in value + "]":
        fence += "="
    return f"[{fence}[{value}]{fence}]"


def _source_list(report):
    units = report["units"]
    parts = [_cmake("VIVE_SOURCES", units),
             _cmake("VIVE_RUNTIME_SOURCES", ["runtime/" + name for name in report["runtime"]]),
             _cmake("VIVE_INCLUDE_DIRS", [".", "runtime"])]
    for unit in units:
        fields = []
        if origin := report["origins"].get(unit):
            fields.extend([("PACKAGE", origin["package"]), ("ORIGIN", origin["path"]),
                           ("PROCEDURE", origin["procedure"])])
        if unit in report["unit_exports"]:
            fields.append(("EXPORTS", ";".join(report["unit_exports"][unit])))
        if fields:
            properties = "".join(f"\n  VIVE_{key} {_literal(value)}" for key, value in fields)
            parts.append(f'set_source_files_properties("${{CMAKE_CURRENT_LIST_DIR}}/{unit}" PROPERTIES{properties})\n')
    return "".join(parts).encode()


def _emit_file(source, output, symbols):
    with tempfile.TemporaryDirectory() as tmp:
        generated = Path(tmp)
        report = _api.export(source, symbols, generated)
        for path in generated.iterdir():
            publish_if_changed(output / path.name, path.read_bytes())
    exports = {entry["symbol"] + ".c": [entry["symbol"]] for entry in report["exports"]}
    runtime = ["runtime.c"] if any(entry["runtime"] for entry in report["exports"]) else []
    return dict(sources=report["sources"], units=list(exports), runtime=runtime, origins={}, unit_exports=exports)


def _emit_isolated(project, output, *, cache_key, reuse_from, seed_from):
    from .tools.packages.build import main as package_main

    options = _api._cache_options(None, cache_key, reuse_from, seed_from)
    args = ["emit", str(project), "-o", str(output), *map(str, options)]
    report = {}
    status = package_main(args, compiler_path=_api.compiler, report=report.update)
    if status:
        raise SystemExit(status)
    return report


def stage(source: Path, output: Path, symbols: dict[str, str], depfile: Path | None = None,
          *, timings: Path | None = None, cache_key: str | None = None,
          reuse_from: Path | None = None, seed_from: Path | None = None,
          emit=_api.export_package) -> list[Path]:
    if timings is not None:
        start, cpu = time.perf_counter(), sum(os.times()[:4])
    licenses = _api._licenses()
    tools = _api.runtime.parent / "tools"
    inputs = [Path(__file__), Path(_api.__file__), _api._ROOT / "__init__.py", _api.compiler,
              _api._ROOT / "version",
              tools / "__init__.py", tools / "native_build_inputs.py"]
    if symbols:
        report = _emit_file(source, output, symbols)
    else:
        report = emit(source, output, cache_key=cache_key, reuse_from=reuse_from, seed_from=seed_from)
        inputs.append(_api._ROOT / "compiler-release")
        inputs.extend((tools / "packages").glob("*.py"))
    inputs.extend(_source_inputs(report["sources"]))

    for path in [*_api.runtime.glob("*.h"), *(_api.runtime / name for name in report["runtime"])]:
        inputs.append(path)
        publish_if_changed(output / "runtime" / path.name, path.read_bytes())
    for name in ("LICENSE", "NOTICE"):
        inputs.append(licenses / name)
        publish_if_changed(output / name, (licenses / name).read_bytes())

    fragment = output / "sources.cmake"
    publish_if_changed(fragment, _source_list(report))
    # Ninja collapses ".." lexically. Keep symlink spellings, but list each
    # build node only once when imports also name it through a relative path.
    dependencies = sorted({Path(os.path.abspath(p)) for p in inputs})
    if depfile is not None:
        deps = " ".join(map(_dep, watched_inputs(dependencies)))
        publish_if_changed(depfile, f"{_dep(fragment)}: {deps}\n".encode())
    if timings is not None:
        elapsed = dict(wall_seconds=time.perf_counter() - start, cpu_seconds=sum(os.times()[:4]) - cpu,
                       units=len(report["units"]))
        if not symbols:
            for key in ("seed_status", "seed_seconds", "cache_entry", "data_seconds"):
                if key in report:
                    elapsed[key] = report[key]
            if "data_seconds" in report:
                elapsed["evaluated"] = len(report["evaluated"])
            elapsed.update(checked=len(report["checked"]), planned=len(report["planned"]),
                           plan_workers=report["plan_workers"],
                           rendered=len(report["optimized"]), check_seconds=report["check_seconds"],
                           wait_seconds=report["wait_seconds"],
                           plan_seconds=report.get("plan_seconds", 0), render_seconds=report.get("render_seconds", 0))
        timings.write_text(json.dumps(elapsed, indent=2) + "\n")
    return dependencies


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Vive source file or package directory")
    parser.add_argument("output", type=Path, help="directory for staged files")
    parser.add_argument("exports", nargs="*", metavar="PROC=SYMBOL")
    parser.add_argument("--depfile", type=Path, help="Ninja dependencies for sources.cmake")
    parser.add_argument("--timings", type=Path, help="write staging times and work counts as JSON")
    parser.add_argument("--cache-key", help="share a writable package cache across checkouts")
    prior = parser.add_mutually_exclusive_group()
    prior.add_argument("--reuse-from", type=Path, help="read cached work from another package checkout")
    prior.add_argument("--seed-from", type=Path, help="initialize an empty cache from another package checkout")
    parser.add_argument("--print-inputs", action="store_true", help="print one build input per line")
    args = parser.parse_args()
    symbols = {}
    for pair in args.exports:
        proc, _, symbol = pair.partition("=")
        if not proc or not symbol or proc in symbols:
            parser.error(f"expected a unique PROC=SYMBOL, got {pair!r}")
        symbols[proc] = symbol
    if not symbols and args.source.suffix == ".vive" and not args.source.is_dir():
        parser.error("a source file requires at least one PROC=SYMBOL")
    if symbols and (args.cache_key is not None or args.reuse_from or args.seed_from):
        parser.error("--cache-key, --reuse-from and --seed-from require a package")
    try:
        inputs = stage(args.source, args.output, symbols, args.depfile, timings=args.timings,
                       cache_key=args.cache_key, reuse_from=args.reuse_from, seed_from=args.seed_from,
                       emit=_emit_isolated if sys.flags.isolated else _api.export_package)
    except subprocess.CalledProcessError as err:
        parser.exit(err.returncode, err.stderr)
    if args.print_inputs:
        print(*inputs, sep="\n")


if __name__ == "__main__":
    main()
