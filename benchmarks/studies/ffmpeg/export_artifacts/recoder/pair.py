"""Compare complete recoder exports and Clang ELF objects across Core unification."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.export_artifacts.compiler import tools
from benchmarks.studies.ffmpeg.export_artifacts.run import compile_object, elf_text_and_relocations, emit, recoder_sources
from benchmarks.studies.ffmpeg.prepare import stage_snapshot

ISSUERS = {"before": "b5df8260", "after": "c6014b6e"}
CATALOG = HERE.parents[1] / "reservation_products/issuers"


def compiler_source(args, arm):
    key = ISSUERS[arm]
    record = json.loads((CATALOG / (key + ".json")).read_text())
    supplied = getattr(args, arm + "_core")
    if supplied:
        return supplied.resolve(), {"requested_revision": record["revision"], "source": "supplied Core build"}
    shared = args.sources or args.cache / "historical/sources"
    source = stage_snapshot(args.repo, shared / "reservation-products/issuers",
                            key, record["base"], record, with_ffmpeg=False)
    return source / "core", {"revision": record["revision"], "source": "public Git"}


def migrated_source(original, destination, grants):
    shutil.copytree(original, destination, dirs_exist_ok=True)
    removed = 0
    for grant in grants:
        path = destination / grant
        contents = path.read_bytes()
        migrated = contents.removeprefix(b"import storage\n")
        removed += contents != migrated
        path.write_bytes(migrated)
    return destination, removed


def compare(args, cores, native, study, sources, work):
    rows = []
    for name in study["variants"] if args.all else ("nominal-input",):
        grants = study["variants"][name].get("grants", study["grants"])
        arms, objects, sections = {}, {}, {}
        for arm in ISSUERS:
            folder = work / name / arm
            folder.mkdir(parents=True, exist_ok=True)
            port, removed = sources[name], 0
            if arm == "after":
                port, removed = migrated_source(port, folder / "source", grants)
            source = folder / "recode_mpeg4.c"
            source.write_bytes(emit(native[arm], port / "recode/driver.vive", "recode_mpeg4",
                                    *(port / grant for grant in grants)))
            obj = source.with_suffix(".o")
            compile_object(args.cc, cores[arm], source, obj, "normal")
            sections[arm] = elf_text_and_relocations(obj)
            objects[arm] = obj.read_bytes()
            arms[arm] = {"generated_c_bytes": source.stat().st_size, "object_bytes": len(objects[arm]),
                         "machine_text_bytes": len(sections[arm][0]), "storage_imports_removed": removed}
        rows.append({"variant": name, "arms": arms, "complete_objects_equal": objects["before"] == objects["after"],
                     "machine_text_equal": sections["before"][0] == sections["after"][0],
                     "relocations_equal": sections["before"][1] == sections["after"][1]})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/ffmpeg-exports")
    parser.add_argument("--sources", type=Path, help="shared source-built Core issuer cache")
    parser.add_argument("--before-core", type=Path, help="prebuilt b5df8260c core/ directory")
    parser.add_argument("--after-core", type=Path, help="prebuilt c6014b6e7 core/ directory")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--all", action="store_true", help="include the two earlier source forms")
    parser.add_argument("--stage-only", action="store_true", help="recover the public compiler and program inputs")
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args()
    study, sources = recoder_sources(args.repo, args.cache)
    cores, issuers = {}, {}
    for arm in ISSUERS:
        cores[arm], issuers[arm] = compiler_source(args, arm)
    if args.stage_only:
        print(json.dumps({arm: str(path) for arm, path in cores.items()}, indent=2))
        return
    native = {arm: tools(core.parent, args.lake, ("nativeC",)) / "nativeC" for arm, core in cores.items()}
    with tempfile.TemporaryDirectory(prefix="vive-recorder-pair-") as temporary:
        work = args.artifacts.resolve() if args.artifacts else Path(temporary)
        work.mkdir(parents=True, exist_ok=True)
        start = perf_counter_ns()
        rows = compare(args, cores, native, study, sources, work)
        report = {"issuers": issuers, "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                  "rows": rows, "observer_ns": perf_counter_ns() - start}
        rendered = json.dumps(report, indent=2) + "\n"
        if args.artifacts:
            (work / "report.json").write_text(rendered)
        print(rendered, end="")


if __name__ == "__main__":
    main()
