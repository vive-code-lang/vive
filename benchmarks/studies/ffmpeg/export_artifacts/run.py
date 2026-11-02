"""Measure generated C and native objects from historical FFmpeg procedures."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from benchmarks.studies.ffmpeg.export_artifacts.compiler import tools

SANITIZERS = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
ENTRIES = ("disc_dvd_decode", "disc_dvd_encode", "disc_bd_decode", "disc_bd_encode")
DISC_FORMS = {
    "literal": ("original", "result", "minimal", "product"),
    "forward": ("baseline", "minimal_shadow", "product_shadow", "product_nested_tag"),
}
DISC_COMPILERS = {"literal": "issuer-disc-literal", "forward": "issuer-s302m"}
TRANSCODE_DIR = Path("ports/ffmpeg/transcode")
RESEARCH_DIR = Path("ports/ffmpeg/results/transcode/ergonomics")


def compiler(args):
    if args.native_c:
        return args.native_c.resolve()
    if args.study in DISC_COMPILERS:
        from benchmarks.studies.ffmpeg.audio_products.prepare import stage
        source = stage(args.repo, args.cache / "audio-products", DISC_COMPILERS[args.study])
    else:
        record = json.loads((HERE / "compilers/sources.json").read_text())[args.study]
        source = stage_snapshot(args.repo, args.cache / "compilers", args.study, record["base"],
                                record, with_ffmpeg=False)
    return tools(source, args.lake, ("nativeC",)) / "nativeC"


def apply_patch(directory, patch):
    subprocess.run(["git", "apply", "--whitespace=nowarn", "-"], input=patch, cwd=directory,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(directory.parent)}, check=True)


def disc_source(work, variant, patch):
    root = work / variant / "ports/ffmpeg/pcm/disc"
    owned, framing = root / "owned", root / "framing"
    owned.mkdir(parents=True, exist_ok=True)
    framing.mkdir(exist_ok=True)
    source = owned / "owner.vive"
    shutil.copyfile(HERE / "disc/owner.vive", source)
    shutil.copyfile(HERE / "disc/framing.vive", framing / "framing.vive")
    if patch:
        apply_patch(owned, (HERE / "disc" / patch).read_bytes())
    return source


def emit(native, driver, entry, *modules):
    grants = [item for module in modules for item in ("--trust-foreign-module", module)]
    return subprocess.check_output(
        [native, "export", driver, entry, "vive_" + entry, *grants],
        cwd=native.parents[3],
    )


def compile_object(cc, core, source, obj, profile):
    flags = SANITIZERS if profile == "san" else []
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime",
                    *flags, "-c", source, "-o", obj], check=True)


def elf_text_and_relocations(obj):
    text = obj.with_suffix(".text")
    subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", obj, text], check=True)
    dump = subprocess.check_output(["objdump", "-r", obj], text=True)
    relocations = dump.partition("file format ")[2].split("\n", 1)[1].strip()
    return text.read_bytes(), relocations


def disc_expectations(study, history, name, profile, entry):
    if study == "forward":
        original = history["expected"][profile][name][entry]
        fields = {"source_c_bytes": "generated_bytes", "source_c_lines": "generated_lines",
                  "machine_text_bytes": "machine_bytes", "machine_text_equal": "machine_equal",
                  "relocations_equal": "relocations_equal"}
        return {field: original[original_field] for field, original_field in fields.items()}

    baseline = name == "original"
    original = history["expected"][profile][entry]["result" if baseline else name]
    position = 0 if baseline else 1
    expected = {field: original[field][position]
                for field in ("source_c_bytes", "source_c_lines", "machine_text_bytes")}
    if not baseline:
        expected.update({field: original[field] for field in ("machine_text_equal", "relocations_equal")})
    return expected


def disc(args, native, work):
    history = json.loads((HERE / "disc/history.json").read_text())[args.study]
    variants = DISC_FORMS[args.study]
    entries = ENTRIES if args.all else (args.entry,)
    baseline, rows = {}, []
    for name in variants:
        source = disc_source(work, name, history["variants"][name])
        for entry in entries:
            generated = emit(native, source, entry, source)
            c_file = work / name / (entry + ".c")
            c_file.write_bytes(generated)
            for profile in ("normal", "san"):
                obj = work / name / (entry + "-" + profile + ".o")
                compile_object(args.cc, native.parents[3], c_file, obj, profile)
                text, relocations = elf_text_and_relocations(obj)
                if name == variants[0]:
                    baseline[entry, profile] = text, relocations
                original_text, original_relocations = baseline[entry, profile]
                values = {
                    "source_c_bytes": len(generated), "source_c_lines": len(generated.splitlines()),
                    "machine_text_bytes": len(text), "object_bytes": obj.stat().st_size,
                    "machine_text_equal": text == original_text,
                    "relocations_equal": relocations == original_relocations,
                }
                expected = disc_expectations(args.study, history, name, profile, entry)
                rows.append({"variant": name, "entry": entry, "profile": profile, **values,
                             "historical_matches": {k: values[k] == v for k, v in expected.items()}})
    return rows


def transcode_sources(repo, cache):
    history = json.loads((HERE / "transcode.json").read_text())
    originals = [str(TRANSCODE_DIR / name) for name in ("driver.vive", "media.vive")]
    controls = [v["patch"] for v in history["variants"].values() if v["patch"]]
    controls.append(str(RESEARCH_DIR / "research/lower.py"))
    staged = {}
    for label, revision, files in (("original", history["source"], originals),
                                   ("controls", history["evidence"], controls)):
        staged[label] = stage_snapshot(repo, cache / "transcode-inputs", label, revision,
                                       {"revision": revision, "files": files}, with_ffmpeg=False)
    return history, staged


def transcode(args, native, work):
    history, staged = transcode_sources(args.repo, args.cache)
    expand = runpy.run_path(str(staged["controls"] / RESEARCH_DIR / "research/lower.py"))["lower"]
    common = work / "transcode.c"
    rows, baseline = [], {}
    for name, spec in history["variants"].items():
        tree = work / name
        directory = tree / TRANSCODE_DIR
        directory.mkdir(parents=True, exist_ok=True)
        driver, media = directory / "driver.vive", directory / "media.vive"
        for path in (driver, media):
            shutil.copyfile(staged["original"] / TRANSCODE_DIR / path.name, path)
        if spec["patch"]:
            patch = staged["controls"] / spec["patch"]
            apply_patch(tree, patch.read_bytes())
            if patch.name.startswith("proposed-"):
                media.write_text(expand(media.read_text()))
        generated = emit(native, driver, "transcode", media)
        common.write_bytes(generated)
        (tree / "driver.c").write_bytes(generated)
        for profile, key in (("normal", "ordinary_object"), ("san", "sanitizer_object")):
            obj = tree / (profile + ".o")
            compile_object(args.cc, native.parents[3], common, obj, profile)
            data = obj.read_bytes()
            if name == "base":
                baseline[profile] = generated, data
            base_code, base_object = baseline[profile]
            expected = spec["expected"]
            values = {"source_c_bytes": len(generated), "object_bytes": len(data),
                      "generated_c_identical": generated == base_code, "object_equal": data == base_object}
            original = {"source_c_bytes": expected["generated_c_bytes"], "object_bytes": expected[key]["bytes"],
                        "generated_c_identical": expected["generated_c_identical"],
                        "object_equal": expected[key]["object_equal"]}
            rows.append({"variant": name, "profile": profile, "source_form": spec["source_form"], **values,
                         "historical_matches": {k: values[k] == v for k, v in original.items()}})
    return rows


def recoder_sources(repo, cache):
    directory = HERE / "recoder"
    record = json.loads((directory / "study.json").read_text())
    staged = {}
    for name, variant in record["variants"].items():
        snapshot = {"revision": record["source"], "files": variant.get("source_files", record["source_files"]),
                    "git_files": variant.get("git_files", {})}
        patch = directory / variant["patch"] if "patch" in variant else None
        staged[name] = stage_snapshot(repo, cache / "recoder-inputs", name, record["source"],
                                      snapshot, patch=patch, with_ffmpeg=False) / "ports/ffmpeg"
    return record, staged


def recoder(args, native, work):
    record, staged = recoder_sources(args.repo, args.cache)
    rows = []
    for name in record["variants"] if args.all else ("nominal-input",):
        port = staged[name]
        grants = record["variants"][name].get("grants", record["grants"])
        generated = emit(native, port / "recode/driver.vive", "recode_mpeg4",
                         *(port / module for module in grants))
        destination = work / name
        destination.mkdir(exist_ok=True)
        (destination / "recode_mpeg4.c").write_bytes(generated)
        expected = record["variants"][name]["generated_c_bytes"]
        rows.append({"variant": name, "export": "recode_mpeg4", "generated_c_bytes": len(generated),
                     "historical_c_bytes": expected,
                     "historical_matches": {"generated_c_bytes": len(generated) == expected}})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=(*DISC_FORMS, "transcode", "recoder"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/ffmpeg-exports")
    parser.add_argument("--native-c", type=Path)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--entry", choices=ENTRIES, default="disc_bd_decode")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--require-historical", action="store_true")
    args = parser.parse_args()
    native = compiler(args)
    if args.prepare_only:
        if args.study == "transcode":
            transcode_sources(args.repo, args.cache)
        elif args.study == "recoder":
            recoder_sources(args.repo, args.cache)
        print(native)
        return

    start = perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-exports-") as temp:
        work = args.artifacts.resolve() if args.artifacts else Path(temp)
        work.mkdir(parents=True, exist_ok=True)
        observe = {"transcode": transcode, "recoder": recoder}.get(args.study, disc)
        rows = observe(args, native, work)
        total = sum(len(row["historical_matches"]) for row in rows)
        matched = sum(sum(row["historical_matches"].values()) for row in rows)
        report = {"study": args.study, "compiler": str(native), "elapsed_ns": perf_counter_ns() - start,
                  "matched_fields": matched, "total_fields": total, "rows": rows}
        if args.study != "recoder":
            report["cc"] = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
        rendered = json.dumps(report, indent=2) + "\n"
        if args.artifacts:
            (work / "report.json").write_text(rendered)
        print(rendered, end="")
        if args.require_historical and matched != total:
            raise SystemExit(f"{total - matched} historical fields differ")


if __name__ == "__main__":
    main()
