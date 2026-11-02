"""Reissue the media and field exports used in the opposite-endian comparison."""
import argparse
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

SOURCE = json.loads((HERE / "sources.json").read_text())
TIMING = Path("core/bench/optimizer/literal-bytes/timing")
CASES = {
    "png_header": ("ports/ffmpeg/png_file.vive", "png_file_header"),
    "png_plan": ("ports/ffmpeg/png_file.vive", "png_file_plan"),
    "flac_stream_fields": ("ports/ffmpeg/flac_framing.vive", "flac_stream_fields"),
    "wav_start": ("ports/ffmpeg/wav_stream.vive", "wav_stream_start"),
    "md5_init": ("core/std/md5.vive", "md5_init"),
    "md5_final": ("core/std/md5.vive", "md5_final"),
    "byte_compare": ("ports/defradb/unique_index/compare.vive", "byte_compare"),
    "mixed_fields": ("fields.vive", "mixed"),
}
COMPILERS = (("clang-18", "clang++-18"), ("gcc-13", "g++-13"))


def load_program(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source(args):
    target = args.cache / "inputs"
    with issuer_lock(target):
        if target.is_dir():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            stage = Path(temporary) / "inputs"
            stage.mkdir()
            for name in dict.fromkeys(path for path, _ in CASES.values() if path != "fields.vive"):
                restore_program(args.repo, SOURCE["measured_source"], name, stage)
            archive(args.repo, SOURCE["measured_source"], [str(TIMING)], stage)
            generator = SOURCE["fixture_generator"]
            archive(args.repo, SOURCE["published"], [generator, "core/bench/byte-views/packed.py"], stage)
            (stage / "fields.vive").write_text(load_program("endian_fixture", stage / generator).program())
            stage.rename(target)
    return target


def issuer(args, role):
    core = getattr(args, role.replace("-", "_") + "_core")
    if core is None:
        base = SOURCE["equivalent_parent"]
        if role == "parent":
            core = prepare_core(args.repo, args.issuer_cache, base)
        else:
            core = prepare_core(args.repo, args.issuer_cache, base + "-endian-" + role,
                                base=base, patch=HERE / (role + ".patch"))
    with issuer_lock(core / ".lake/build/field-issuer"):
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def compiler_units(args, cores, inputs):
    target = args.cache / "compiler-inputs"
    with issuer_lock(target):
        if target.is_dir():
            return target
        expected = json.load(gzip.open(HERE / "issued.json.gz", "rt"))["compile"]
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            stage = Path(temporary) / "compiler-inputs"
            stage.mkdir()
            for case, (path, procedure) in CASES.items():
                for arm, core in cores.items():
                    name = case + "-" + arm + ".c"
                    result = subprocess.check_output([core / ".lake/build/bin/nativeC", "export",
                                                      inputs / path, procedure, "vive_measure"])
                    if result != expected[name].encode():
                        raise ValueError(("different original export", name))
                    (stage / name).write_bytes(result)
            stage.rename(target)
    return target


def compact_runtime(args, core):
    target = args.cache / "compact-runtime"
    with issuer_lock(target):
        if target.is_dir():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            stage = Path(temporary)
            runtime = stage / "core/runtime"
            shutil.copytree(core / "runtime", runtime)
            apply_patch(stage, HERE / "compact-runtime.patch")
            runtime.rename(target)
    return target


def media_command(*argv):
    # The measured wrapper stripped nativeC stdout before saving each export.
    if "-c" in argv:
        source_path = Path(argv[argv.index("-c") + 1])
        if source_path.name == "clock.c":
            # The clock's assert embeds __FILE__ in the linked program.
            argv = (argv[0], f"-fmacro-prefix-map={source_path}={SOURCE['measured_clock_path']}", *argv[1:])
    return subprocess.check_output(argv, text=True).strip()


def media(args):
    target = args.cache / "media-linked"
    with issuer_lock(target):
        if target.is_dir():
            return target
        inputs = source(args)
        operator = load_program("literal_media", inputs / TIMING / "measure.py")
        operator.run = media_command
        rustc = args.rustc or subprocess.check_output(["rustup", "which", "--toolchain", "1.95.0", "rustc"], text=True).strip()
        cores = {role: issuer(args, role) for role in ("parent", "per-site", "final")}
        expected = json.load(gzip.open(HERE / "issued.json.gz", "rt"))["media"]
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            stage = Path(temporary) / "media-products"
            for edition in ("per-site", "final"):
                for cc, cxx in COMPILERS:
                    out = stage / edition / cc
                    out.mkdir(parents=True)
                    operator.build(argparse.Namespace(cc=cc, cxx=cxx, rustc=rustc, out=out,
                                                      parent_core=cores["parent"], candidate_core=cores[edition],
                                                      ports=inputs / "ports/ffmpeg"))
                    for name, text in expected[edition].items():
                        if (out / name).read_text() != text:
                            raise ValueError(("different original media export", cc, edition, name))
            for key in SOURCE["original_linked_bytes"]:
                if (stage / "per-site" / key).read_bytes() != (stage / "final" / key).read_bytes():
                    raise ValueError(("final and per-site media programs differ", key))
            stage.rename(target)
    return target


def arguments(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/endian-fields")
    parser.add_argument("--issuer-cache", type=Path)
    for role in ("parent", "per-site", "final"):
        parser.add_argument("--" + role + "-core", type=Path)
    parser.add_argument("--lake", default=os.environ.get("VIVE_BENCH_LAKE", "lake"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"))
