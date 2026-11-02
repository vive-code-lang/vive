"""Restore the exact bounded-copy and loan-aware issuers and the common registered port."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil

from benchmarks.build import build_compiler
from benchmarks.source_patches import apply_patch
from benchmarks.studies.core.checked_lanes.issuers import prepare as checked_issuer
from benchmarks.toolchain_sources import archive, issuer_lock

HERE = Path(__file__).resolve().parent
SOURCE = "71cc8e3a046d69aa46287a617b2ef598c33fdf7d"
PORT = Path("ports/ffmpeg/avutil/backptr")
PINS = {"held": "352b1d65e52dd3089265f60c43274a0bb52ccb81",
        "loans": "ef2e443e416e050905ae867c1890bd95b82ff261"}


def issuer(args, role):
    if role in args.issuers:
        return args.issuers[role]
    if role not in PINS:
        return checked_issuer(args.repo, args.cache, role, lake=args.lake, source_only=args.stage_only)
    target = args.cache / "mszh-issuers" / PINS[role]
    with issuer_lock(target):
        if not target.is_dir():
            base = checked_issuer(args.repo, args.cache, "adad55a7", lake=args.lake, source_only=True)
            with TemporaryDirectory(dir=target.parent) as temporary:
                stage = Path(temporary) / "source"
                shutil.copytree(base, stage / "core", ignore=shutil.ignore_patterns(".lake"))
                apply_patch(stage, HERE / "bounded-copy.patch", "--whitespace=nowarn")
                if role == "loans":
                    apply_patch(stage, HERE / "byte-loan.patch", "--whitespace=nowarn")
                stage.rename(target)
        core = target / "core"
        if not args.stage_only and not (core / ".lake/build/bin/nativeC").is_file():
            build_compiler(core, args.lake)
    return core


def port(args, role):
    target = args.cache / "mszh-marked" / ("unified-source" if role == "after" else "source")
    with issuer_lock(target):
        if not target.is_dir():
            with TemporaryDirectory(dir=target.parent) as temporary:
                source = Path(temporary) / "port"
                source.mkdir()
                files = [str(PORT / n) for n in ("build.py", "backptr.vive", "ffmpeg.patch", "vive_backptr.h",
                                                  "media.c", "observe.c")]
                archive(args.repo, SOURCE, ["LICENSE", "NOTICE", "core/std/byte_io.vive", *files], source)
                if role == "after":
                    for program in source.rglob("*.vive"):
                        program.write_text(program.read_text().replace("import storage\n", ""))
                source.rename(target)
    return target / PORT


def producer_executable(core, cache, role):
    """Give the original builder its expected executable-relative runtime on portable SDKs."""
    native = core / ".lake/build/bin/nativeC"
    if not native.is_symlink():
        return native
    target = cache / "mszh-marked/issuer-views" / role / "core"
    view = target / ".lake/build/bin/nativeC"
    with issuer_lock(target):
        if not target.is_dir():
            with TemporaryDirectory(dir=target.parent) as temporary:
                stage = Path(temporary) / "core"
                binary = stage / ".lake/build/bin/nativeC"
                binary.parent.mkdir(parents=True)
                (stage / "runtime").symlink_to(core / "runtime", target_is_directory=True)
                shutil.copy2(native, binary)
                stage.rename(target)
    return view
