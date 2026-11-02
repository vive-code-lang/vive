"""Restore the original Matroska, LUT and Sobel inputs and the issuers that scored them."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, build_issuer, issuer_lock, prepare_core

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "sources"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
CARRIER = "3cab5ec8103c83094e5532ee0e3a1697aa0284f4"
DECIMAL = "ports/ffmpeg/mkv_mux/duration.vive"
ASCII = "core/std/ascii.vive"
LUT = "ports/ffmpeg/avfilter/lut"
SUPPORT = ["ports/ffmpeg/native_exports.py", "ports/ffmpeg/avutil/local_exports.py",
           "ports/ffmpeg/avutil/local_exports.h"]
STREAM = "ports/ffmpeg/results/h264-idct/streams/baseline.h264"
ISSUERS = {
    "decimal": ("ae38400a3384e3445d2ff41f18c46f34679fff86", None, None),
    "prior": ("f1fc28fed5e1450c1caa1d04ff08f7180c7ec3dc", None, None),
    "multiview": ("a3b569078a4235678e529d248e4ce26e73dea68e",
                  "f1fc28fed5e1450c1caa1d04ff08f7180c7ec3dc", "multiview-issuer.patch"),
    "map": ("b483cc4ad0d89303b76fa7acf64455a41df331b9", None, None),
    "map-trial": ("6ccc0a4cdad54e55ca585651379f94ec7d960b02",
                  "b483cc4ad0d89303b76fa7acf64455a41df331b9", "lut-map-issuer.patch"),
    "extent": ("04479ca45bfeaee61f710080fe4b14c1ecdf2764", None, None),
    "before": (BEFORE, None, None), "after": (AFTER, None, None),
}
SOBEL = HERE.parent / "sobel_frames"
RECIPES = {
    "prior-decimal": ("b5b940a96258b36d084d2b51f7f49df00b9e6466", [DECIMAL], []),
    "strict": ("2179f79cfdef188071ea4e763c79852d96cf2a01", [DECIMAL, ASCII], []),
    "saturating": ("2179f79cfdef188071ea4e763c79852d96cf2a01", [DECIMAL, ASCII], ["saturating-decimal.patch"]),
    "map": (CARRIER, SUPPORT + [STREAM], ["table-port.patch"]),
    "slice": (CARRIER, SUPPORT + [STREAM], ["table-port.patch", "slice-dispatch.patch"]),
}


def issuer(args, name):
    if name in args.issuers:
        return args.issuers[name]
    pin, base, patch = ISSUERS[name]
    options = dict(base=base, patch=ASSETS / patch if patch else None)
    if args.stage_only:
        return prepare_core(args.repo, args.cache, pin, **options)
    return build_issuer(args.repo, args.cache, pin, args.lake, **options)


def inputs(args, name, edition):
    target = args.cache / "board-marked" / "source" / (name + ("-unified" if edition == "after" else ""))
    with issuer_lock(target):
        if not target.is_dir():
            with TemporaryDirectory(dir=target.parent) as tmp:
                stage = Path(tmp) / "source"
                stage.mkdir()
                if name == "sobel":
                    shutil.copy2(SOBEL / "rows.vive", stage)
                    shutil.copy2(SOBEL / "vive_sobel.h", stage)
                else:
                    base, paths, patches = RECIPES[name]
                    archive(args.repo, base, paths + ["LICENSE", "NOTICE"], stage)
                    for patch in patches:
                        apply_patch(stage, ASSETS / patch, "--whitespace=nowarn")
                if edition == "after":
                    for source in stage.rglob("*.vive"):
                        source.write_text(source.read_text().replace("import storage\n", ""))
                    if name == "slice":
                        # The unified runtime and local-export host header are issued as a pair.
                        archive(args.repo, AFTER, SUPPORT, stage)
                stage.rename(target)
    return target


def emit(core, source, procedure, symbol, unit):
    with unit.open("wb") as output:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", source, procedure, symbol],
                       cwd=core, stdout=output, check=True)
