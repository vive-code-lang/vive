"""Build the source-pinned FFmpeg Sobel graph residents on one held SDK."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from benchmarks.source_patches import apply_patch
from benchmarks.studies.core.checked_lanes.issuers import prepare as compiler
from benchmarks.studies.ffmpeg.reservation_products.sdk import compile_unit, recipe
from benchmarks.toolchain_sources import issuer_lock

HERE = Path(__file__).resolve().parent
INPUTS = HERE / "source"
FRAME = HERE.parent / "sobel_frames"
LANES = HERE.parents[1] / "core/checked_lanes"
OLD_CALLBACK = "8d6856fa5215cbe97fb309e636dbb5079051fecf"
OLD_SQRT = "1667da9ec67536e287c3eca95ac5dce9fbf356cb"
ACTORS = {
    "callback": ("callback", OLD_CALLBACK, False),
    "typed": ("typed", OLD_SQRT, False),
    "fixed": ("fixed", OLD_SQRT, True),
    "reference": ("fixed", "f916623e", True),
    "held": ("fixed", "ca489a5e", True),
    "new": ("fixed", "683fe726", True),
    "before": ("fixed", "before", True),
    "after": ("unified", "after", True),
}
HISTORICAL = {"sqrt": ("stock", "callback", "typed"), "multiview": ("stock", "fixed", "scalar", "wide"),
              "fma": ("reference", "held", "null", "new")}
SHIPPING = ("stock", "before", "after", "cpp", "rust")


def execute(cmd, **kwargs):
    subprocess.run(cmd, check=True, **kwargs)


def sources(cache, shape):
    target = cache / "sobel-graphs/source" / shape
    with issuer_lock(target):
        if not target.is_dir():
            with TemporaryDirectory(dir=target.parent) as temporary:
                stage = Path(temporary) / "source"
                stage.mkdir()
                for name in ("rows.vive", "vive_sobel.h"):
                    shutil.copyfile(FRAME / name, stage / name)
                shutil.copyfile(INPUTS / "sobel_adapter.h", stage / "sobel_adapter.h")
                if shape in ("typed", "callback"):
                    apply_patch(stage, INPUTS / "typed.patch", "--whitespace=nowarn")
                if shape == "callback":
                    apply_patch(stage, INPUTS / "callback.patch", "--whitespace=nowarn")
                if shape == "unified":
                    rows = stage / "rows.vive"
                    rows.write_text(rows.read_text().replace("import storage\n", ""))
                stage.rename(target)
    return target


def provider(role, src, core, dest, cc):
    shape, _, fma = ACTORS[role]
    variants = [("sobel_row", "sobel_row", [])]
    if fma:
        variants += [(p, p, []) for p in ("sobel_byte", "sobel_icl", "sobel_half_le", "sobel_half_be")]
        variants.append(("sobel_icl_fma", "sobel_icl", ["-mfma"]))
    program = src / "rows.vive"
    grants = ["--trust-foreign-module", program] if shape == "callback" else []
    includes = ["-include", src / "root.h"] if shape == "callback" else []
    objects = []
    for symbol, proc, flags in variants:
        unit, obj = dest / (symbol + ".c"), dest / (symbol + ".o")
        with unit.open("wb") as output:
            execute([core / ".lake/build/bin/nativeC", "export", program, proc, "vive_" + symbol, *grants],
                    cwd=core, stdout=output)
        execute([cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno", *flags, "-I", core / "runtime",
                 *includes, "-include", src / "vive_sobel.h", "-c", unit, "-o", obj])
        objects.append(obj)
    execute(["ar", "rcs", dest / "libvive_sobel.a", *objects])


def registration(sdk, source, dest, fma):
    upstream = (sdk / "src").resolve()
    tree = dest / "src/libavfilter"
    tree.mkdir(parents=True)
    for name in ("vf_convolution.c", "convolution.h"):
        shutil.copyfile(upstream / "libavfilter" / name, tree / name)
    apply_patch(dest / "src", INPUTS / "ffmpeg.patch", "--include=libavfilter/convolution.h")
    flags = ["-DCONFIG_LIBVIVE_SOBEL=1", "-I" + str(source)]
    if fma:
        flags.append("-DVIVE_SOBEL_FMA_ROW=1")
    compile_unit(sdk, upstream, dest / "src", "libavfilter/vf_convolution", dest / "vf_convolution.o",
                 flags, dest / "registration.log")
    shutil.copyfile(sdk / "libavfilter/libavfilter.a", dest / "libavfilter.a")
    execute(["ar", "rcs", dest / "libavfilter.a", dest / "vf_convolution.o"])


def link(sdk, resident_object, output, avfilter=None, rows=None):
    cmd = recipe(sdk, "ffprobe_g", "libavformat/libavformat.a")
    cmd = [x for x in cmd if not (x.startswith("fftools/") and x.endswith(".o"))]
    cmd.insert(1, resident_object)
    cmd[cmd.index("-o") + 1] = output
    if avfilter is not None:
        cmd[cmd.index("-lavfilter")] = avfilter
        cmd.append(rows)
    execute(cmd, cwd=sdk)


def operator(args, products):
    obj = products / "sobel-resident.o"
    with issuer_lock(obj):
        if not obj.is_file():
            execute([args.cc, "-std=c11", "-O2", "-I", args.stock_sdk, "-I", args.stock_sdk / "src",
                     "-c", INPUTS / "resident.c", "-o", obj])
    return obj


def original_controls(products, core, cc):
    experiment = INPUTS / "experiments/icl-interior/build.py"
    spec = spec_from_file_location("sobel_interior", experiment)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    module.PORT = sources(products.parents[1], "fixed")
    out = products / "interior"
    with issuer_lock(out):
        if not out.is_dir():
            with TemporaryDirectory(dir=products) as temporary:
                stage = Path(temporary) / "interior"
                module.build(products / "fixed", core / "runtime", cc, stage)
                stage.rename(out)
    return out


def language_control(role, dest, base, args):
    obj = dest / "sobel_icl_fma.o"
    if role == "cpp":
        execute([args.cxx, "-std=c++20", "-O3", "-fPIC", "-mfma", "-ffp-contract=off", "-fno-math-errno",
                 "-c", LANES / "fixtures/sobel.cpp", "-o", obj])
    else:
        execute([args.rustc, "--edition=2021", "--crate-type=lib", "-C", "opt-level=3", "-C", "target-feature=+fma",
                 "-C", "panic=abort", "--emit=obj", LANES / "fixtures/sobel.rs", "-o", obj])
    archive = dest / "libvive_sobel.a"
    shutil.copyfile(base / "libvive_sobel.a", archive)
    execute(["ar", "rcs", archive, obj])
    return archive


def stage(args, selected):
    required = {r for r in selected if r in ACTORS}
    if "scalar" in selected or "wide" in selected:
        required.add("fixed")
    if "cpp" in selected or "rust" in selected:
        required.add("before")
    cores = {}
    for role in sorted(required):
        shape, issuer, _ = ACTORS[role]
        source = sources(args.cache, shape)
        core = args.issuers.get(issuer) or compiler(args.repo, args.cache, issuer, lake=args.lake, source_only=args.stage_only)
        cores[role] = (source, core)
    return cores


def build(args, selected, cores):
    products = args.cache / "sobel-graphs/products"
    products.mkdir(parents=True, exist_ok=True)
    obj = operator(args, products)
    residents = {}
    for role in ("stock", *cores, *[r for r in ("scalar", "wide", "cpp", "rust") if r in selected]):
        dest = products / role
        with issuer_lock(dest):
            if not (dest / "resident").is_file():
                with TemporaryDirectory(dir=products) as temporary:
                    output = Path(temporary) / "actor"
                    output.mkdir()
                    if role == "stock":
                        link(args.stock_sdk, obj, output / "resident")
                    elif role in cores:
                        source, core = cores[role]
                        provider(role, source, core, output, args.cc)
                        registration(args.stock_sdk, source, output, ACTORS[role][2])
                        link(args.stock_sdk, obj, output / "resident", output / "libavfilter.a", output / "libvive_sobel.a")
                    elif role in ("scalar", "wide"):
                        controls = original_controls(products, cores["fixed"][1], args.cc)
                        link(args.stock_sdk, obj, output / "resident", products / "fixed/libavfilter.a",
                             controls / role / "libvive_sobel.a")
                    else:
                        base = products / "before"
                        archive = language_control(role, output, base, args)
                        link(args.stock_sdk, obj, output / "resident", base / "libavfilter.a", archive)
                    output.rename(dest)
        residents[role] = dest / "resident"
    if "null" in selected:
        residents["null"] = residents["held"]
    return residents
