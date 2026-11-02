"""Reissue the original AVBuffer and AVBufferPool registrations with all 33 counters."""
from pathlib import Path
import json
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(HERE.parent)]
import command_products
import registered
from benchmarks.source_patches import apply_patch
from original import emit, signatures

PORT = Path("ports/ffmpeg/avutil")
STDLIB = "3ec18d8b5a7c645c48427f08a423ad16f8a4b918"
ISSUER = "75e05043ae1f6fa651d66ffb7004554f4bd90529"
PACKAGES = {"buffer": ("buffer.vive", "bytes.vive", "vive_buffer.h", "buffer_vive.h", "ffmpeg.patch"),
            "buffer_pool": ("pool.vive", "vive_buffer_pool.h", "buffer_pool_vive.h", "ffmpeg.patch")}
EXPORTS = {"buffer.vive": ("buffer_attach", "buffer_create", "buffer_alloc", "buffer_clone", "buffer_unref",
                           "buffer_writable", "buffer_make_writable", "buffer_resize", "buffer_replace"),
           "bytes.vive": ("buffer_copy", "buffer_zero"),
           "pool.vive": ("pool_init", "pool_get", "pool_uninit", "pool_return", "pool_opaque", "pool_last_release")}


def stage(repo, cache):
    target = cache / "sources"
    if target.is_dir():
        return target
    cache.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache) as scratch:
        tree = Path(scratch) / "inputs"
        for package, names in PACKAGES.items():
            dest = tree / PORT / package
            dest.mkdir(parents=True)
            for name in names:
                shutil.copyfile(registered.SUBJECTS / package / name, dest / name)
        apply_patch(tree, HERE / "historical.patch")
        std = tree / "core/std"
        std.mkdir(parents=True)
        for name in ("byte_ranges.vive", "byte_copy.vive", "byte_io.vive"):
            (std / name).write_bytes(subprocess.check_output(["git", "-C", repo, "show", f"{STDLIB}:core/std/{name}"]))
        tree.rename(target)
    return target


def compile_roots(tree, native, cc, dest):
    runtime = native.parents[3] / "runtime"
    libraries = {}
    for package, names in PACKAGES.items():
        folder = tree / PORT / package
        objects = []
        for name in names:
            if name not in EXPORTS:
                continue
            module = folder / name
            grants = [] if name == "bytes.vive" else ["--trust-foreign-module", module]
            for symbol in EXPORTS[name]:
                c = dest / (symbol + ".c")
                with c.open("wb") as output:
                    subprocess.run([native, "export", module, symbol, "vive_" + symbol, *grants], stdout=output, check=True)
                obj = c.with_suffix(".o")
                subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-I", runtime, "-c", c, "-o", obj], check=True)
                objects.append(obj)
        library = dest / ("libvive_" + package + ".a")
        subprocess.run(["ar", "rcs", library, *objects], check=True)
        libraries[package] = library
    obj = dest / "runtime.o"
    subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-pthread", "-I", runtime, "-c", runtime / "runtime.c", "-o", obj], check=True)
    return libraries, obj


def role_products(tree, stock, dest, packages, libraries, runtime, cc):
    upstream = (stock / "src").resolve()
    dest.mkdir()
    host = dest / "src/libavutil/buffer.c"
    host.parent.mkdir(parents=True)
    shutil.copyfile(upstream / "libavutil/buffer.c", host)
    for name in packages:
        apply_patch(dest / "src", tree / PORT / name / "ffmpeg.patch", "--include=libavutil/buffer.c")
    (dest / "config.h").write_text((stock / "config.h").read_text() + "\n" +
        "".join("#define CONFIG_LIBVIVE_" + name.upper() + " 1\n" for name in packages))
    original = upstream / "libavutil/buffer.c"
    commands = subprocess.check_output(["make", "-snW", original, "V=1", "libavutil/buffer.o"], cwd=stock, text=True)
    command, = [shlex.split(line) for line in commands.splitlines() if " -o libavutil/buffer.o " in line]
    for i, arg in enumerate(command):
        if arg.endswith("/buffer.c"):
            command[i] = host
        elif arg.endswith("/buffer.d"):
            command[i] = dest / "buffer.d"
    member = dest / "buffer.o"
    command[command.index("-o") + 1] = member
    command[1:1] = ["-I", dest, *("-I" + str(tree / PORT / p) for p in packages), "-I", upstream / "libavutil"]
    subprocess.run(command, cwd=stock, check=True)
    lib = dest / "libavutil.a"
    shutil.copyfile(stock / "libavutil/libavutil.a", lib)
    subprocess.run(["ar", "rcs", lib, member], check=True)

    pool = tree / PORT / "buffer_pool"
    sigs = signatures(pool / "pool.vive")
    trace = dest / "all-leaves.o"
    subprocess.run([cc, "-std=c11", "-O2", "-I", pool, "-c", emit(dest, sigs), "-o", trace], check=True)
    extras = [trace, *(libraries[p] for p in reversed(packages)), runtime, *("-Wl,--wrap=" + k for k in sigs)]
    link = command_products.link_template(stock)
    link[link.index("-o") + 1] = dest / "ffmpeg"
    link[link.index("-lavutil")] = lib
    subprocess.run([*link, *extras], cwd=stock, check=True)
    for name in ("api", "frame"):
        extra = (["-Wl,--wrap=av_mallocz,--wrap=pthread_mutex_init"] if name == "api" else
                 [stock / "libavfilter/libavfilter.a"])
        subprocess.run([cc, "-std=gnu11", "-O2", "-I", stock, "-I", upstream, HERE / (name + ".c"),
                        *extra, lib, *extras, "-lm", "-pthread", "-ldl", "-o", dest / name], check=True)


def native_compiler(args):
    if args.native_c:
        return args.native_c.absolute()
    if args.compiler == "historical":
        core = args.cache / "issuers" / ISSUER[:9] / "core"
        exe = core / ".lake/build/bin/nativeC"
        if not exe.is_file():
            stage_issuer(args)
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
        return exe.absolute()
    from benchmarks.studies.stdlib.utf8_marked.prepare import issuer
    revision = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
                "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}[args.compiler]
    return issuer(args, revision) / ".lake/build/bin/nativeC"


def stage_issuer(args):
    tool = HERE.parents[1] / "ffmpeg/pcm_codecs/issuers/stage.py"
    subprocess.run([sys.executable, tool, "--repo", args.repo, "--output", args.cache / "issuers", ISSUER[:9]], check=True)


def stock_build(args):
    if args.stock_build:
        return args.stock_build.resolve()
    upstream = registered.source(args)
    sdk = args.cache / "stock"
    sdk.mkdir(exist_ok=True)
    if not (sdk / "ffbuild/config.mak").is_file():
        flags = json.loads((HERE / "original-clients.json").read_text())["stock_configure"]
        subprocess.run([upstream / "configure", *flags], cwd=sdk, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg_g", "libavfilter/framepool.o"], cwd=sdk, check=True)
    return sdk.resolve()


def build(args):
    cache = args.cache.resolve()
    with registered.lock(cache / "build.lock"):
        tree = stage(args.repo, cache)
        if args.stage_only:
            if args.compiler == "historical":
                stage_issuer(args)
            return tree
        dest = cache / ("products-" + args.compiler)
        if dest.is_dir():
            return dest
        native = native_compiler(args)
        stock = stock_build(args)
        with tempfile.TemporaryDirectory(dir=cache) as scratch:
            work = Path(scratch) / "products"
            work.mkdir()
            if (native.parents[3] / "runtime/vive_core.h").is_file():
                tree = shutil.copytree(tree, Path(scratch) / "checked")
                for module in tree.rglob("*.vive"):
                    module.write_text(module.read_text().replace("import storage\n", ""))
            libs, runtime = compile_roots(tree, native, args.cc, work)
            for role, packages in (("standalone", ["buffer_pool"]), ("combined", ["buffer", "buffer_pool"])):
                role_products(tree, stock, work / role, packages, libs, runtime, args.cc)
            (work / "products.json").write_text(json.dumps({"compiler": args.compiler, "native_c": str(native),
                "stock_build": str(stock), "ffmpeg_revision": registered.PIN, "stdlib_revision": STDLIB,
                "trace_symbols": list(signatures(tree / PORT / "buffer_pool/pool.vive"))}, indent=2) + "\n")
            work.rename(dest)
        return dest
