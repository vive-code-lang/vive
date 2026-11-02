"""Build the registered transpose clients and the ordered-edit competitor from public sources."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import HERE, ROOT, module, tiles

sys.path.insert(0, str(HERE.parent))
from format_footprints.prepare import archive_for, extract
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.vector_direct_edits.prepare import build_controls, ISSUER as VECTOR, SOURCE_FILES

TRANSPOSE = "ports/ffmpeg/transpose/"
CORE = "fc5d5d5307b5efda65744ae73528238c06740a34"
BASE = "536fbd2974fa9a665ce9719927873809a018ca87"
MAINTAINED = "1162154bc891b13998faf14e6df19abe87513bf7"
SDK = "95444d13dde7664095b184e12cce4cd8a1ca9e0c"
EXPERIMENT = "5ba1455500fbf9a50b4f0ddfac0b8647d1a47ff5"
COMPILER = ("core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lake-manifest.json",
            "core/lakefile.toml", "core/lean-toolchain", "core/std/structural_keys.vive", "core/runtime")
ROLES = {
    "issuer": (CORE, COMPILER),
    "vector": (VECTOR, SOURCE_FILES),
    "base": (BASE, (TRANSPOSE+"bench.c", TRANSPOSE+"bench.py", TRANSPOSE+"transpose.vive",
                    "ports/ffmpeg/upstream/avclient.py")),
    "maintained": (MAINTAINED, (TRANSPOSE+"transpose.vive",)),
    "sdk": (SDK, (*[TRANSPOSE+s for s in ("build.py", "transpose.vive", "transpose.patch",
                    "transpose_frame.h", "transpose_api.h", "checked-library.mk")], "ports/ffmpeg/upstream/build.py")),
    "experiment": (EXPERIMENT, tuple(TRANSPOSE+"experiments/"+s for s in
                    ("dispatch/rows.vive", "dispatch/packed.vive", "tiles/compact.vive", "tiles/patches"))),
}


def stage(repo, sources):
    for role, (revision, paths) in ROLES.items():
        dest = sources / role
        dest.mkdir(parents=True, exist_ok=True)
        marker = dest / ".source-revision"
        if not marker.exists():
            extract(repo, revision, paths, dest)
            marker.write_text(revision+"\n")
    return sources


def patched(base, delta, target):
    with target.open("wb") as f:
        subprocess.run(["patch", "-s", "-F", "0", "-o", "-", base, delta], stdout=f, check=True)


def sources_for_graphs(src, issued):
    exp = src / "experiment" / TRANSPOSE / "experiments"
    patches = exp / "tiles/patches"
    for role, donor in {
        "baseline": src / "base" / TRANSPOSE / "transpose.vive",
        "rows": exp / "dispatch/rows.vive", "packed": exp / "dispatch/packed.vive",
        "compact": exp / "tiles/compact.vive",
        "maintained-write": src / "maintained" / TRANSPOSE / "transpose.vive",
    }.items():
        shutil.copyfile(donor, issued / (role+".vive"))
    for old, new in (("compact", "compact-macro"), ("compact-macro", "compact-strip"),
                     ("compact-strip", "compact-window"), ("maintained-write", "maintained-plain"),
                     ("maintained-plain", "maintained-read"), ("maintained-write", "maintained-both")):
        patched(issued / (old+".vive"), patches / (new+".patch"), issued / (new+".vive"))
    client = src / "base" / TRANSPOSE / "bench.c"
    pitched = issued / "bench-stride.c"
    patched(client, patches / "bench-stride.patch", pitched)
    return client, pitched


def compiler(core, lake):
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
    return native


def export(native, source, procedure, symbol, output):
    command = [str(native), "export", str(source), procedure, symbol]
    with output.open("wb") as f:
        subprocess.run(command, stdout=f, check=True)
    return command


def sdk_for_graphs(args, src, native):
    if args.stock and args.checked:
        return args.stock.resolve(), args.checked.resolve()
    sdk = args.products / "sdk"
    builder = src / "sdk" / TRANSPOSE / "build.py"
    saved = ROOT / ".research-cache/ffmpeg/n8.1.1.tar.gz"
    archive = args.ffmpeg_archive or (saved if saved.exists() else
        archive_for(argparse.Namespace(archive=None, cache=args.products)))
    for role in ("stock", "vive"):
        if not (sdk / role / "ffprobe").is_file():
            subprocess.run([sys.executable, builder, "--mode", role, "--archive", archive,
                "--out", sdk, "--cc", args.cc, "--native-c", native, "--runtime", src/"issuer/core/runtime",
                "--source", src/"base"/TRANSPOSE/"transpose.vive", "-j", str(args.jobs)], check=True)
    return sdk / "stock", sdk / "vive"


def graphs(args, src, products):
    native = compiler(src / "issuer/core", args.lake)
    runtime = src / "issuer/core/runtime"
    issued = products / "issued"
    issued.mkdir(parents=True, exist_ok=True)
    base, pitched = sources_for_graphs(src, issued)
    bench = module("original_transpose_bench", src / "base" / TRANSPOSE / "bench.py")
    bench.client_link = module("original_transpose_link", src/"base/ports/ffmpeg/upstream/avclient.py").client_link
    stock, checked = sdk_for_graphs(args, src, native)
    sdk = {"stock": stock, "vive": checked}
    versions = {n: subprocess.check_output([b/"ffmpeg", "-version"], text=True).splitlines()[:3] for n,b in sdk.items()}
    bench.configurations(versions)
    links = {n:bench.client_link(b) for n,b in sdk.items()}
    for n,b in sdk.items():
        refs = [v.split()[-1].lstrip("_") for v in tiles.first.nm(b/"libavfilter/vf_transpose.o", "-u").splitlines()
                if "vive_" in v]
        if refs != ([] if n == "stock" else ["vive_transpose_slice"]):
            raise ValueError(f"{n} transpose registration imports {refs}")
    objects, commands = {}, {}
    for source in sorted(issued.glob("*.vive")):
        name = source.stem
        generated, obj = issued/(name+".c"), issued/(name+".o")
        command = export(native, source, "transpose_slice", "vive_transpose_slice", generated)
        compile_argv = [args.cc, "-O3", "-std=c11", "-fPIC", "-I", str(runtime), "-c", str(generated), "-o", str(obj)]
        subprocess.run(compile_argv, check=True)
        if [l.split()[-1].lstrip("_") for l in tiles.first.nm(obj, "-g", "--defined-only").splitlines()] != ["vive_transpose_slice"]:
            raise ValueError(f"unexpected exported symbols in {obj}")
        objects[name], commands[name] = obj, {"export":command, "compile":compile_argv}
    selected = issued / "selected"
    selected.mkdir(exist_ok=True)
    shutil.copyfile(objects["maintained-write"], selected / "transpose.o")
    subprocess.run(["ar", "rcs", selected/"libvive_transpose.a", selected/"transpose.o"], check=True)
    products_by_layout, resolutions = {}, []
    clients = products / "clients"
    clients.mkdir(exist_ok=True)
    layouts = {"base":("stock","baseline","rows","packed"), "maintained_base":("stock","maintained-write"),
               "maintained":tiles.MAINTAINED, "residual":tiles.RESIDUAL}
    for layout, roles in layouts.items():
        entries = products_by_layout[layout] = {}
        pitch = layout in ("maintained", "residual")
        for name in roles:
            build = stock if name == "stock" else checked
            exe = clients / (("pitch-" if pitch else "base-")+name)
            entries[name] = dict(path=str(exe), pitch=pitch)
            if any(row["path"] == str(exe) for row in resolutions):
                continue
            link = links["stock" if name == "stock" else "vive"].copy()
            i = link.index("ffprobe_g")
            mapfile = exe.with_suffix(".map")
            map_flags = [f"-Wl,-map,{mapfile}"] if sys.platform == "darwin" else [
                f"-Wl,-Map,{mapfile}", "-Wl,--trace-symbol,vive_transpose_slice"]
            ordinary = [str(exe), *map_flags, "-std=c11", "-O3", "-I", str(build), "-I", str((build/"src").resolve()),
                        str(pitched if pitch else base)]
            archived = name == "baseline" or (layout == "maintained_base" and name == "maintained-write")
            if name != "stock" and not archived:
                ordinary.append(str(objects[name]))
            link[i:i+1] = ordinary
            if archived and name == "maintained-write":
                link.insert(1, "-L"+str(selected))
            proc = subprocess.run(link, cwd=build, check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            provider = tiles.first.link_provider(mapfile, proc.stdout)
            if name == "stock":
                correct = provider is None
            elif archived:
                correct = provider is not None and "libvive_transpose.a" in provider and "transpose.o" in provider
                if name == "maintained-write":
                    correct = correct and str(selected) in provider
            else:
                correct = provider == str(objects[name])
            if not correct:
                raise ValueError(f"{name} linked {provider}")
            resolutions.append(dict(path=str(exe), provider=provider, argv=link))
    return products_by_layout, dict(sources={k:v[0] for k,v in ROLES.items()}, versions=versions,
                                    exports=commands, linked=resolutions, ffmpeg=bench.FFMPEG_REVISION)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--products", type=Path, default=ROOT/".research-cache/benchmarks/transpose-graphs")
    p.add_argument("--sources", type=Path)
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--staged", action="store_true", help="use the previously staged public source tree")
    p.add_argument("--stock", type=Path, help="reuse the pinned configured stock FFmpeg build")
    p.add_argument("--checked", type=Path, help="reuse its matching registration with the initial archive provider")
    p.add_argument("--ffmpeg-archive", type=Path, help="reuse the pinned FFmpeg Git source package")
    p.add_argument("--cc", default=shutil.which(os.environ.get("CC", "clang")))
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--lake", default="lake")
    p.add_argument("-j", "--jobs", type=int, default=8)
    args = p.parse_args()
    args.products = args.products.resolve()
    src = (args.sources or args.products/"sources").resolve()
    if not args.staged:
        stage(args.repo.resolve(), src)
    if args.stage_only:
        print(src)
        return
    outputs, receipt = graphs(args, src, args.products)
    vector_native = compiler(src/"vector/core", args.lake)
    vector = build_controls(src/"vector", args.products/"vector-controls", vector_native, args.cc, args.rustc, ("ordered_edits",))
    outputs["ordered_edits"] = vector["ordered_edits"]
    receipt["rustc"] = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    (args.products/"clients.json").write_text(json.dumps(outputs,indent=2)+"\n")
    (args.products/"build.json").write_text(json.dumps(receipt,indent=2)+"\n")


if __name__ == "__main__":
    main()
