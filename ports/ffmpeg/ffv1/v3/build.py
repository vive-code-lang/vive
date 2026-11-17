"""Export the freestanding FFV1 v3 codec from checked Vive."""
import argparse
import sys
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from avi.build import EXPORTS as AVI_EXPORTS

EXPORTS = {
    "plane": ("ffv3_reset", "ffv3_plane"),
    "packet": ("ffv3_tables", "ffv3_model", "ffv3_open"),
    "config": ("ffv3_config",),
    "slice": ("ffv3_body_end",),
    "../rows/footer": ("ffv1_slice_count", "ffv1_slice_tail", "ffv1_slice_crc", "ffv1_slice_seal"),
}


def build(out, native, cc, runtime, sources=HERE, sanitize=False):
    out.mkdir(parents=True, exist_ok=True)
    flags = ["-std=c11", "-O2", "-fPIC"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    objs = []
    groups = [(sources / (module + ".vive"), names) for module, names in EXPORTS.items()]
    avi = HERE.parents[1] / "avi"
    groups.append((avi / "index.vive", AVI_EXPORTS))
    for module, names in groups:
        for name in names:
            c = out / (name + ".c")
            with c.open("w") as writer:
                subprocess.run([native, "export", module, name,
                                "vive_" + name], check=True, stdout=writer)
            obj = c.with_suffix(".o")
            subprocess.run([cc, *flags, "-I", runtime, "-c", c, "-o", obj], check=True)
            objs.append(obj)
    so = out / "ffv1v3.so"
    subprocess.run([cc, *flags, "-shared", *objs, HERE / "avi.c", avi / "reader.c",
                    avi / "writer.c", "-o", so], check=True)
    return so


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default="clang")
    p.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--mutate-range", action="store_true",
                   help="add one to each independently decoded range residual in an isolated source tree")
    args = p.parse_args()
    source = HERE
    if args.mutate_range:
        root = args.out.resolve() / "source"
        source = root / HERE.relative_to(ROOT)
        source.mkdir(parents=True, exist_ok=True)
        for path in HERE.glob("*.vive"):
            shutil.copyfile(path, source / path.name)
        for dependency in (HERE.parent / "rows", HERE.parent / "rice.vive",
                           HERE.parents[1] / "range_coder/probability.vive", ROOT / "core/std"):
            target = root / dependency.relative_to(ROOT)
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists():
                target.symlink_to(dependency, target_is_directory=dependency.is_dir())
        target = source / "plane.vive"
        text = target.read_text()
        branch = "      ffv1_range_restore diff .. val ?"
        if text.count(branch) != 1:
            raise ValueError("range reconstruction control is ambiguous")
        target.write_text(text.replace(branch, "      add diff diff 1\n" + branch))
    print(build(args.out, args.native_c, args.cc, args.runtime, source, args.sanitize))
