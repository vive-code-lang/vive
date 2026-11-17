"""Compare the public UUID functions, the upstream unit client, and MXF metadata."""
import argparse
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def check(stock, vive, libraries, work, cc, mxf):
    work.mkdir(parents=True, exist_ok=True)
    for name, source in (("upstream", stock / "src/libavutil/tests/uuid.c"), ("public", HERE / "public.c")):
        outputs = []
        for role, build, link in (("stock", stock, []), ("vive", vive, libraries)):
            exe = work / f"{role}-{name}"
            subprocess.run([cc, "-O2", "-std=c11", "-I", build, "-I", build / "src", source,
                            build / "libavutil/libavutil.a", *link, "-lm", "-pthread", "-o", exe], check=True)
            run = subprocess.run([exe], check=True, capture_output=True)
            outputs.append((run.stdout, run.stderr))
        if outputs[0] != outputs[1]:
            raise ValueError(f"{name} UUID client differs")
        print(f"{name} matched {len(outputs[0][0])} output bytes", outputs[0][1].decode().strip())
    if mxf is None:
        return
    args = ["-v", "error", "-show_entries", "format_tags", "-of", "json", mxf]
    outputs = [subprocess.check_output([build / "ffprobe", *args]) for build in (stock, vive)]
    if outputs[0] != outputs[1]:
        raise ValueError("MXF identification metadata differs")
    tags = json.loads(outputs[0])["format"]["tags"]
    identifiers = [tags[k] for k in ("product_uid", "generation_uid", "uid") if k in tags]
    if not identifiers or any(not re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", s) for s in identifiers):
        raise ValueError(f"the fixture did not supply MXF UUID text: {tags}")
    print("MXF identification UUIDs matched", *identifiers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--library", action="append", type=Path, default=[])
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--mxf", type=Path)
    args = parser.parse_args()
    check(args.stock, args.vive, args.library, args.work, args.cc, args.mxf)
