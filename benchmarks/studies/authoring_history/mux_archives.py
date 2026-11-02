"""Reissue the original release and sanitized AVFormat provider archives."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from packet_emission import E216, REPO, issuer, module

CASES = {
    "srt": ("srt", "42975b20cfb55a0166f429222bed5bc6a9db6eaf", 5680, 43672),
    "rawformat": ("rawformat/encode", "4e022e93d7b196224d409ea2afa2527af2f84283", 6680, 30848),
}
# GCC includes the issued C filename in each UBSan object. Reproduce the two
# original build operators' path lengths while keeping scratch directories unique.
BUILD_PATHS = {
    "srt": (25, "final"),
    "rawformat": (28, "named"),
}
HEADERS = "#include <stdint.h>\n#include <stdbool.h>\n"
CLIENTS = {
    "srt": HEADERS + """
bool vive_srt_header(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
int main(void) {
    uint64_t ordinal = 0, scale = 0;
    if (!vive_srt_header(17, 17, 29, &ordinal, &scale) || ordinal != 1 || scale != 1000) return 1;
    if (!vive_srt_header(29, 17, 29, &ordinal, &scale)) return 2;
    return vive_srt_header(99, 17, 29, &ordinal, &scale) ? 3 : 0;
}
""",
    "rawformat": HEADERS + """
bool vive_rawenc_data_streams(uint64_t, uint64_t *);
int main(void) {
    uint64_t accepted = 0;
    for (uint64_t count = 0; count < 3; ++count) {
        if (!vive_rawenc_data_streams(count, &accepted) || accepted != (count == 1)) return 1;
    }
    return 0;
}
""",
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=CASES)
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_AUTHORING_CACHE", "/tmp/vive-authoring-history")))
    p.add_argument("--e216-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--san-cc", default="gcc-13")
    p.add_argument("--issued-dir", type=Path, help="set the generation root for a build-path comparison")
    p.add_argument("--raw-dir", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    port, revision, release, sanitized = CASES[args.study]
    core = issuer(args, E216)
    tree = HERE / "sources" / (args.study + "-mux")
    folder = tree / "ports/ffmpeg" / port
    sys.path.insert(0, str(HERE / "sources/packet-build"))
    original = module("original_mux_build", folder / "build.py")
    os.environ["VIVE_STDLIB"] = str(tree / "core/std" if (tree / "core/std").exists() else core / "std")
    rows = []
    original_root_bytes, profile = BUILD_PATHS[args.study]
    with tempfile.TemporaryDirectory(prefix="vive-mux-", dir="/tmp") as tmp:
        padding = original_root_bytes - len(os.fsencode(tmp)) - 1
        root = args.issued_dir.resolve() if args.issued_dir else Path(tmp) / ("r" * padding)
        for mode, expected, flags, cc in (("release", release, [], args.cc),
                                          ("san", sanitized, original.SAN, args.san_cc)):
            directory = f"{profile}-{mode}"
            dest = root / directory
            archive = original.library(dest, core / ".lake/build/bin/nativeC", cc, runtime=core / "runtime", flags=flags)
            members = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
            member_sizes = {name: len(subprocess.check_output(["ar", "p", archive, name])) for name in members}
            if set(members) != {name + ".o" for name in original.NAMES}:
                raise ValueError("the static library has a different exported object set")
            client = dest / "check.c"
            client.write_text(CLIENTS[args.study])
            executable = dest / "check"
            subprocess.run([cc, "-std=c11", "-O2", *flags, client, archive, "-o", executable], check=True)
            subprocess.run([executable], check=True)
            rows.append({"mode": mode, "archive_bytes": archive.stat().st_size, "original_archive_bytes": expected,
                         "member_bytes": member_sizes, "compiler": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                         "generated_source_path_bytes": len(os.fsencode(dest)),
                         "original_source_path_bytes": original_root_bytes + 1 + len(os.fsencode(directory)),
                         "checked_native_client": True})
            if args.raw_dir:
                shutil.copytree(dest, args.raw_dir / mode, dirs_exist_ok=True)
    text = json.dumps({"source": revision, "issuer": E216, "study": args.study, "rows": rows}, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
