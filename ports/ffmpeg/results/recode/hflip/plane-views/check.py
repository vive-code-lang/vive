"""Replay the padded-plane Core experiment against an existing vive/nativeC build."""

import argparse
import json
import os
import platform
import subprocess
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[3]
CORE = FFMPEG.parents[1] / "core"
REJECTED = {
    "stored-view": "a borrowed byte view cannot be stored",
    "foreign-view": "borrowed parameter 'view' must remain live on both exits",
    "foreign-input": "word-only declarations",
    "opaque-row": "expected bytes, found RecodePicture",
    "reuse-picture": "'decoded' is not definitely live",
}


def run(argv):
    return subprocess.run(argv, text=True, capture_output=True, check=True).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--plain", action="store_true", help="compile without ASan and UBSan")
    parser.add_argument("--tokens", action="store_true", help="also count the checked sources using tiktoken")
    args = parser.parse_args()

    vive = args.bin_dir / "vive"
    source = HERE / "rows.vive"
    report = {"checked": run([vive, "check", source]).strip(), "rejected": {}}
    for name, expected in REJECTED.items():
        case = HERE / "rejected" / (name + ".vive")
        process = subprocess.run([vive, "check", case], text=True, capture_output=True)
        diagnostic = (process.stderr + process.stdout).replace(str(HERE) + "/", "").strip()
        if process.returncode != 1 or expected not in diagnostic:
            raise RuntimeError(f"unexpected result for {name}: {process.returncode}: {diagnostic}")
        report["rejected"][name] = diagnostic

    with tempfile.TemporaryDirectory() as work:
        emitted = Path(work) / "flip_plane.c"
        emitted.write_text(run([args.bin_dir / "nativeC", "export", source, "flip_plane", "vive_flip_plane"]))
        binary = Path(work) / "rows_check"
        flags = [] if args.plain else ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        run([args.cc, "-O1", *flags, "-I", CORE / "runtime", emitted, HERE / "rows_check.c", "-o", binary])
        report["native"] = {"host": f"{platform.system()} {platform.machine()}",
                            "compiler": run([args.cc, "--version"]).splitlines()[0],
                            "sanitizers": [] if args.plain else ["address", "undefined"],
                            "cases": run([binary]).splitlines()}

    if args.tokens:
        import tiktoken
        enc = tiktoken.get_encoding("o200k_base")
        sources = [source, FFMPEG / "hflip.vive", *sorted((HERE / "rejected").glob("*.vive")),
                   HERE / "rows_check.c", Path(__file__).resolve()]
        report["tokens"] = {"encoding": enc.name, "tiktoken": tiktoken.__version__, "files": {
            p.name: {"bytes": len(p.read_bytes()), "tokens": len(enc.encode_ordinary(p.read_text()))}
            for p in sources
        }}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
