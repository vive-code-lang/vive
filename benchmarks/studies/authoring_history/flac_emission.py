"""Reissue the original FLAC frame export and measure its generated C extent."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from issuers import ROOT, original_core

SOURCE = "c9dd996663799e97a09eec5ce938ba0c182aa668"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_AUTHORING_CACHE", "/tmp/vive-authoring-history")))
    p.add_argument("--core", type=Path)
    p.add_argument("--source", type=Path, help="pre-staged original ports/ffmpeg source directory")
    p.add_argument("--lake", default="lake")
    p.add_argument("--out", type=Path)
    p.add_argument("--raw-dir", type=Path, help="retain the freshly issued complete C unit")
    args = p.parse_args()
    core = original_core(args.cache, SOURCE, SOURCE, lake=args.lake, existing=args.core)
    with tempfile.TemporaryDirectory(prefix="vive-flac-original-export-") as tmp:
        work = Path(tmp)
        folder = args.source
        if folder is None:
            archive = work / "source.tar"
            subprocess.run(["git", "-C", ROOT, "archive", "--output", archive, SOURCE, "ports/ffmpeg"], check=True)
            subprocess.run(["tar", "-xf", archive, "-C", work], check=True)
            (work / "core").symlink_to(core, target_is_directory=True)
            folder = work / "ports/ffmpeg"
        unit = subprocess.check_output([core / ".lake/build/bin/nativeC", "export", folder / "flac_encode.vive",
                                       "flac_encode_frame", "vive_flac_encode_frame"],
                                      env={**os.environ, "VIVE_STDLIB": str(core / "std")})
    issued = gzip.decompress((HERE.parent / "ffmpeg/profiles/original/flac_encode_frame.c.gz").read_bytes())
    if unit != issued:
        raise ValueError("the freshly emitted FLAC frame differs from the original linked C unit")
    if args.raw_dir:
        args.raw_dir.mkdir(parents=True, exist_ok=True)
        (args.raw_dir / "flac_encode_frame.c").write_bytes(unit)
    report = {"source": SOURCE + ":ports/ffmpeg/flac_encode.vive", "generated_c_bytes": len(unit),
              "original_generated_c_bytes": len(issued), "complete_c_equal": True}
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
