"""Sample the original registered H.264 direct-cache decoder and stock FFmpeg."""
import argparse
import filecmp
import gzip
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "63b648c8df8648dd9fff2f022a440d62accb7741"
RECEIPT = "84cc41f3d:ports/ffmpeg/h264_cabac/cabac-cost-linux/samples"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cabac-cache", type=Path, default=Path(os.environ.get("VIVE_CABAC_CACHE", "/tmp/vive-ffmpeg-cabac")))
    parser.add_argument("--archive", type=Path, help="FFmpeg n8.1.1 source archive for cold preparation")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--full", action="store_true", help="use the original 24 alternating pairs")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("the original ucontext instruction-pointer sampler requires Linux x86-64")
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    cache = args.cabac_cache.resolve()
    stock, checked = cache / "products/stock/stock", cache / "products/before-quad/vive"
    if not (stock / "ffmpeg_g").is_file() or not (checked / "ffmpeg_g").is_file():
        cmd = [sys.executable, HERE.parent / "cabac/prepare.py", "--cache", cache, "--study", "quad", "packed"]
        if args.archive:
            cmd.extend(["--archive", args.archive])
        subprocess.run(cmd, check=True)
    original = HERE / "original/cabac"
    with tempfile.TemporaryDirectory(prefix="vive-cabac-pcs-") as temp:
        work = Path(temp)
        (work / "fixtures").mkdir()
        fixture = work / "fixtures/throughput-720p.h264"
        fixture.write_bytes(gzip.decompress((original / "throughput-720p.h264.gz").read_bytes()))
        for name in ("profile_cpu.c", "profile_cabac.py"):
            shutil.copyfile(original / name, work / name)
        (work / "build.py").write_text("from pathlib import Path\nHERE = Path(__file__).resolve().parent\n")
        raw = []
        for name, build in (("stock", stock), ("checked", checked)):
            output = work / (name + ".raw")
            subprocess.run([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-err_detect", "explode",
                            "-threads", "1", "-filter_threads", "1", "-i", fixture, "-map", "0:v:0",
                            "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "-y", output], check=True)
            raw.append(output)
        if not raw[0].stat().st_size or not filecmp.cmp(*raw, shallow=False):
            raise ValueError("registered decoders disagree on the complete raw 720p frames")
        dest = work / "samples"
        subprocess.run([sys.executable, work / "profile_cabac.py", "--stock", stock, "--checked", checked,
                        "--out", dest, "--cpu", str(cpu), "--repeats", "24" if args.full else "3"],
                       stdout=subprocess.DEVNULL, check=True)
        source = json.loads((dest / "run.json").read_text())
        addresses = []
        for child in source["children"]:
            arm, rep = child["arm"], child["repeat"]
            lines = (dest / f"{arm}-{rep:02d}.pcs").read_text().splitlines()
            bins = {pc: int(hits) for pc, hits in (line.split() for line in lines)}
            addresses.append({"arm": arm, "repeat": rep, "affinity": child["affinity"],
                              "outside": bins.pop("outside", 0), "pc_bins": bins})
        for arm, groups in source["groups"].items():
            hits = sum(sum(row["pc_bins"].values()) + row["outside"] for row in addresses if row["arm"] == arm)
            if not hits or hits != sum(groups.values()) or hits != sum(source["functions"][arm].values()):
                raise ValueError(f"incomplete instruction-pointer attribution for {arm}")
        result = {"source": SOURCE, "original_receipt": RECEIPT, "fixture_bytes": fixture.stat().st_size,
                  "decoded_bytes_per_arm": raw[0].stat().st_size, "profile": {k: source[k] for k in
                  ("cpu", "interval_us", "address_bin_bytes", "repeats_per_arm", "groups", "functions")},
                  "addresses": addresses}
    encoded = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
