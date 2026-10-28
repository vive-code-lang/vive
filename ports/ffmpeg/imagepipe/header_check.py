"""Compare the named image demuxers' AVStream setup and error handling."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link
from imagepipe.build import PIPES


def capture(product, work, arm):
    image2 = (product / "src/libavformat/img2dec.c").read_text()
    named = re.findall(r"^IMAGEAUTO_DEMUXER(?:_EXT)?\(\s*(\w+),", image2, re.M)
    registered = subprocess.check_output([product / "ffprobe", "-v", "quiet", "-demuxers"], text=True)
    names = [name + "_pipe" for name in named if name in PIPES and re.search(r"\b" + name + "_pipe" + r"\b", registered)]
    executable = work / ("header-" + arm)
    link = client_link(product)
    position = link.index("ffprobe_g")
    link[position:position + 1] = [executable, "-O2", "-DHAVE_AV_CONFIG_H", "-I.", "-Isrc",
                                   "-Wl,--wrap=avformat_new_stream", HERE / "header_client.c"]
    subprocess.run(link, cwd=product, check=True)
    rows = subprocess.check_output([executable, *names])
    (work / (arm + ".tsv")).write_bytes(rows)
    assert names and len(rows.splitlines()) == 9 * len(names)
    for _, mode, status, allocations, *_ in (line.split() for line in rows.splitlines()):
        if mode == b"2":
            assert status == b"-22"
        elif mode == b"3":
            assert (status, allocations) == (b"-12", b"1")
        elif mode == b"7":
            assert (status, allocations) == (b"-22", b"0")
        else:
            assert status == b"0"
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    native = capture(args.stock.resolve(), work, "stock")
    checked = capture(args.vive.resolve(), work, "vive")
    assert native == checked
    print(len(checked.splitlines()), "matching registered header cases")
