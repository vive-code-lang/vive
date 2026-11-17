"""Exercise complete and interrupted sequential/progressive JPEG streams in the original tools."""
import argparse
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.mjpeg_tables.products import grade, run, worker_logs


def scans(packet):
    """Yield the start of entropy data and the coefficient pass named by its SOS."""
    frame = None
    pos = 0
    while (start := packet.find(b"\xff", pos)) >= 0:
        pos = start + 1
        while pos < len(packet) and packet[pos] == 255:
            pos += 1
        if pos == len(packet):
            return
        marker = packet[pos]
        pos += 1
        if marker in (0, 1, 0xd8) or 0xd0 <= marker <= 0xd7:
            continue
        if marker == 0xd9:
            return
        length = int.from_bytes(packet[pos:pos + 2], "big")
        end = pos + length
        if length < 2 or end > len(packet):
            return
        if marker in (0xc0, 0xc1, 0xc2) and length >= 3:
            frame = marker, packet[pos + 2]
        if marker == 0xda and frame and length >= 6:
            ss, _, approx = packet[end - 3:end]
            if frame[0] == 0xc2:
                band = "ac" if ss else "dc"
                pass_name = band + ("-refine" if approx >> 4 else "-initial")
            else:
                pass_name = "sequential"
            yield (frame[0], frame[1], pass_name), end
        pos = end


def truncated(stock, vive, files):
    selected = {}
    for source in files:
        if source.suffix.lower() not in (".jpg", ".jpeg"):
            continue
        packet = source.read_bytes()
        for scan, at in scans(packet):
            selected.setdefault(scan, (source, at))
    results = []
    for (marker, bits, pass_name), (source, at) in selected.items():
        packet = source.read_bytes()
        for extra in (0, 1, 2, 5, 11, 31, 97):
            prefix = packet[:at + extra]
            for strict in (False, True):
                flags = ["-err_detect", "explode"] if strict else []
                args = ["-nostdin", "-v", "error", "-threads", "1", *flags, "-f", "image2pipe",
                        "-c:v", "mjpeg", "-i", "pipe:0", "-map", "0:v:0", "-threads", "1",
                        "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
                ref, got = (run([directory / "ffmpeg", *args], prefix) for directory in (stock, vive))
                case = dict(file=source.name, sof=marker - 0xc0, bits=bits, scan=pass_name,
                            size=len(prefix), strict=strict)
                assert ref[:2] == got[:2] and worker_logs(ref[2]) == worker_logs(got[2]), case
                results.append(dict(**case, status=ref[0], decoded_bytes=len(ref[1])))
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--files", type=Path, nargs="+", required=True)
    a = p.parse_args()
    stock, vive = a.stock.resolve(), a.vive.resolve()
    products = grade(stock, vive, a.files)
    prefixes = truncated(stock, vive, a.files)
    a.report.write_text(json.dumps(dict(products=products, prefixes=prefixes), indent=2) + "\n")
    print(len(products), "media commands,", len(prefixes), "truncation cases")
