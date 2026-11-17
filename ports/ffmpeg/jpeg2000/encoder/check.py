"""Compare packets from two builds of the registered FFmpeg JPEG 2000 encoder."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock")
    parser.add_argument("candidate")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    w, h = 37, 29
    sizes = {
        "gray": w*h, "rgb24": 3*w*h, "gray16le": 2*w*h, "rgba64le": 8*w*h,
        "yuv420p": w*h+2*((w+1)//2)*((h+1)//2), "gbrp12le": 6*w*h,
        "pal8": w*h+1024, "yuva444p16le": 8*w*h,
    }
    orders = ["lrcp", "rlcp", "rpcl", "pcrl", "cprl"]
    cases = []
    for i, pixel in enumerate(sizes):
        for wavelet in ("dwt53", "dwt97int"):
            for container in ("j2k", "jp2"):
                cases.append((pixel, ["-pred", wavelet, "-format", container, "-prog", orders[i % 5],
                                      "-sop", str(i % 2), "-eph", str((i // 2) % 2),
                                      "-tile_width", "19", "-tile_height", "17"]))
    for order in orders:
        for rates in ("12,4,1", "bogus", "4,6", "1"):
            cases.append(("gray", ["-prog", order, "-layer_rates", rates, "-sop", "1", "-eph", "1"]))

    def compare(case):
        pixel, options = case
        data = bytes((i*23 + (i >> 4)*17 + 71) & 255 for i in range(sizes[pixel]))
        if pixel == "gbrp12le":
            data = b"".join((int.from_bytes(data[i:i+2], "little") & 4095).to_bytes(2, "little")
                            for i in range(0, len(data), 2))
        command = ["-v", "warning", "-nostdin", "-f", "rawvideo", "-pix_fmt", pixel, "-video_size",
                   f"{w}x{h}", "-i", "pipe:", "-frames:v", "1", "-threads", "1", "-pix_fmt", pixel,
                   "-c:v", "jpeg2000", *options, "-f", "image2pipe", "pipe:"]
        stock, candidate = (subprocess.run([binary, *command], input=data, capture_output=True)
                            for binary in (args.stock, args.candidate))
        result = dict(pix_fmt=pixel, options=" ".join(options), stock=stock.returncode,
                      candidate=candidate.returncode, bytes=len(candidate.stdout),
                      equal=stock.stdout == candidate.stdout)
        if stock.returncode or candidate.returncode or not result["equal"]:
            result["diagnostics"] = [p.stderr.decode(errors="replace") for p in (stock, candidate)]
        return result

    with ThreadPoolExecutor() as workers:
        results = list(workers.map(compare, cases))
    args.output.write_text(json.dumps(results, indent=2) + "\n")
    failures = sum("diagnostics" in r for r in results)
    print(f"{len(results)} packet cases, {failures} failures")
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
