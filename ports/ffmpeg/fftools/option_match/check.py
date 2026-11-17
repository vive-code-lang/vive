"""Compare registered stream options, multiview suffixes and synchronization modes."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def check(stock, actual, folder):
    stream = folder / "video.y4m"
    stream.write_bytes(b"YUV4MPEG2 W8 H8 F25:1 Ip A1:1 C420jpeg\n" +
                       b"".join(b"FRAME\n" + bytes((v + i * 3) & 255 for v in range(96)) for i in range(5)))
    selectors = ["0:v:vidx:0", "0:v:view:all", "0:v:vidx:0x0", "0:v:vpos:left", "0:v:vpos:right",
                 "0:v:view:allx", "0:v:vpos:left0", "0:v:vidx:", "0:v:view:bad", "0:v:vidx:-1"]
    options = [([], ["-map", spec]) for spec in selectors]
    options += [([], ["-fps_mode", mode]) for mode in ("CFR", "vFr", "PASSTHROUGH", "drop", "auto", "bad")]
    options += [(["-vsync", mode], []) for mode in ("0", "1", "-1", "CFR", "bogus")]
    options += [([], ["-c", "ffv1", "-c:v", "rawvideo"]),
                ([], ["-c:v", "bad-missing-encoder"]), ([], ["-c:v", "pcm_s16le"]),
                (["-c:v", "rawvideo"], []), (["-c:v", "bad-missing-decoder"], [])]
    for before, after in options:
        command = ["-hide_banner", "-nostats", "-nostdin", "-v", "warning", *before, "-i", stream,
                   "-c:v", "rawvideo", *after, "-threads:v", "1", "-pix_fmt", "yuv420p", "-f", "framecrc", "pipe:1"]
        def observe(exe):
            r = subprocess.run([exe, *command], capture_output=True)
            stderr = re.sub(rb"0x[0-9a-fA-F]+", b"<address>", r.stderr)
            return r.returncode, r.stdout, stderr
        a, b = observe(stock), observe(actual)
        assert a == b, (before, after, a[0], b[0], a[2], b[2])
    print(f"{len(options)} stream/view/codec option jobs matched stock")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    a = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check(a.stock.resolve(), a.candidate.resolve(), Path(temp))
