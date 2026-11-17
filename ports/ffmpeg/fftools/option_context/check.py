"""Compare the public option, device and help commands byte for byte."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def compare(stock, checked):
    cases = [
        ("basic", ["-h"], b"Getting help:", None),
        ("long", ["-h", "long"], b"Advanced per-stream options:", None),
        ("full", ["-h", "full"], b"Advanced information / capabilities:", None),
        ("unknown-help", ["-h", "nonsense"], b"Unknown help option", None),
        ("named-decoder", ["-h", "decoder=rawvideo"], b"Decoder rawvideo", None),
        ("hardware", ["-hwaccels"], b"Hardware acceleration methods:", None),
        ("device-types", ["-init_hw_device", "list"], b"Supported hardware device types:", None),
        ("unknown-device", ["-init_hw_device", "missing_type"], b"unknown device type", True),
        ("unknown-filter-device", ["-filter_hw_device", "unknown"], b"Invalid filter device", True),
        ("time-limit", ["-timelimit", "20", "-h"], b"Getting help:", None),
        ("bad-time", ["-timelimit", "xxx"], b"number", True),
        ("negative-time", ["-timelimit", "-1"], b"not within", True),
    ]
    rows = []
    with tempfile.TemporaryDirectory(prefix="ffmpeg-option-context-") as tmp:
        work = Path(tmp)
        src = b"YUV4MPEG2 W8 H8 F4:1 Ip A1:1 C420jpeg\n" + (b"FRAME\n" + bytes(range(96))) * 4
        (work / "in.y4m").write_bytes(src)
        cases.extend([
            ("per-file-cleanup", ["-v", "error", "-i", "in.y4m", "-map", "0:v:0", "-metadata:s:v:0",
                                  "title=first", "-c:v", "rawvideo", "-threads", "1", "-f", "rawvideo", "a.raw",
                                  "-map", "0:v:0", "-metadata:s:v:0", "title=second", "-c:v", "rawvideo",
                                  "-threads", "1", "-f", "rawvideo", "b.raw"], None, None),
            ("partial-option-group", ["-v", "error", "-i", "in.y4m", "-map", "0:v:0", "-map", "[missing]",
                                      "-metadata:s", "title=partial", "-c:v", "rawvideo", "-f", "rawvideo", "c.raw"],
             b"does not exist", True),
        ])
        for name, args, marker, error in cases:
            observations = []
            for exe in [stock, checked]:
                for filename in ("a.raw", "b.raw", "c.raw"):
                    (work / filename).unlink(missing_ok=True)
                r = subprocess.run([exe, "-hide_banner", "-nostdin", "-y", *args],cwd=work,capture_output=True)
                err = re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", r.stderr)
                files = [(work / x).read_bytes() for x in ("a.raw", "b.raw") if (work / x).exists()]
                observations.append((r.returncode,r.stdout,err,files))
            a,b = observations
            if a != b:
                raise ValueError((name, a[0], b[0], len(a[1]), len(b[1]), a[2][:180], b[2][:180]))
            rc,out,err,files = b
            if bool(rc) != bool(error) or (marker and marker.lower() not in (out+err).lower()):
                raise ValueError((name,rc,(out+err)[:350]))
            if files: assert files == [bytes(range(96))*4]*2
            if name == "basic": assert b"Advanced per-stream options:" not in out
            rows.append(dict(case=name,exit_code=rc,stdout_bytes=len(out),stderr_bytes=len(err),
                             file_bytes=[len(f) for f in files]))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("checked",type=Path)
    a = p.parse_args()
    print(json.dumps(compare(a.stock.resolve(),a.checked.resolve()),indent=2))
