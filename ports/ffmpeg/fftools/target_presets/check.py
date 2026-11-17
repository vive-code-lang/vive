"""Compare target-selection errors, encoded bytes, and media properties with the reference command."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def check(stock, candidate, folder):
    raw = bytes((i * 13) & 255 for i in range(32 * 24 * 3 // 2))
    def source(rate):
        path = folder / (rate.replace(":", "-") + ".y4m")
        path.write_bytes(f"YUV4MPEG2 W32 H24 F{rate} Ip A1:1 C420jpeg\n".encode() + (b"FRAME\n" + raw) * 3)
        return path
    runs = [("25:1", t, False) for t in ("pal-vcd", "pal-svcd", "pal-dvd", "pal-dv", "pal-dv50",
                                         "ntsc-vcd", "ntsc-svcd", "ntsc-dvd", "film-vcd", "film-dvd", "vcd", "dvd")]
    runs += [("30000:1001", "svcd", False), ("24000:1001", "dvd", False),
             ("27:1", "dvd", True), ("25:1", "pal-no-such-target", True)]
    for rate, target, fails in runs:
        args = ["-hide_banner","-v","error","-nostdin","-y","-i",source(rate),"-target",target,"-an",
                "-frames:v","2","-threads:v","1","-fflags","+bitexact","-flags:v","+bitexact","pipe:1"]
        results = []
        for exe in (stock,candidate):
            r = subprocess.run([exe,*args],capture_output=True)
            results.append((r.returncode,r.stdout,re.sub(rb"0x[0-9a-fA-F]+",b"<address>",r.stderr)))
        a,b=results
        assert bool(a[0]) == fails and a == b, (target,rate,a[0],b[0],a[2],b[2],len(a[1]),len(b[1]))
        if not fails: assert a[1]
    print(f"{len(runs)} target encodes and norm-selection errors matched")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("candidate",type=Path)
    opts=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(opts.stock.resolve(),opts.candidate.resolve(),Path(tmp))
