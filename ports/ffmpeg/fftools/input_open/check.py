"""Compare registered input opening, seeking and media read-rate options."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import wave


def check(stock, actual, root):
    path = root / "audio.wav"
    with wave.open(str(path), "wb") as wav:
        wav.setparams((1, 2, 8000, 2000, "NONE", "not compressed"))
        wav.writeframes(struct.pack("<2000h", *range(2000)))
    good = ["", "-f wav", "-nofind_stream_info", "-ss 0.125", "-sseof -0.0625", "-sseof -3",
            "-ss 0.125 -sseof -0.02", "-ss 0.04 -to 0.12", "-ss 0.04 -t 0.04 -to 0.09",
            "-re -readrate 8", "-readrate_initial_burst 1 -readrate_catchup 2",
            "-readrate 2 -readrate_initial_burst 0.5 -readrate_catchup 3"]
    bad = ["-f unknown-format", "-c:a unknown-codec", "-sseof 1", "-ss 0.12 -to 0.03", "-readrate -2",
           "-readrate 1 -readrate_initial_burst -1", "-readrate 2 -readrate_catchup 1"]
    jobs = [(v, path, False) for v in good] + [(v, path, True) for v in bad]
    jobs += [("", "-", False), ("", "unknown-protocol:test", True), ("", root / "missing", True)]
    for flags, source, fails in jobs:
        args = ["-hide_banner", "-nostats", "-nostdin", "-v", "warning", *flags.split(), "-i", source,
                "-map", "0:a", "-c:a", "pcm_s16le", "-threads:a", "1", "-f", "s16le", "pipe:1"]
        def observe(exe):
            r = subprocess.run([exe, *args], input=path.read_bytes() if source == "-" else None, capture_output=True)
            return r.returncode, r.stdout, re.sub(rb"0x[0-9a-fA-F]+", b"<address>", r.stderr)
        a, b = observe(stock), observe(actual)
        assert bool(a[0]) == fails and a == b, (flags, source, a[0], b[0], a[2], b[2])
    print(f"{len(jobs)} input-open comparisons passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(a.stock.resolve(), a.candidate.resolve(), Path(tmp))
