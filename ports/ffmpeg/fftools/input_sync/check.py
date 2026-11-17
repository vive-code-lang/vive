"""Exercise reference-input selection and seek/offset handling in the complete ffmpeg command."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import wave


def check(stock, candidate, folder):
    paths = [folder / f"audio{i}.wav" for i in range(3)]
    for i, p in enumerate(paths):
        with wave.open(str(p), "wb") as file:
            file.setparams((1, 2, 8000, 1600, "NONE", "not compressed"))
            file.writeframes(struct.pack("<1600h", *((i * 13 + n * 3) % 1024 for n in range(1600))))
    modes = [
        ("ordinary", [], "-1", "-1", False),
        ("same-input", [], "1", "-1", False),
        ("sync-to-first", [], "0", "-1", False),
        ("self-reference", [], "0", "2", False),
        ("negative-reference", [], "-2", "-1", True),
        ("past-end", [], "3", "-1", True),
        ("unset-copyts-origin", ["-copyts"], "0", "-1", True),
        ("copyts-at-zero", ["-copyts", "-start_at_zero"], "0", "-1", False),
        ("resynchronized-reference", [], "0", "1", False),
    ]
    for name, flags, ref1, ref2, fails in modes:
        cmd = ["-hide_banner", "-nostdin", "-loglevel", "info", "-nostats", *flags,
               "-itsoffset", "0.015", "-i", paths[0], "-ss", "0.004", "-isync", ref1, "-i", paths[1],
               "-isync", ref2, "-i", paths[2], "-map", "0:a", "-map", "1:a", "-map", "2:a",
               "-c:a", "copy", "-f", "framecrc", "pipe:1"]
        a, b = [subprocess.run([exe, *cmd], capture_output=True) for exe in (stock, candidate)]
        def messages(r):
            return [re.sub(rb"0x[0-9a-f]+", b"<address>", line) for line in r.stderr.splitlines()
                    if any(t in line for t in (b"-isync", b"ts offset", b"start times", b"Sync not set"))]
        assert a.returncode == b.returncode and (a.returncode != 0) == fails, (name, a.stderr, b.stderr)
        assert (a.stdout, messages(a)) == (b.stdout, messages(b)), (name, messages(a), messages(b))
        if not fails:
            assert b.stdout.count(b"pcm_s16le") == 3, name
    print(f"{len(modes)} real reference, seek, time-offset and failure cases matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check(a.stock.resolve(), a.candidate.resolve(), Path(folder))
