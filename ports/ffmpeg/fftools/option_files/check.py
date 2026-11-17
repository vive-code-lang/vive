"""Compare disk, pipe, interactive overwrite and nested ffpreset behavior."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def check(stock, candidate, directory):
    source = bytes(range(64))
    raw = ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "input.raw"]
    out = ["-f", "s16le", "out.raw"]
    presets = {
        "named": b"# comment\r\n\r\nacodec=pcm_s16le\r\nthreads=1\n",
        "child": b"fpre=named.ffpreset\n",
        "recursive": b"fpre=recursive.ffpreset\n",
        "invalid": b"something-without-equals\n",
        "empty": b"acodec=\r\n",
        "spaces": b"  #leading space is not a comment\n",
        "unknown": b"no-such-vive-or-ffmpeg-opt=anything\n",
        "leading-equals": b"=acodec=pcm_s16le\n",
        "remainder": b"acodec=pcm_s16le#comment\n",
        "stream": b"acodec=pcm_s16le\nvcodec=mpeg4\nscodec=ass\ndcodec=copy\n",
    }
    for name, data in presets.items():
        (directory / (name + ".ffpreset")).write_bytes(data)
    cases = [(name, [*raw, "-fpre", name + ".ffpreset", *out], None, b"", name in {"named", "child", "stream"})
             for name in presets]
    cases += [
        ("lookup", [*raw, "-apre", "named", *out], None, b"", True),
        ("missing", [*raw, "-fpre", "absent.ffpreset", *out], None, b"", False),
        ("lossless-advice", [*raw, "-fpre", "libx264-lossless-slow", *out], None, b"", False),
        ("overwrite", ["-y", *raw, *out], b"initial", b"", True),
        ("confirm", [*raw, *out], b"initial", b"yes\n", True),
        ("decline", [*raw, *out], b"initial", b"no\n", False),
        ("nostdin", ["-nostdin", *raw, *out], b"initial", b"yes\n", False),
        ("forbid", ["-n", *raw, *out], b"initial", b"", False),
        ("contradiction", ["-y", "-n", *raw, *out], None, b"", False),
        ("in-place", ["-y", *raw, "-f", "s16le", "input.raw"], None, b"", False),
        ("pipe", ["-n", *raw, "-f", "s16le", "pipe:1"], None, b"", True),
    ]
    env = dict(os.environ, FFMPEG_DATADIR=str(directory))
    for name, args, initial, data, produces_audio in cases:
        observations = []
        for exe in (stock, candidate):
            output = directory / "out.raw"
            (directory / "input.raw").write_bytes(source)
            if initial is None:
                output.unlink(missing_ok=True)
            else:
                output.write_bytes(initial)
            result = subprocess.run([exe, "-hide_banner", "-v", "error", *args], cwd=directory, env=env,
                                    input=data, capture_output=True, timeout=10)
            observations.append((result.returncode, result.stdout,
                                 re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", result.stderr),
                                 output.read_bytes() if output.exists() else None,
                                 (directory / "input.raw").read_bytes()))
        a, b = observations
        # Pinned opt_preset reads an uninitialized av_strtok cursor on a line
        # without "=". Its stderr can vary, but the option must be refused.
        if name in {"invalid", "spaces"}:
            assert a[0] and b[0] and a[:2] == b[:2] and a[3:] == b[3:], (name, a, b)
            assert b"Invalid syntax" in b[2]
        else:
            assert a == b, (name, a, b)
        assert a[-1] == source
        if produces_audio:
            assert a[0] == 0 and (a[1] if name == "pipe" else a[3]) == source, (name, a)
        else:
            assert a[2] and a[3] != source, (name, a)
    print(f"{len(cases)} ffpreset and output-file policy cases matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.candidate.resolve(), Path(tmp))
