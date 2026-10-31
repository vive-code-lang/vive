"""Compare seekable and streamed WavPack input on the upstream channel fixtures."""
import argparse
import re
import subprocess
from pathlib import Path


def decode(program, sample, streamed):
    source = "pipe:0" if streamed else sample
    run = subprocess.run(
        [program, "-nostdin", "-v", "error", "-threads", "1", "-f", "wv", "-i", source,
         "-map", "0:a:0", "-threads", "1", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"],
        input=sample.read_bytes() if streamed else None,
        capture_output=True,
    )
    diagnostics = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ <address>", run.stderr)
    return run.returncode, run.stdout, diagnostics


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("samples", type=Path)
    args = parser.parse_args()
    channels = args.samples / "wavpack/num_channels"
    for name in ("mono_16bit_int.wv", "eva_2.22_6.1_16bit-partial.wv"):
        for streamed in (False, True):
            original = decode(args.stock, channels / name, streamed)
            actual = decode(args.vive, channels / name, streamed)
            assert actual == original, (name, "pipe" if streamed else "file")
