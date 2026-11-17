"""Compare the registered FFmpeg compensation delay with stock on raw PCM."""
import argparse
from pathlib import Path
import random
import struct
import subprocess


def run(exe, data, channels, rate, graph, muxer):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-f", muxer, "pipe:1"],
                          input=data, capture_output=True)


def check(stock, candidate):
    rng = random.Random(42)
    # Rates, distances and frame splits put the circular buffer on both sides
    # of a wrap. A disabled interval and changing parameters leave it populated.
    rows = (
        (8000, 1, 31, 4117, "m=1:wet=1", ""),
        (44100, 2, 113, 33087, "m=83:cm=15:mm=3:temp=-50:dry=0.4261:wet=0.781", ""),
        (11025, 10, 37, 8201, "m=100:cm=100:mm=10:temp=50:dry=0.7511:wet=0.347", ""),
        (14000, 2, 61, 8327, "m=100:cm=100:mm=10:temp=-50:dry=0.532:wet=0.381", ""),
        (8000, 2, 29, 4501, "cm=82:enable='not(between(n,9,51))'", ""),
        (48000, 3, 128, 18000, "m=9:dry=0.67:wet=0.29",
         "asendcmd=c='0.04 compensationdelay temp -50;0.06 compensationdelay temp -100;0.087 compensationdelay m 67;"
         "0.19 compensationdelay wet 0.91;0.22 compensationdelay dry 0.371',"),
    )
    cases = frames = 0
    for rate, channels, chunk, count, options, commands in rows:
        data = bytearray(b"".join(struct.pack("<d", rng.uniform(-2, 2)) for _ in range(channels * count)))
        for i, bits in enumerate((0, 1 << 63, 1, (1 << 63) | 1, 0x7ff0000000000000,
                                  0xfff0000000000000, 0x7ff8000000001234, 0x7ff0000000000123)):
            struct.pack_into("<Q", data, (127 * channels + i) * 8, bits)
        chain = f"asetnsamples=n={chunk}:p=0,{commands}compensationdelay={options}"
        for muxer in ("f64le", "framecrc"):
            base, observed = (run(exe, data, channels, rate, chain, muxer) for exe in (stock, candidate))
            for result in (base, observed):
                if result.returncode:
                    raise RuntimeError(f"{chain}: {result.stderr.decode()}")
            if base.stdout != observed.stdout:
                pos = next((i for i, (a, b) in enumerate(zip(base.stdout, observed.stdout)) if a != b),
                           min(len(base.stdout), len(observed.stdout)))
                raise ValueError(f"{chain}: {muxer} mismatch at byte {pos}")
            if muxer == "framecrc":
                received = sum(line.startswith(b"0,") for line in observed.stdout.splitlines())
                if received != (count + chunk - 1) // chunk:
                    raise ValueError(f"{chain}: {received} frames")
                frames += received
            elif len(observed.stdout) != len(data) or observed.stdout == data:
                raise ValueError(f"{chain}: missing the delayed audio")
            elif commands:
                fixed = run(candidate, data, channels, rate, chain.replace(commands, ""), muxer)
                fixed.check_returncode()
                if fixed.stdout == observed.stdout:
                    raise ValueError("runtime commands did not change any samples")
            cases += 1
    invalid = "compensationdelay=temp=51"
    a, b = (run(exe, bytes(256), 1, 8000, invalid, "f64le") for exe in (stock, candidate))
    if a.returncode == 0 or b.returncode != a.returncode or b.stdout:
        raise ValueError("out-of-range temperature was not rejected")
    # Selecting on a tag after the filter observes property copying on both
    # ordinary frames and original frames passed through timeline bypass.
    metadata = ("asetnsamples=n=8:p=0,ametadata=mode=add:key=delay.test:value=retained,"
                "compensationdelay=m=5:enable='gte(n,2)',ametadata=mode=select:key=delay.test:value=retained")
    data = bytes(256)
    for exe in (stock, candidate):
        tagged = run(exe, data, 1, 8000, metadata, "f64le")
        tagged.check_returncode()
        if len(tagged.stdout) != len(data):
            raise ValueError("a frame lost its metadata")
    print(f"{cases} byte-identical outputs, {frames} matching frame records, frame tags preserved, "
          f"temperature refusal {a.returncode}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    opts = parser.parse_args()
    check(opts.stock, opts.candidate)
