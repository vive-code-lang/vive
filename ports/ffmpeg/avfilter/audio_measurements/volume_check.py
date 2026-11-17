"""Compare every volumedetect report line and the forwarded PCM against stock."""
from pathlib import Path
import re
import struct
import subprocess

STAT = re.compile(rb'\[.*?volumedetect[^\]]*\]\s*(n_samples|mean_volume|max_volume|histogram_\d+db): (.*)')


def measure(exe, values, channels, planar):
    fmt = "s16p" if planar else "s16"
    data = struct.pack(f"<{len(values)}h", *values)
    args = [exe, "-v", "info", "-nostats", "-hide_banner", "-nostdin", "-f", "s16le", "-ar", "48000",
            "-ac", str(channels), "-i", "pipe:0", "-filter_threads", "1", "-af",
            f"asetnsamples=n=17:p=0,aformat=sample_fmts={fmt},volumedetect",
            "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
    run = subprocess.run(args, input=data, capture_output=True)
    if run.returncode or run.stdout != data:
        raise ValueError(f"{exe}: forwarded {len(run.stdout)}/{len(data)} bytes, status {run.returncode}: {run.stderr!r}")
    report = [(name.decode(), value.decode()) for name, value in STAT.findall(run.stderr)]
    if not report or ("n_samples", str(len(values))) not in report:
        raise ValueError(f"{exe}: sample count missing from {report}")
    return report


def check(stock, selected):
    # The sparse tail places empty bins between the two loudest signal levels.
    sparse = [-32768, 32767, -32768] + [8192] * 24 + [1, 0, -1] * 9989
    signals = [(1, False, []), (1, False, [0] * 999), (2, True, [0] * 1000),
               (1, True, [-32768] * 1703), (1, False, sparse),
               (10, True, [i % 65536 - 32768 for i in range(40000)]),
               (2, False, list(range(-32768, 32768)))]
    for channels, planar, values in signals:
        expected, actual = (measure(exe, values, channels, planar) for exe in (stock, selected))
        if actual != expected:
            raise ValueError(f"{channels} channels, planar={planar}: {actual!r} differs from {expected!r}")
    print(f"volumedetect: {len(signals)} identical EOF reports and {sum(len(v) for _, _, v in signals)} forwarded samples")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    check(args.stock, args.selected)
