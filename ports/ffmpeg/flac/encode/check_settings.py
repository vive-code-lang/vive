"""Compare public option negotiation and initial/final FLAC STREAMINFO in two FFmpeg builds."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def configurations():
    base = (-1, 44100, 0, 16, 16, 0, "stereo", "-")
    yield base
    for index, choices in enumerate((
            range(-2, 14),
            (0, 1, 7999, 8000, 16000, 22050, 24000, 32000, 44100, 48000, 65534, 65535,
             88200, 96000, 176400, 192000, 254000, 255000, 655340, 655350, 1048575, 1048576),
            (-1, 1, 15, 16, 191, 192, 255, 256, 257, 4608, 65535, 65536))):
        for value in choices:
            yield (*base[:index], value, *base[index + 1:])
    for depth in (-1, 0, 8, 16, 23, 24, 25, 32):
        for experimental in (0, 1):
            yield (*base[:3], 32, depth, experimental, *base[6:])
    for layout in ("mono", "2.1", "3.0", "3C", "4.0", "quad", "quad(side)", "5.0",
                   "5.0(side)", "5.1", "5.1(side)", "6.0", "7.1", "9C"):
        yield (*base[:6], layout, "-")
    for level in (0, 2, 5, 11, 12):
        for options in ("lpc_type=none,min_prediction_order=21,max_prediction_order=2",
                        "lpc_type=fixed,min_prediction_order=20,max_prediction_order=21",
                        "lpc_type=levinson,min_prediction_order=7,max_prediction_order=2",
                        "lpc_type=cholesky,prediction_order_method=search",
                        "min_partition_order=1", "max_partition_order=0",
                        "min_partition_order=4,max_partition_order=3"):
            yield (level, *base[1:7], options)


def check(stock, checked):
    rows = [(*row, 0) for row in configurations()]
    # Fixed block codes, both explicit-length header forms, the final short
    # block, and the thresholds between kHz, Hz/10 and inherited sample rates.
    for rate in (44100, 44101, 254000, 255000, 65535, 655340, 655350):
        for block, samples in ((192, 192), (576, 257), (4608, 17)):
            rows.append((-1, rate, block, 16, 16, 0, "stereo", "-", samples))
    source = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    runs = [subprocess.run([exe], input=source, text=True, capture_output=True, check=True)
            for exe in (stock, checked)]
    assert runs[0].stderr == runs[1].stderr, (runs[0].stderr, runs[1].stderr)
    outputs = [run.stdout.splitlines() for run in runs]
    assert len(outputs[0]) == len(rows) == len(outputs[1])
    for row, expected, actual in zip(rows, *outputs):
        assert expected == actual, (row, expected, actual)
    refused = sum(line.startswith("-") for line in outputs[0])
    print(f"{len(rows)} public configurations matched, including {refused} refused opens, "
          f"{sum(row[-1] > 0 for row in rows)} complete packets and "
          f"{len(runs[0].stderr.splitlines())} diagnostics")


def build_probe(build, output):
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [output, "-O2", "-I.", "-Isrc", HERE / "settings_probe.c"]
    subprocess.run(link, cwd=build, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        stock, checked = (Path(directory) / name for name in ("stock", "checked"))
        build_probe(args.stock.resolve(), stock)
        build_probe(args.checked.resolve(), checked)
        check(stock, checked)
