"""Compare two-loop quantizer decisions from registered AAC encoders on real PCM."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
sys.path.insert(0, str(HERE.parents[5]))
from ports.observations import Difference, deletions, first_difference, run_case, save_case
from upstream.registered_client import cached_client

ADAPTER = "aac-encoder-twoloop"
SETTINGS = ("channels", "rate", "bitrate", "cutoff", "qscale", "pns", "stereo")
CASES = (
    (1, 48000, 48000, 0, 0, 1, 0),
    (2, 44100, 64000, 0, 0, 1, 1),
    (2, 48000, 192000, 7600, 0, 0, 0),
    (2, 32000, 64000, 0, 236, 1, 1),
    (6, 48000, 176000, 12300, 0, 1, 1),
)
FIELDS = ("channel", "type", "windows", "groups", "bands", "lambda_bits", "cutoff", "cache_generation")
RECORD = struct.Struct("=8I128s128s128i")


def link(build):
    return cached_client(build, HERE / "search_client.c")


def decisions(result):
    rows = []
    for record in RECORD.iter_unpack(result):
        row = dict(zip(FIELDS, record))
        row.update(zero_flags=record[8], codebooks=record[9], scalefactors=record[10:])
        rows.append(row)
    return rows


def compare(stock, candidate, options, pcm):
    args = [str(options[name]) for name in SETTINGS]
    raw = subprocess.check_output([stock, *args], input=pcm)
    expected = decisions(raw)
    result = subprocess.run([candidate, *args], input=pcm, stdout=subprocess.PIPE)
    if result.returncode:
        return Difference(("status",), 0, result.returncode, "exit"), expected
    if raw == result.stdout:
        return None, expected
    if len(result.stdout) % RECORD.size:
        return Difference(("output_bytes",), len(raw), len(result.stdout), "length"), expected
    return first_difference(expected, decisions(result.stdout), ("searches",)), expected


def candidates(options, pcm):
    size = options["channels"] * 1024 * 2
    frames = [pcm[i:i + size] for i in range(0, len(pcm), size)]
    for kept in deletions(frames):
        if kept:
            yield b"".join(kept)


def replay(stock_build, build, case, *, reduce=None):
    if stock_build is None:
        raise ValueError("AAC replay requires --stock DIR")
    stock = link(stock_build)
    candidate = link(build)
    def probe(options, data):
        return compare(stock, candidate, options, data)[0]
    return run_case(case, ADAPTER, probe, reduce=reduce, candidates=candidates)


def focused(stock_build, build, samples):
    calls = short = frames = 0
    stock = link(stock_build)
    candidate = link(build)
    for settings in CASES:
        options = dict(zip(SETTINGS, settings))
        pcm = subprocess.check_output([stock, "--samples", str(options["channels"])])
        diff, rows = compare(stock, candidate, options, pcm)
        if diff:
            case = Path(tempfile.mkdtemp(prefix="aac-twoloop-case-"))
            save_case(case, ADAPTER, options, pcm, diff)
            print(f"{diff}\nSaved AAC settings and input to {case}", file=sys.stderr)
            return 1
        calls += len(rows)
        short += sum(row["windows"] == 8 for row in rows)
        frames += len(pcm) // (options["channels"] * 1024 * 2)

    print(f"Matched {calls} quantizer decisions ({short} short-window decisions) from {frames} input frames.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    return focused(args.stock, args.candidate, None)


if __name__ == "__main__":
    raise SystemExit(main())
