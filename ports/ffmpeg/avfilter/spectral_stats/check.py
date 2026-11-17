"""Compare aspectralstats frame contents, frequency metadata and public graph behavior."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from avfilter.pcm_graph import render_pcm
from upstream.api_client import build_test_client


def samples(count, channels):
    state = 29
    data = bytearray()
    for n in range(count):
        for ch in range(channels):
            state = (state * 1664525 + 1013904223) & 0xffffffff
            sample = 0.0 if n < 64 else ((state >> 12) - 524288) * 2.0 ** (-21 - ch)
            if n % 113 == 0:
                sample = 0.75
            data.extend(struct.pack("<f", sample))
    return bytes(data)


def same(label, expected, actual):
    if expected != actual:
        index = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                     min(len(expected), len(actual)))
        raise ValueError(f"{label} differs at byte {index}: {expected[index:index+36]!r}, {actual[index:index+36]!r}")


def check(stock, candidate, native=False):
    cases = ((8000, 1, 32, "rect", "0", "all"),
             (48000, 2, 64, "hann", "1", "all"),
             (44101, 2, 45, "rect", "0.25", "skewness+flux+slope"),
             (96000, 3, 128, "kaiser", "0.875", "variance+flatness+rolloff"),
             (22050, 1, 30 * 3, "hamming", "1", "spread+entropy+decrease"),
             (48000, 2, 256, "hann", "0.5", "none"))
    rows = fields = total = 0
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        for rate, channels, size, window, overlap, selection in cases:
            data = samples(8 * size + 7, channels)
            label = f"{size}/{window}/{selection}/{channels}ch"
            results = []
            for i, exe in enumerate((stock, candidate)):
                tags = scratch / f"tags-{i}"
                graph = (f"aspectralstats=win_size={size}:win_func={window}:overlap={overlap}:measure={selection},"
                         f"ametadata=mode=print:file={tags}")
                runs = []
                for mux in ("f32le", "framecrc"):
                    tags.unlink(missing_ok=True)
                    run = render_pcm(exe, data, "f32le", rate, channels, graph, mux, threads=channels)
                    if run.returncode:
                        raise ValueError(f"{label}: {run.stderr.decode()}")
                    runs.append(run.stdout)
                results.append((*runs, tags.read_bytes()))
            source_pcm, crc, metadata = results[0]
            same(label+" passthrough", data, source_pcm)
            for kind, want, got in zip(("PCM", "frame timing", "metadata"), results[0], results[1]):
                same(label+" "+kind, want, got)
            times = [line for line in crc.splitlines() if line.startswith(b"0,")]
            tags = [line.partition(b"=")[0] for line in metadata.splitlines() if line.startswith(b"lavfi.aspectralstats.")]
            per_channel = 13 if selection == "all" else 0 if selection == "none" else len(selection.split("+"))
            if len(tags) != len(times) * channels * per_channel:
                raise ValueError(f"{label}: incomplete selected metadata")
            rows += len(times)
            fields += len(tags)
            total += len(data)//4
        for options in ("win_size=31", "overlap=1.01", "win_size=32:overlap=0.999:win_func=rect"):
            refusals = [render_pcm(exe, bytes(256), "f32le", 8000, 1, "aspectralstats="+options, "f32le")
                        for exe in (stock, candidate)]
            if refusals[0].returncode == 0 or refusals[0].returncode != refusals[1].returncode:
                raise ValueError(f"{options}: graph refusal differs")
        print(f"aspectralstats: {total} unchanged samples, {rows} timed frames, {fields} selected tags, three refusals")
        if native:
            clients = [build_test_client(exe.resolve().parent, Path(__file__).with_name("live.c"), scratch/name)
                       for exe, name in ((stock, "stock"), (candidate, "checked"))]
            count = 0
            for mode in range(4):
                for selection, window in (("all", "rect"), ("skewness+flux+slope", "hann"),
                                          ("all", "kaiser"), ("none", "rect")):
                    runs = [subprocess.run([client, str(mode), selection, window], capture_output=True, check=True)
                            for client in clients]
                    same(f"native {mode}/{window}/{selection} frames", runs[0].stdout, runs[1].stdout)
                    count += sum(line.startswith(b"frame ") for line in runs[0].stdout.splitlines())
            print(f"aspectralstats: {count} retained/writable native frames under all rounding modes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    check(args.stock, args.candidate, args.native)
