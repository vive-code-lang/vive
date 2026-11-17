"""Compare PSNR frame output, frame metadata, log formats and graph refusals."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from upstream.api_client import build_test_client


def frames(width, height, subsampling, components, depth, count):
    row_bytes = 1 if depth == 8 else 2
    mask = (1 << depth) - 1
    master, reference = bytearray(), bytearray()
    for t in range(count):
        for c in range(components):
            sx, sy = subsampling if c in (1, 2) else (0, 0)
            w, h = ((width + (1 << sx) - 1) >> sx), ((height + (1 << sy) - 1) >> sy)
            for y in range(h):
                for x in range(w):
                    value = (x * 313 + y * 677 + c * 733 + t * 977) & mask
                    other = value
                    if t % 4 and (x + y) % (2+c) == 0:
                        other = mask if c == 0 else value ^ ((1 << (depth-3)) + 13)
                    if x == y == 0 and t == 3:
                        value, other = 0, mask
                    master.extend(value.to_bytes(row_bytes, "little"))
                    reference.extend(other.to_bytes(row_bytes, "little"))
    return bytes(master), bytes(reference)


def clean_lines(stderr):
    report = []
    for line in stderr.decode(errors="replace").splitlines():
        match = re.search(r"(PSNR .* average:|master and reference frames use different color ranges|"
                          r"not matching timebases found|stats_add_max was specified|"
                          r"Width and height of input videos must be same|Could not open stats file)", line)
        if match:
            report.append(line[match.start():])
    return report


def render(exe, inputs, fmt, size, graph, mux):
    argv = [exe, "-nostats", "-nostdin", "-hide_banner", "-loglevel", "repeat+info",
            "-filter_complex_threads", "3"]
    for path in inputs:
        argv.extend(["-f", "rawvideo", "-pixel_format", fmt, "-video_size", size, "-framerate", "13", "-i", path])
    argv.extend(["-filter_complex", graph, "-map", "[out]", "-c:v", "rawvideo", "-threads:v", "1",
                 "-f", mux, "-y", "/dev/null" if mux == "null" else "pipe:1"])
    return subprocess.run(argv, capture_output=True)


def assert_equal(label, expected, observed):
    if expected != observed:
        at = next((n for n, (x, y) in enumerate(zip(expected, observed)) if x != y), min(len(expected), len(observed)))
        raise ValueError(f"{label} differs at {at}: {expected[at:at+28]!r} vs {observed[at:at+28]!r}")


def check(stock, selected, native=False):
    cases = (
        ("gray", (0, 0), 1, 8, "", 1, False, 5),
        ("gray16le", (0, 0), 1, 16, "eof_action=pass:repeatlast=0", 2, True, 3),
        ("yuv420p", (1, 1), 3, 8, "enable='not(between(n,1,2))'", 2, False, 5),
        ("yuv422p10le", (1, 0), 3, 10, "shortest=1", 2, True, 3),
        ("yuv444p16le", (0, 0), 3, 16, "", 1, False, 5),
        ("yuva420p", (1, 1), 4, 8, "", 2, True, 5),
        ("gbrp9le", (0, 0), 3, 9, "", 2, True, 5),
        ("gbrap12le", (0, 0), 4, 12, "", 2, True, 5),
    )
    metadata = frames_seen = rows = 0
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        left, right, meta, stats = (folder / key for key in ("master.raw", "reference.raw", "metadata", "stats"))
        for fmt, sub, components, depth, extra, version, output_max, references in cases:
            width, height = 19, 13
            master, ref = frames(width, height, sub, components, depth, 5)
            left.write_bytes(master)
            right.write_bytes(ref[:len(ref) * references // 5])
            options = f"stats_file={stats}:stats_version={version}:output_max={int(output_max)}"
            if extra:
                options += ":"+extra
            graph = f"[0:v]setparams=range=full[a];[1:v]setparams=range=limited[b];[a][b]psnr={options},metadata=print:file={meta}[out]"
            observations = []
            for exe in (stock, selected):
                result = {}
                for mux in ("rawvideo", "framecrc"):
                    meta.unlink(missing_ok=True)
                    stats.unlink(missing_ok=True)
                    call = render(exe, (left, right), fmt, "19x13", graph, mux)
                    if call.returncode:
                        raise ValueError(f"{fmt}/{mux}: {call.stderr.decode(errors='replace')}")
                    result[mux] = call.stdout
                result["metadata"] = meta.read_bytes()
                result["stats"] = stats.read_bytes()
                result["summary and warnings"] = clean_lines(call.stderr)
                observations.append(result)
            want, got = observations
            for key in want:
                assert_equal(f"{fmt}/{key}", want[key], got[key])
            assert_equal(fmt+" passthrough", master[:len(got["rawvideo"])], got["rawvideo"])
            times = [line for line in got["framecrc"].splitlines() if line.startswith(b"0,")]
            reports = [line for line in got["stats"].splitlines() if line.startswith(b"n:")]
            if not times or not reports or not any(line.startswith("PSNR ") for line in got["summary and warnings"]):
                raise ValueError(f"{fmt}: expected measured frames and final PSNR summary")
            if version == 2 and not got["stats"].startswith(b"psnr_log_version:2 fields:n,mse_avg,"):
                raise ValueError(f"{fmt}: missing v2 header")
            frames_seen += len(times)
            rows += len(reports)
            metadata += got["metadata"].count(b"lavfi.psnr.")
        left.write_bytes(bytes(range(64)))
        right.write_bytes(bytes(reversed(range(64))))
        for string, success in (("f=-:stats_version=2:output_max=1", True),
                                ("output_max=1", True), ("f=-:output_max=1", False),
                                (f"f={folder}/missing/report", False)):
            graph = f"[0:v][1:v]psnr={string}[out]"
            calls = [render(exe, (left, right), "gray", "8x8", graph, "null") for exe in (stock, selected)]
            if bool(calls[0].returncode) == success or calls[0].returncode != calls[1].returncode:
                raise ValueError(f"{string}: unexpected process status")
            assert_equal(string+" output", calls[0].stdout, calls[1].stdout)
            assert_equal(string+" diagnostic", clean_lines(calls[0].stderr), clean_lines(calls[1].stderr))
        print(f"PSNR: {frames_seen} bit-identical master frames, {rows} stats rows, {metadata} metadata values, stdout and refusal cases")
        if native:
            source = Path(__file__).with_name("live.c")
            clients = [build_test_client(exe.resolve().parent, source, folder/name)
                       for name, exe in (("stock", stock), ("selected", selected))]
            runs = [subprocess.run([client], capture_output=True, check=True) for client in clients]
            assert_equal("held video graphs and row DSP", runs[0].stdout, runs[1].stdout)
            print(f"PSNR: {len(runs[0].stdout.splitlines())} native DSP, held-frame and rejection observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--native", action="store_true")
    options = parser.parse_args()
    check(options.stock, options.selected, options.native)
