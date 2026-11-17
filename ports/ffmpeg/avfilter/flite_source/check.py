"""Compare registered speech, frame clocks and voice lifetimes with stock FFmpeg."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avfilter.linked_tests import linked_tests

VOICES = ("awb", "kal", "kal16", "rms", "slt")


def render(exe, graph, fmt="framecrc", *, options=()):
    return subprocess.run([exe, "-nostdin", "-hide_banner", "-v", "info", *options,
                           "-filter_complex_threads", "1", "-filter_complex", graph + "[out]",
                           "-map", "[out]", "-c:a", "pcm_s16le", "-f", fmt, "pipe:1"], capture_output=True)


def check(stock, selected, tmp):
    text = tmp / "speech.txt"
    text.write_bytes(b"\nFirst line.\n\nSecond line!\nLast line\n")
    nul = tmp / "nul.txt"
    nul.write_bytes(b"End here.\0Do not read this sentence.")
    empty = tmp / "empty.txt"
    empty.write_bytes(b"")
    graphs = [f"flite=text=Say hello:voice={voice}:n={n}" for voice, n in zip(VOICES, [511, 120, 37, 2048, 333])]
    graphs.extend(["flite=text=Default voice", f"flite=textfile={text}:v=kal16:nb_samples=149",
                   f"flite=textfile={nul}:n=1024", "flite=text=End here.:n=1024",
                   "flite=text=No frames:n=0",
                   "flite=text=One:v=kal[a];flite=text=Two:v=kal[b];[a][b]amix=inputs=2"])
    total_samples = total_frames = 0
    pcm_by_graph = {}
    for graph in graphs:
        for fmt in ("s16le", "framecrc"):
            a, b = (render(exe, graph, fmt) for exe in (stock, selected))
            if a.returncode or b.returncode or a.stdout != b.stdout:
                raise ValueError(f"{graph}, {fmt}: codes {a.returncode}/{b.returncode}, "
                                 f"bytes {len(a.stdout)}/{len(b.stdout)}\n{a.stderr.decode()}\n{b.stderr.decode()}")
            if fmt == "s16le":
                pcm_by_graph[graph] = a.stdout
                if not any(a.stdout) and ":n=0" not in graph:
                    raise ValueError(f"{graph}: empty speech")
                total_samples += len(a.stdout) // 2
            else:
                records = [line.split(b",") for line in a.stdout.splitlines() if line.startswith(b"0,")]
                count = 0
                for record in records:
                    _, dts, pts, duration, size, _ = record
                    if int(pts) != count or int(dts) != count or int(size) != 2 * int(duration):
                        raise ValueError(f"{graph}: unexpected mono S16 frame {record}")
                    count += int(duration)
                if count * 2 != len(pcm_by_graph[graph]):
                    raise ValueError(f"{graph}: frame sizes and PCM differ")
                total_frames += len(records)
    if pcm_by_graph[f"flite=textfile={nul}:n=1024"] != pcm_by_graph["flite=text=End here.:n=1024"]:
        raise ValueError("text after an embedded NUL was spoken")

    listing = [render(exe, "flite=list_voices=1") for exe in (stock, selected)]
    for r in listing:
        voices = re.findall(r"^\[Parsed_flite_0 @ [^\]]+\] (\w+)$", r.stderr.decode(), re.M)
        if r.returncode or tuple(voices) != VOICES:
            raise ValueError(f"voice listing: {r.returncode}, {voices}")
    failures = [("flite", "No speech text specified"),
                ("flite=text=", "Error initializing filters"),
                (f"flite=textfile={empty}", "Error initializing filters"),
                (f"flite=text=Two:textfile={text}", "Both text and textfile options set"),
                (f"flite=textfile={tmp/'missing'}", "could not be read"),
                ("flite=text=One:v=Kal", "Could not find voice 'Kal'"),
                ("flite=text=One:n=-1", "out of range")]
    for graph, diagnostic in failures:
        a, b = (render(exe, graph) for exe in (stock, selected))
        if (not a.returncode or a.returncode != b.returncode or a.stdout != b.stdout or
                any(diagnostic not in r.stderr.decode() for r in (a, b))):
            raise ValueError(f"{graph}, expected {diagnostic}: {a.stderr.decode()} / {b.stderr.decode()}")

    for constraint in ("sample_fmts=flt", "sample_rates=44100", "channel_layouts=stereo"):
        graph = "flite=text=One,aformat=" + constraint
        a, b = (render(exe, graph, options=("-noauto_conversion_filters",)) for exe in (stock, selected))
        if (not a.returncode or a.returncode != b.returncode or a.stdout != b.stdout or
                any(b"automatic conversion is disabled" not in r.stderr for r in (a, b))):
            raise ValueError(f"{constraint}: format refusal differs")
    results = []
    for exe in (stock, selected):
        driver, = linked_tests(exe.parent, tmp, (HERE / "lifetime.c",))
        results.append(subprocess.run([driver], capture_output=True, check=True).stdout)
    if not results[0] or results[0] != results[1]:
        raise ValueError("shared voice lifetime frames or PCM differ")
    print(f"{len(graphs)} graphs, {2 * len(graphs)} equal PCM/FRAMECRC outputs, "
          f"{total_samples} mono samples, {total_frames} frames, {len(VOICES)} listed voices, "
          f"{len(failures)} option/file failures, 3 format refusals; shared/reopened voice records and PCM "
          f"match ({len(results[0])} bytes), idle/ENOMEM/retry/repeated EOF verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.selected.resolve(), Path(tmp))
