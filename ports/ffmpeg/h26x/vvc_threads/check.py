"""Compare VVC spatial dependency credits and task submissions through registered FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.vvc_conformance import decoded_references
from h26x.vvc_threads.build import ROOTS
from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object

UNIT = Path("libavcodec/vvc/thread.c")


def client(build, work, mode):
    names = subprocess.check_output(["nm", "-u", build / UNIT.with_suffix(".o")], text=True).split()
    expected = {"vive_" + root for roots in ROOTS.values() for root in roots}
    actual = expected & {n.lstrip("_") for n in names}
    if actual != (expected if mode == "checked" else set()):
        raise ValueError(f"{build}: unexpected VVC task imports {actual}")
    obj = registered_object(build, UNIT, HERE / "graph_probe.c", work / (mode + ".o"))
    cmd = [v for v in link_line(build) if not v.endswith(".o")]
    exe = work / mode
    cmd[1:1] = [obj]
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def compare(programs, args):
    a, b = (subprocess.check_output([p, *args]) for p in programs)
    if not b or a != b:
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"VVC task mismatch at byte {i}: {a[max(0,i-20):i+80]!r} / {b[max(0,i-20):i+80]!r}")
    return b


def run(native, checked, samples):
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        programs = [client(b, w, label) for b, label in ((native, "native"), (checked, "checked"))]
        tape = compare(programs, [])
        if b" queue " not in tape:
            raise ValueError("no CTU task was submitted")
        print(f"{tape.count(b'edge '):,} stage/grid events and {tape.count(b' queue '):,} real task queue entries match")
        for rel in ("vvc/wpp-single-slice-pic.vvc", "vvc-conformance/SLICES_A_3.bit", "vvc/Hierarchical.bit"):
            for n in (1, 4):
                args = ["-v", "error", "-nostdin", "-threads", str(n), "-f", "vvc", "-i", samples / rel,
                        "-map", "0:v:0", "-c:v", "rawvideo", "-threads", "1", "-fps_mode", "passthrough",
                        "-f", "framecrc", "-"]
                crcs = [subprocess.check_output([b / "ffmpeg", *args]) for b in (native, checked)]
                if not any(row.startswith(b"0,") for row in crcs[0].splitlines()) or crcs[0] != crcs[1]:
                    raise ValueError(f"{rel}: {n}-thread picture mismatch")
        decoded_references(checked, samples, w / "fate")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("native", "checked", "samples"):
        cli.add_argument(name, type=Path)
    a = cli.parse_args()
    run(a.native.resolve(), a.checked.resolve(), a.samples.resolve())
