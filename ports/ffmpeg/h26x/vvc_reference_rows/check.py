"""Exercise registered CTU dependencies, physical interpolation reads and frame workers."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.vvc_conformance import decoded_references
from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object


def probe(build, mode, w):
    objects = []
    for name, source, root in (("ctu", "probe.c", "vive_vcrw_collect"),
                               ("thread", "probe_thread.c", "vive_vcrw_schedule"),
                               ("inter", "probe_inter.c", None), ("refs", "probe_progress.c", None)):
        unit = Path("libavcodec/vvc") / (name + ".c")
        if root:
            imports = subprocess.check_output(["nm", "-u", build / unit.with_suffix(".o")], text=True).split()
            if (root in {s.lstrip("_") for s in imports}) != (mode == "checked"):
                raise ValueError(f"{mode} {unit}: unexpected import set for {root}")
        objects.append(registered_object(build, unit, HERE / source, w / f"{mode}-{name}.o"))
    exe = w / mode
    link = [arg for arg in link_line(build) if not arg.endswith(".o")]
    link[1:1] = objects
    link[link.index("-o") + 1] = exe
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([exe], text=True).splitlines()


def compare(stock, native, checked, samples, streams):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        original, fixed, surface = (probe(b, tag, work) for b, tag in
                                    ((stock, "stock"), (native, "native"), (checked, "checked")))
        if fixed != surface:
            index = next(i for i, (a, b) in enumerate(zip(fixed, surface)) if a != b)
            raise ValueError(f"row listener mismatch, native {fixed[index]}, Surface {surface[index]}")
        if "copied=131 10:68 woke=128 pixel=253" not in original[0] or "copied=131 10:131 woke=192 pixel=131" not in surface[0]:
            raise ValueError(f"windowed downsampling: {original[0]!r} / {surface[0]!r}")
        if not all(old == new for old, new in zip(original, surface) if old.split()[1] == "U"):
            raise ValueError("unscaled dependency changed")
        listeners = sum(int(row.split(" listeners=")[1].split()[0]) for row in surface)
        print(f"{len(surface)} CTU histories, {listeners} matching listeners. "
              "Pinned FFmpeg wakes at 128 complete rows and reads an unfinished pixel. "
              "Both fixes wait for row 131 and read it after 192 rows complete.", flush=True)
        for stream, oracle in streams:
            expected = oracle.read_bytes()
            for binary in (native, checked):
                for workers in (1, 4):
                    args = [binary / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-threads", str(workers),
                            "-f", "vvc", "-i", stream, "-map", "0:v:0", "-noautoscale", "-fps_mode", "passthrough",
                            "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
                    result = subprocess.check_output(args)
                    if not expected or result != expected:
                        raise ValueError(f"{stream}: {binary.name}/{workers} workers differ from {oracle}")
            print(f"{stream.name}: {len(expected):,} independent plane bytes match with 1 and 4 workers", flush=True)
        decoded_references(checked, samples, work / "fate", threads=4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "native", "checked", "samples"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--planes", type=Path, nargs=2, action="append", default=[],
                        metavar=("BITSTREAM", "REFERENCE_YUV"))
    a = parser.parse_args()
    compare(a.stock.resolve(), a.native.resolve(), a.checked.resolve(), a.samples.resolve(), a.planes)
