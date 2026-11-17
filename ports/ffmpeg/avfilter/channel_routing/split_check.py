"""Compare registered channelsplit output pads and their PCM with the source planes."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def pcm(channels, frames=53):
    return [struct.pack("<" + "h" * channels, *(sample * 29 + ch * 911 - 8000
                                                for ch in range(channels))) for sample in range(frames)]


def split(exe, layout, selection, outputs, directory, prefix, data):
    pads = "".join(f"[p{i}]" for i in range(len(outputs)))
    graph = f"asetnsamples=n=7:p=0,channelsplit=channel_layout={layout}:channels={selection}{pads}"
    args = [exe, "-nostdin", "-v", "error", "-f", "s16le", "-ar", "48000", "-ch_layout", layout,
            "-i", "pipe:0", "-filter_complex_threads", "1", "-filter_complex", graph]
    paths = []
    for i in range(len(outputs)):
        path = directory / f"{prefix}-{i}.pcm"
        args += ["-map", f"[p{i}]", "-c:a", "pcm_s16le", "-f", "s16le", path]
        paths.append(path)
    run = subprocess.run(args, input=b"".join(data), capture_output=True)
    return run, paths


def check(stock, selected):
    cases = (("stereo", "all", 2, (0, 1)),
             ("5.1", "FC+LFE", 6, (2, 3)),
             ("hexadecagonal", "all", 16, range(16)))
    streams = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for layout, selection, channels, outputs in cases:
            data = pcm(channels)
            expected = [b"".join(frame[2 * ch:2 * ch + 2] for frame in data) for ch in outputs]
            for mode, exe in (("stock", stock), ("vive", selected)):
                result, paths = split(exe, layout, selection, outputs, root,
                                      f"{layout}-{mode}", data)
                if result.returncode:
                    raise RuntimeError(f"{mode} {layout}: {result.stderr.decode()}")
                if [p.read_bytes() for p in paths] != expected:
                    raise ValueError(f"{mode} {layout}: output PCM differs from the selected source planes")
            streams += len(outputs)
        refusals = []
        for mode, exe in (("stock", stock), ("vive", selected)):
            result, paths = split(exe, "stereo", "FC", (0,), root, f"missing-{mode}", pcm(2))
            if not result.returncode or paths[0].exists() or b"not present in channel layout" not in result.stderr:
                raise ValueError(f"{mode}: expected the missing FC output to fail before writing PCM")
            refusals.append(result.returncode)
        if refusals[0] != refusals[1]:
            raise ValueError(f"missing channel return codes differ: {refusals}")
    print(f"channelsplit: {streams} mono PCM streams matched source samples; missing channel returned {refusals[0]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    check(args.stock, args.selected)
