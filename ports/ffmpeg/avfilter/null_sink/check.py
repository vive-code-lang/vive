"""Compare the two registered media sinks and observe the references they release."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def check(stock, selected):
    audio = b"".join(struct.pack("<hh", i * 3, -i * 7) for i in range(927))
    video = bytes((i * 31 + i // 9) & 255 for i in range(17 * 9 * 5))
    streams = (
        ("audio", audio, ("-f", "s16le", "-ar", "8000", "-ac", "2"), "asplit", "anullsink",
         ("-c:a", "pcm_s16le"), "s16le"),
        ("video", video, ("-f", "rawvideo", "-video_size", "17x9", "-pixel_format", "gray", "-framerate", "12"),
         "split", "nullsink", ("-c:v", "rawvideo", "-threads:v", "1"), "rawvideo"),
    )
    for name, payload, input_args, split, sink, codec, raw in streams:
        graph = f"{split}=2[discard][keep];[discard]{sink}"
        for mux in (raw, "framecrc"):
            outputs = [subprocess.run([exe, "-nostdin", "-v", "error", *input_args, "-i", "pipe:0",
                "-filter_complex", graph, "-map", "[keep]", *codec, "-f", mux, "pipe:1"],
                input=payload, capture_output=True, check=True).stdout for exe in (stock, selected)]
            if outputs[0] != outputs[1] or not outputs[0] or mux == raw and outputs[0] != payload:
                raise ValueError(f"{name} {mux} differed")
    print("null sinks: both retained graph branches preserved PCM, pixels and framecrc")


def live(stock, selected):
    from upstream.api_client import build_test_client
    with tempfile.TemporaryDirectory() as tmp:
        for i, exe in enumerate((stock, selected)):
            client = build_test_client(exe.resolve().parent, Path(__file__).resolve().with_name("live.c"), Path(tmp)/str(i))
            subprocess.run([client], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    args = p.parse_args()
    check(args.stock, args.selected)
    live(args.stock, args.selected)
