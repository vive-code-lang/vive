"""Compare frame metadata, reference transfers, hardware exits and grain dispatch."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.decoder_probe import decoder_trace


def check(stock, checked):
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        source = HERE / "check_frame.c"
        control = decoder_trace(stock, source, directory / "stock")
        candidate = decoder_trace(checked, source, directory / "surface",
                                  ("vive_hevc_finish_picture", "vive_hevc_output_metadata"))
        assert len(control) == 704 and len(candidate) == len(control)
        for left, right in zip(control, candidate):
            if left != right:
                raise AssertionError(f"stock {left.decode()}\nSurface {right.decode()}")
        print("512 side-data ownership traces and 192 frame-completion traces matched")


def streams(stock, checked, samples):
    targets = ("fate-hevc-hdr10-plus-metadata", "fate-hevc-hdr-vivid-metadata")
    for build in (stock, checked):
        subprocess.run(["make", *targets, "SAMPLES=" + str(samples)], cwd=build, check=True)
        for target in targets:
            name = target.removeprefix("fate-")
            receipt = (build / "tests/data/fate" / (name + ".rep")).read_text().split(":")
            assert receipt[:2] == [name, "0"], receipt
    for name in ("hdr10_plus_h265_sample.hevc", "hdr_vivid_h265_sample.hevc", "dv84.mov"):
        args = ["-v", "error", "-select_streams", "v:0", "-show_frames", "-of", "json",
                samples / "hevc" / name]
        reference, actual = (subprocess.check_output([b / "ffprobe", *args]) for b in (stock, checked))
        frames = json.loads(reference)["frames"]
        kinds = {side["side_data_type"] for frame in frames for side in frame.get("side_data_list", [])}
        assert frames and kinds and reference == actual, name
        print(f"{name}: {len(frames)} frame metadata records matched")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--checked", type=Path, required=True)
    cli.add_argument("--samples", type=Path, help="FFmpeg FATE media directory")
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve())
    if args.samples:
        streams(args.stock.resolve(), args.checked.resolve(), args.samples.resolve())
