"""Compare operation plans and public frame bytes from independent static clients."""
import argparse
import json
from io import BytesIO
from itertools import zip_longest
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from swscale.graph.check import build_one, cases, record

HERE = Path(__file__).resolve().parent


def checked_plans(stock, vive, path):
    files = []
    for name, exe in (("stock", stock), ("vive", vive)):
        target = path / (name + ".txt")
        with target.open("wb") as stream:
            subprocess.run([exe], check=True, stdout=stream)
        files.append(target)
    counts = {}
    with files[0].open() as left, files[1].open() as right:
        for a, b in zip_longest(left, right):
            if a != b:
                expected, actual = (line.split() if line else [] for line in (a, b))
                at = next(i for i, words in enumerate(zip_longest(expected, actual)) if words[0] != words[1])
                case = (a or b).partition(" =>")[0]
                raise ValueError(f"{case}, field {at}: stock {expected[at:at+5]}, Vive {actual[at:at+5]}")
            group = a.split(" ", 1)[0]
            counts[group] = counts.get(group, 0) + 1
    return counts


def public_frames(stock, vive):
    inputs = []
    bitstream = {"monob", "monow", "rgb4", "bgr4"}
    for case in cases():
        # A fully padded row is the pin's supported input to its x86 chain.
        # With unpadded packed rows the pin can also write into the next
        # slice on another thread. Both builds get identical padded input.
        if ((case[1] and case[4:6] == case[6:8]) or
                (case[2] in bitstream or case[3] in bitstream)):
            case = (*case[:11], 256, 256)
        inputs.append((*case, 0, 1, 0))
    for profile in range(1, 6):
        for sf, df in (("rgba", "gbrp"), ("rgb24", "gray")):
            inputs.append((1, 0, sf, df, 17, 9, 19, 13, 1, 0, 0, 5, 7, 0, 1, profile))
    payload = "".join(" ".join(map(str, case)) + "\n" for case in inputs).encode()
    count = 0
    for cpu in ("0", "1"):
        streams = [BytesIO(subprocess.run([exe, cpu], input=payload,
                                           stdout=subprocess.PIPE, check=True).stdout)
                   for exe in (stock, vive)]
        for case in inputs:
            for _ in range(3 if case[-1] == 5 else 2):
                a, b = (record(stream) for stream in streams)
                if a != b:
                    raise ValueError(f"frame differs: {case}, CPU mode {cpu}")
                count += 1
        if any(stream.read(1) for stream in streams):
            raise ValueError("extra public-frame observation")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        path = Path(temp)
        for name, build, link in (("stock", args.stock, None), ("vive", args.vive, args.link)):
            build_one(build, link, path / (name + "-plan"), args.cc, HERE / "compare.c")
            build_one(build, link, path / (name + "-frame"), args.cc, "frames.c")
        tests = checked_plans(path / "stock-plan", path / "vive-plan", path)
        frames = public_frames(path / "stock-frame", path / "vive-frame")
        print(json.dumps({"operation_plans": tests, "public_frames": frames}, indent=2))


if __name__ == "__main__":
    main()
