"""Compare audio bytes, ownership, downmix negotiation and timeline through registered aresample."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from upstream.api_client import build_test_client


def compare(stock, selected, work):
    outputs = []
    raw = []
    for name, exe in (("stock", stock), ("selected", selected)):
        client = build_test_client(exe.resolve().parent, Path(__file__).with_name("live.c"), work/name)
        path = work/(name + ".pcm")
        outputs.append(subprocess.check_output([client, path]).decode().splitlines())
        raw.append(path.read_bytes())
    if outputs[0] != outputs[1]:
        for i, (expected, actual) in enumerate(zip(*outputs)):
            if expected != actual:
                raise ValueError(f"Record {i}: {expected!r} versus {actual!r}")
        raise ValueError(f"Record count differs: {len(outputs[0])} versus {len(outputs[1])}")
    if raw[0] != raw[1]:
        offset = next((i for i, (a,b) in enumerate(zip(*raw)) if a != b), min(map(len,raw)))
        raise ValueError(f"Output PCM differs at byte {offset}")
    frames = sum(" frame=" in line for line in outputs[0])
    print(f"aresample: {frames} frames, {len(raw[0])} PCM bytes and {len(outputs[0])-frames} "
          "configuration/EOF/allocation records matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        compare(args.stock, args.selected, Path(tmp))
