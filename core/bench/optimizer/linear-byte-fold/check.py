"""Compare complete scalar and native frames across block edges, tails and short views."""
import argparse
from pathlib import Path
import random
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
check = runpy.run_path(str(HERE.parent / "fixed-byte-bounds/check.py"))["check"]

def frames(transform, post_test=False):
    rng = random.Random(84710)
    for size in (0, 1, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 79, 80, 81, 128, 129, 193):
        for stop in sorted({0, size // 2, size, size + 1}):
            for seed in (0, 0xAF3312F1, 0x400000012, (1 << 64) - 1):
                data = rng.randbytes(size)
                state, octet, key = seed, 0, 0
                limit = max(stop, 1) if post_test else stop
                for octet in data[:limit]:
                    key = transform((state ^ octet) & 255)
                    state = (state >> 8) ^ key
                after = bytearray(data)
                if size < limit and size:
                    after[0] = state & 255
                result = state ^ octet ^ key if limit <= size else None
                yield "fold", data, stop, seed, result, bytes(after)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    core = HERE.parents[2]
    source = (HERE / "fold.vive").read_text()
    linear = lambda x: x ^ (x << 13)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        def run(source, transform, post_test=False):
            build = work / source.stem
            build.mkdir()
            check(core, args.cc, build, source, list(frames(transform, post_test)))

        run(HERE/"fold.vive", linear)
        post = work/"post.vive"
        post.write_text(source.replace("scan:\n  lt at stop -> read done\nread:", "scan:")
                        .replace("jump scan", "lt at stop -> scan done"))
        run(post, linear, post_test=True)
        literal = work/"literal.vive"
        literal.write_text("import storage\nprivate table transform u32\n  " +
            " ".join(str(linear(x)) for x in range(256)) + "\nend\n\nproc fold" + source.split("\nproc fold",1)[1])
        run(literal, linear)
        def feedback(x):
            for _ in range(8):
                x = (x >> 1) ^ (0xA997F4D1 if x & 1 else 0)
            return x
        reflected = work/"reflected.vive"
        reflected.write_text("import storage\nprivate table transform u32\n  " +
            " ".join(str(feedback(x)) for x in range(256)) + "\nend\n\nproc fold" + source.split("\nproc fold",1)[1])
        run(reflected, feedback)
        nonlinear = work/"nonlinear.vive"
        nonlinear.write_text(source.replace("xor value value high", "add value value high\n  add value value 17"))
        run(nonlinear, lambda x: x + (x << 13) + 17)

if __name__ == "__main__":
    main()
