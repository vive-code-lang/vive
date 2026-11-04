"""Time complete checked byte comparisons at different lengths and common prefixes."""
import argparse
import ctypes as ct
import json
from pathlib import Path
import random
import subprocess
import time

HERE = Path(__file__).resolve().parent
LENGTHS = (2, 4, 8, 9, 14, 17, 22, 30, 33, 46, 51, 57, 62, 64, 65, 70,
           79, 83, 95, 111, 129, 191, 254, 383, 1025, 3073)


class Pair(ct.Structure):
    _fields_ = [("left", ct.c_void_p), ("right", ct.c_void_p),
                ("left_size", ct.c_size_t), ("right_size", ct.c_size_t)]


def build(sdk, folder, cc, flags):
    folder.mkdir(parents=True, exist_ok=True)
    unit = folder / "order.c"
    with unit.open("w") as out:
        subprocess.run([sdk / ".lake/build/bin/nativeC", "export", sdk / "std/byte_order.vive",
                        "byte_compare", "vive_order"], stdout=out, check=True)
    lib = folder / "order.so"
    subprocess.run([cc, "-std=c11", "-O3", *flags, "-shared", "-fPIC", "-I", sdk / "runtime",
                    unit, HERE / "batch.c", "-o", lib], check=True)
    batch = ct.CDLL(str(lib.resolve())).key_batch
    batch.argtypes = [ct.POINTER(Pair), ct.c_size_t, ct.c_uint]
    batch.restype = ct.c_uint64
    return batch


def corpus(size, position, rng):
    backing = []
    pairs = []
    digest = 0
    for _ in range(64):
        n = rng.choice(LENGTHS) if size == "mixed" else size
        left = rng.randbytes(n)
        right = bytearray(left)
        at = {"early": 0, "middle": n//2, "late": n-1, "equal": n,
              "mixed": rng.randrange(n+1)}[position]
        if at < n:
            right[at] ^= 128
        if size == "mixed" and rng.randrange(4) == 0:
            right = right[:rng.randrange(n+1)]
        pointers = []
        for value in (left, right):
            offset = rng.randrange(64)
            buf = ct.create_string_buffer(bytes(offset) + bytes(value))
            backing.append(buf)
            pointers.append(ct.addressof(buf) + offset)
        pairs.append(Pair(*pointers, n, len(right)))
        digest += 1 + (left > right) - (left < right)
    return backing, (Pair * len(pairs))(*pairs), digest


def measure(arms, seed, blocks):
    rng = random.Random(seed)
    results = []
    for size in (63, *LENGTHS, "mixed"):
        for position in ("early", "middle", "late", "equal", "mixed"):
            backing, pairs, digest = corpus(size, position, rng)
            repetitions = 512 if isinstance(size, int) and size < 384 else 64
            samples = {name: [] for name in arms}
            for _ in range(blocks):
                order = list(arms)
                rng.shuffle(order)
                for name in order:
                    start = time.perf_counter_ns()
                    got = arms[name](pairs, len(pairs), repetitions)
                    elapsed = time.perf_counter_ns() - start
                    assert got == digest * repetitions, (size, position, name)
                    samples[name].append(elapsed / (len(pairs) * repetitions))
            results.append(dict(group="diagnostic" if size == 63 else "fresh", length=size,
                                position=position, ns_per_call=samples))
    return dict(seed=seed, results=results)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("before", type=Path, help="built Core SDK")
    cli.add_argument("after", type=Path)
    cli.add_argument("folder", type=Path)
    cli.add_argument("--reference", type=Path, help="optional earlier SDK")
    cli.add_argument("--cc", default="clang")
    cli.add_argument("--flag", action="append", default=[])
    cli.add_argument("--blocks", type=int, default=17)
    cli.add_argument("--seed", type=int, default=431)
    args = cli.parse_args()
    sdks = {"before": args.before, "after": args.after}
    if args.reference:
        sdks["reference"] = args.reference
    arms = {name: build(sdk, args.folder / name, args.cc, args.flag) for name, sdk in sdks.items()}
    result = measure(arms, args.seed, args.blocks)
    (args.folder / f"keys-{args.seed}.json").write_text(json.dumps(result, separators=(",", ":")) + "\n")
