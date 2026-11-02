#!/usr/bin/env python3
"""Compare checked native results, caller-visible writes and real joins to the original scalar frames."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as C
import json
from pathlib import Path
import random
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import CACHE, CORE, HERE, ROOT, emit, library

U = C.c_uint64
B = C.c_uint8
P = C.POINTER(B)
W = C.POINTER(U)
MAX = (1 << 64) - 1
SENTINEL = 0xDEADBEEFEE789012


def buffer(data):
    return (B * len(data)).from_buffer_copy(data)


def call(fn, args, count):
    outputs = [U(SENTINEL) for _ in range(count)]
    ok = fn(*args, *(C.byref(x) for x in outputs))
    values = tuple(x.value for x in outputs)
    if not ok and values != (SENTINEL,) * count:
        raise AssertionError(("refusal published", values))
    return values if ok else None


def function(lib, name, inputs, outputs):
    fn = getattr(lib, "vive_" + name)
    fn.restype = C.c_bool
    fn.argtypes = [*inputs, *([W] * outputs)]
    return fn


def prepare(args):
    dest = args.cache / "frames"
    states = dest / "reference"
    states.mkdir(parents=True, exist_ok=True)
    with tarfile.open(HERE / "source/reference_states.tar.xz") as original:
        original.extractall(states, filter="data")
    names = (states / "names.txt").read_text().splitlines()
    jobs = [(states / (name + ".vive"), "inspect", name) for name in names]
    jobs += [(HERE / "source/worker.vive", "worker_rows", "worker_rows"),
             (HERE / "source/joined_workers.vive", "joined_records", "joined_records"),
             (ROOT / "core/bench/optimizer/byte-equality/cases.vive", "published_rows", "published_rows")]
    for arm in CORE:
        core = getattr(args, arm + "_core")
        out = dest / arm
        out.mkdir(exist_ok=True)
        def source(job):
            source_file, proc, symbol = job
            src = out / (symbol + ".c")
            # Keep separate source directories because the 34 roots share the name inspect.
            staged = out / symbol / src.name
            emit(core, source_file, proc, "vive_" + symbol, staged)
            return staged
        with ThreadPoolExecutor(args.jobs) as pool:
            compiled = list(pool.map(source, jobs))
        library(args.cc, [*compiled, core / "runtime/runtime.c"], core / "runtime", out / "records.so")


def walk(data, pos, limit, value):
    while pos < limit:
        if pos + 2 > len(data): return False, pos, value
        value = int.from_bytes(data[pos:pos+2], "big")
        pos += 2
        if pos + 4 > len(data): return False, pos, value
        value = int.from_bytes(data[pos:pos+4], "little")
        pos += 4
    return True, pos, value


def worker(data, pos, limit, seed, mode):
    a, b = seed, seed ^ 123
    if not mode:
        at = pos
        while at < limit:
            if at + 2 > len(data): return 3, pos, b, a
            at += 2
        return 7, pos, b, a
    while pos < limit:
        if pos + 2 > len(data): return 3, pos, a, b
        a = int.from_bytes(data[pos:pos+2], "big")
        pos += 2
        if pos + 4 > len(data): return 3, pos, a, b
        b = int.from_bytes(data[pos:pos+4], "little")
        pos += 4
    return 7, pos, a, b


def grade_states(lib, states, per_root):
    result = {}
    for name in (states / "names.txt").read_text().splitlines():
        fn = function(lib, name, [P, C.c_size_t, P, C.c_size_t, U, U, U, U], 2)
        rows = (states / (name + ".rows")).read_text().splitlines()
        refusals = 0
        for line in rows[:per_root]:
            fields = line.split()
            n, m, salt, start, limit, nonce, mode = map(int, fields[:7])
            a = buffer(bytes((i*37 + salt*11) & 255 for i in range(n)))
            b = buffer(bytes((i*53 + salt*7) & 255 for i in range(m)))
            want = None if fields[7] == "err" else tuple(map(int, fields[7].split(",")))
            got = call(fn, [a, n, b, m, start, limit, nonce, mode], 2)
            if got != want: raise AssertionError((name, line, got, want))
            refusals += want is None
        result[name] = {"frames": min(len(rows), per_root), "refusals": refusals}
    return result


def grade_calls(lib, count):
    rng = random.Random(1531)
    fn = function(lib, "worker_rows", [P, C.c_size_t, U, U, U, U], 4)
    published = function(lib, "published_rows", [P, C.c_size_t, P, C.c_size_t, U, U], 1)
    outcomes = {}
    for i in range(count):
        n = rng.choice([0,1,2,3,5,6,11,12,37,63,128,399])
        data = bytes(rng.randrange(256) for _ in range(n))
        pos = rng.choice([0,1,5,n//2,n,n+1,MAX-1,MAX])
        limit = rng.choice([0,7,n,n+4,MAX])
        seed, mode = rng.getrandbits(64), rng.randrange(2)
        a = buffer(data)
        want = worker(data, pos, limit, seed, mode)
        got = call(fn, [a,n,pos,limit,seed,mode], 4)
        if got != want: raise AssertionError(("worker_rows", i, got, want))
        complete = walk(data, pos, limit, seed)[0]
        public = call(published, [a,n,None,0,pos,limit], 1)
        expected = ((limit+31 if complete else pos+13) & MAX,)
        if public != expected: raise AssertionError(("published_rows", i, public, expected))
        key = f"{mode}/{want[0]}"
        outcomes[key] = outcomes.get(key, 0) + 1
    return {"worker_rows": count, "published_rows": count, "outcomes": outcomes}


def grade_joins(lib, count):
    rng = random.Random(57587)
    fn = function(lib, "joined_records", [P,C.c_size_t,P,C.c_size_t,U,U,U,U], 5)
    lib.inject_failure.argtypes = [C.c_int]
    lib.creation_count.restype = C.c_uint
    outcomes = {}
    for i in range(count):
        n, m = rng.choice([0,1,2,6,17,42,99,384,1536,8192]), rng.choice([1,4,5,15,39,145,1536])
        left, right = bytes((x*9+7)&255 for x in range(n)), bytes((x*67+13)&255 for x in range(m))
        pos = rng.choice([0,1,n,n+1,MAX])
        l, r = rng.choice([n,n+7,2,12,MAX]), rng.choice([m,m+11,2,19,MAX])
        seed = rng.getrandbits(64)
        a, b = buffer(left), buffer(right)
        fail = i % 13 == 0
        lib.inject_failure(fail)
        old = lib.creation_count()
        got = call(fn, [a,n,b,m,pos,l,r,seed], 5)
        ls, lp, lv = walk(left, pos, l, seed)
        rs, rp, rv = walk(right, pos, r, seed ^ 123)
        want = (255,pos,seed,pos,seed^123) if fail else (int(ls)+2*int(rs),lp,lv,rp,rv)
        if got != want or lib.creation_count() != old+1 or bytes(a) != left or bytes(b) != right:
            raise AssertionError(("joined_records", i, got, want))
        outcomes[str(want[0])] = outcomes.get(str(want[0]), 0) + 1
    return {"pthread_create": count, "outcomes": outcomes}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--original", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    root = args.cache.resolve() / "frames"
    results = {}
    for role in CORE:
        lib = C.CDLL(str(root / role / "records.so"))
        results[role] = {"states": grade_states(lib, root/"reference", 1500 if args.original else 12),
                         "calls": grade_calls(lib, 6000 if args.original else 48),
                         "joins": grade_joins(lib, 640 if args.original else 32)}
    if args.out: args.out.write_text(json.dumps(results, indent=2) + "\n")
    for role, result in results.items():
        print(role, sum(r["frames"] for r in result["states"].values()), "scalar frames,",
              result["calls"]["worker_rows"], "linked worker calls,", result["joins"]["pthread_create"], "real launch attempts")


if __name__ == "__main__":
    main()
