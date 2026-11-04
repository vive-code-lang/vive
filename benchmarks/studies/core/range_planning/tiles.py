"""Calibrate scalar transpose schedules with ordinary Core exports and the deployment C compiler."""
import argparse
import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import time

CORE = Path(__file__).resolve().parents[4] / "core"
# The padded FFmpeg shape is reserved for the independent suite comparison.
SHAPES = {"train": [(64, 96, 3), (132, 60, 7), (192, 160, 0), (65, 97, 5), (127, 63, 9),
                    (96, 65, 5), (129, 128, 3), (128, 224, 11), (95, 192, 3),
                    (161, 64, 5), (192, 127, 3), (64, 101, 6), (97, 161, 1)],
          "test": [(93, 137, 5), (320, 48, 12), (111, 77, 19), (105, 128, 6), (160, 109, 5)]}


def source(rows, cols, pad, size):
    layout = f"u{8*size}le" if size > 1 else "u8"
    return f"""proc permute in src:bytes dst:mutbytes ok = err =
  locals r:word c:word a:word b:word t:word v:word
  set r 0
row: lt r {rows} else done
  set c 0
col: lt c {cols} else next
  mul t c {(rows+pad)*size}
  mul a r {size}
  add a a t
  bytes.read v src a {layout} ?
  mul t r {cols*size}
  mul b c {size}
  add b b t
  bytes.write dst b {layout} v ?
  add c c 1
  jump col
next: add r r 1
  jump row
done: return ok
end
"""


def prepare(folder, compiler):
    folder.mkdir(parents=True, exist_ok=True)
    products = []
    for group, shapes in SHAPES.items():
        for rows, cols, pad in shapes:
            for size in (1, 2, 4, 8):
                stem = f"{group}-{rows}-{cols}-{pad}-{size}"
                src = folder / f"{stem}.vive"
                src.write_text(source(rows, cols, pad, size))
                start = len(products)
                for tile in (1, 2, 4, 8, 16, 32):
                    # Ask only for widths the portable geometry offers.
                    lanes, line = 16 // size, 64 // size
                    if tile > lanes and tile not in (line//2, line, 2*line):
                        continue
                    name = f"{stem}-{tile}"
                    profile = folder / "price.tsv"
                    profile.write_text(f"transpose\tpermute\tc\t{size}\t{tile}\t1024\n")
                    env = {**os.environ, "VIVE_LOOP_PROFILE": str(profile)}
                    with (folder / f"{name}.c").open("w") as out:
                        subprocess.run([compiler, "export", src, "permute", "vive_permute"],
                                       env=env, stdout=out, check=True)
                    # A sample is meaningful only if lowering used the requested tile.
                    unit = (folder / f"{name}.c").read_text()
                    if f"aff_row_start + {tile};" not in unit:
                        (folder / f"{name}.c").unlink()
                        continue
                    products.append(name)
                if len(products) - start < 2:
                    raise ValueError(f"fewer than two legal tile treatments for {stem}")
    (folder/"products.json").write_text(json.dumps(products)+"\n")


def load_batch(src, runtime, cc, flags):
    lib = src.with_suffix(".so")
    subprocess.run([cc, "-std=c11", "-O3", *flags, "-fPIC", "-shared", "-I", runtime,
                    src, Path(__file__).with_name("tile_batch.c"), "-o", lib], check=True)
    batch = ct.CDLL(str(lib.resolve())).tile_batch
    batch.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t, ct.c_uint]
    batch.restype = ct.c_uint64
    return batch


def sample_tiles(rows, cols, pad, size, functions, blocks, rng):
    data = rng.randbytes((rows + pad) * cols * size)
    expected = b"".join(data[(c*(rows+pad)+r)*size:(c*(rows+pad)+r+1)*size]
                        for r in range(rows) for c in range(cols))
    # Share each cache placement across treatments, then draw a new pair.
    page = 4096
    buffers = [ct.create_string_buffer(n + 2*page) for n in (len(data), len(expected))]
    bases = [(ct.addressof(buf) + page-1) // page * page for buf in buffers]
    calls = max(8, 2**21 // len(expected))
    checksum = sum(expected[i % len(expected)] for i in range(calls))
    samples = {name: [] for name in functions}
    placements = []
    for _ in range(blocks):
        offsets = [rng.randrange(page), rng.randrange(page)]
        src, dst = (base + offset for base, offset in zip(bases, offsets))
        ct.memmove(src, data, len(data))
        names = list(functions)
        rng.shuffle(names)
        for name in names:
            batch = functions[name]
            ct.memset(dst, 0, len(expected))
            batch(src, len(data), dst, len(expected), 1)
            assert ct.string_at(dst, len(expected)) == expected, (rows, cols, name)
            start = time.perf_counter_ns()
            digest = batch(src, len(data), dst, len(expected), calls)
            elapsed = time.perf_counter_ns() - start
            assert digest == checksum
            samples[name].append(elapsed / (calls * rows * cols))
        placements.append(offsets)
    return dict(rows=rows, cols=cols, pad=pad, element=size, ns_per_point=samples, placements=placements)


def measure(folder, cc, report, flags, blocks, jobs, cpu):
    def compile_one(src):
        group, rows, cols, pad, size, width = src.stem.split("-")
        key = (group, int(rows), int(cols), int(pad), int(size))
        return key, int(width), load_batch(src, CORE / "runtime", cc, flags)

    objects = {}
    products = json.loads((folder / "products.json").read_text())
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for key, width, batch in pool.map(compile_one, (folder/(n+".c") for n in products)):
            objects.setdefault(key, {})[width] = batch
    if cpu is not None:
        os.sched_setaffinity(0, {cpu})
    rng = random.Random(719)
    results = []
    for (group, *shape), functions in objects.items():
        results.append(dict(group=group, **sample_tiles(*shape, functions, blocks, rng)))
    report.write_text(json.dumps(results, separators=(",",":"))+"\n")
    for (size, width, edge), price in sorted(prices(results).items()):
        print(f"transpose\t*\tc\t{size}\t{width}\t{edge}\t{price}")


EDGES = ("full", "row", "column", "both")


def prices(results):
    """Minimize the worst observed slowdown within each lowering class."""
    rates = {}
    for row in results:
        if row["group"] != "train":
            continue
        medians = {int(w): statistics.median(samples) for w, samples in row["ns_per_point"].items()}
        fastest = min(medians.values())
        for width, ns in medians.items():
            edge = EDGES[int(row["rows"] % width != 0) + 2 * int(row["cols"] % width != 0)]
            key = row["element"], width, edge
            rates[key] = max(rates.get(key, 0), round(1024 * ns / fastest))
    return rates


def table(arm, x86):
    rates = [prices(json.loads(path.read_text())) for path in (arm, x86)]
    entries = sorted({(size, width) for size, width, _ in rates[0]})
    lines = []
    for size, width in entries:
        pairs = [tuple(r[size, width, edge] for r in rates) for edge in EDGES]
        values = ", ".join(f"({a},{x})" for a, x in pairs)
        lines.append(f"({size}, {width}, [{values}])")
    return ",\n   ".join(lines)


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action",choices=("prepare","measure","table"))
    cli.add_argument("directory",type=Path,help="working directory, or Arm results JSON for table")
    cli.add_argument("--x86",type=Path,help="x86 results JSON for table")
    cli.add_argument("--compiler",type=Path,default=CORE/".lake/build/bin/nativeC")
    cli.add_argument("--cc",default="clang")
    cli.add_argument("--flag",action="append",default=[])
    cli.add_argument("--blocks",type=int,default=11)
    cli.add_argument("--report",type=Path,default=Path("tiles.json"))
    cli.add_argument("--jobs",type=int,default=4)
    cli.add_argument("--cpu",type=int,help="Linux timing affinity after the parallel build")
    a=cli.parse_args()
    if a.action=="table":
        print(table(a.directory, a.x86))
    elif a.action=="prepare": prepare(a.directory,a.compiler)
    else: measure(a.directory,a.cc,a.report,a.flag,a.blocks,a.jobs,a.cpu)
