"""Time nativeC parsing, checking and C emission on growing inputs."""

import argparse
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time


CORE = Path(__file__).resolve().parents[3]
INDEPENDENT = ("unrelated", "displaced", "scaled", "excluded")
GENERATED = ("straight", "same", "join", "unknown", "distinct-join", *INDEPENDENT, "local-rows", "imported-rows", "update-fields")
ORDINARY = {
    "walk": [CORE / "bench/ordinary/walk.vive"],
    "tree": [CORE / "bench/native/tree.vive"],
    "vector": [CORE / "bench/collections/vector.vive"],
    "prefix": ["export", CORE / "bench/optimizer/workloads/prefix.vive", "prefix_digest", "vive_prefix"],
}


def catalog(kind, n, work):
    """Resolve N named values into a table with one runtime lookup."""
    rows = "pub codes Kind\n" + "".join(f"  K{i}={i + 1}\n" for i in range(n))
    rows += "pub codes Steps\n  columns value:u32<Kind>\n"
    rows += "".join(f"  Step{i} K{i}\n" for i in range(n))
    if kind == "imported-rows":
        (work / "ops.vive").write_text(rows)
        rows = 'import "ops.vive" (Steps)\n'
    source = work / "weights.vive"
    source.write_text(rows + """pub static codes Weights
  columns weight:u32
  static for (member,wire) in Steps
    member wire
pub fn read_weight(index:word) -> result:word => Weights::weight[index]?
""")
    return ["export", source, "read_weight", "vive_weight"]


def unrelated(kind, n, work):
    """No earlier read can prove the next independent two-byte access."""
    keys = [f"i{i}" for i in range(n)]
    inputs = ["base", *keys] if kind == "scaled" else keys
    lines = [f"pub fn read data:bytes {' '.join(inputs)}:word -> value:word"]
    lines.append("  acc := data.len" if kind == "excluded" else "  acc := 0")
    for key in keys:
        if kind == "excluded":
            lines.append(f"  guard {key} != 7")
        offset = f"{key} +% 2" if kind == "displaced" else key
        if kind == "scaled":
            offset = f"(base +% {key}) *% 2"
        lines.append(f"  acc ^= data.u16le[@{offset}]")
    lines.append("  return acc")
    source = work / "reads.vive"
    source.write_text("\n".join(lines) + "\n")
    return ["export", source, "read", "vive_read"]


def update_fields(n, work):
    """Check selected fields, compare two views and then write the new values."""
    order = list(range(n))
    random.Random(37).shuffle(order)
    formats = ("u16be", "u24le", "u32le", "u48be", "u64le")
    rows = ", ".join(f"{formats[i % len(formats)]} {i * 8}" for i in order)
    source = work / "update.vive"
    source.write_text(f"""pub fn update(edit dst:mutbytes, src:bytes, ceiling:word):word
  static for layout pos in [{rows}]
    guard src.{{layout}}[@pos] <= ceiling
  changes := 0
  static for layout pos in [{rows}]
    changes |= src.{{layout}}[@pos] ^ dst.{{layout}}[@pos]
  static for layout pos in [{rows}]
    dst.{{layout}}[@pos] = src.{{layout}}[@pos]
  return changes
""")
    return ["export", source, "update", "vive_update"]


def loop_maps(n, work):
    """Adjacent in-place loops share the same count and have separate joins."""
    source = work / "maps.vive"
    source.write_text("pub fn sweep(edit data:mutbytes, count key:word)\n  let pos value:word\n" + n * """\
  for i in ..count
    pos = 4 *% i
    value = data.u32le[@pos]
    if value < key
      value ^= key
    else
      value &= 31
    data.u32le[@pos] = value
""")
    return ["export", source, "sweep", "vive_sweep"]


def ordered_fields(n, work):
    """Write N successive fields per lap through one advancing cursor."""
    stores = "".join(f"  add pos cursor {i}\n  bytes.store dst pos {i % 256} ?\n" for i in range(n))
    source = work / "fields.vive"
    source.write_text(f"""pub proc store_fields in dst:mutbytes count:word ok = err =
  locals i:word cursor:word pos:word
  set i 0
  set cursor 0
head: lt i count else done
{stores}  add cursor cursor {n}
  add i i 1
  jump head
done: return ok
end
""")
    return ["export", source, "store_fields", "vive_store_fields"]


def borrowed_rows(n, work):
    """Keep N byte views live while a generic worker selects one palette entry."""
    source = work / "image.vive"
    source.write_text(f"""pub mobile record Image data:slots<buffer<u8>>

fn sample<T> image:&Image keys:u32[{n}] width x y:word colors:T[] -> color:T
  rows:bytes[] := [static for i in ..{n} => image.data[keys[i]][..width]]
  row := rows[y]
  index := row[x]
  color = colors[index]

pub fn lookup image:&Image keys:u32[{n}] width x y:word colors:u32[] -> color:u32
  return sample<u32>(..)?
""")
    return ["export", source, "lookup", "vive_pixel"]


OPTIONAL = {
    "loop-maps": loop_maps,
    "ordered-fields": ordered_fields,
    "borrowed-rows": borrowed_rows,
}


def generate(kind, n, work):
    if kind in OPTIONAL:
        return OPTIONAL[kind](n, work)
    if kind == "update-fields":
        return update_fields(n, work)
    if kind in INDEPENDENT:
        return unrelated(kind, n, work)
    if kind in ("local-rows", "imported-rows"):
        return catalog(kind, n, work)
    exported = kind in ("unknown", "distinct-join")
    if exported:
        lines = ["pub proc sweep in slab:owner result ok slab:owner result:word err slab:owner result:word"]
    else:
        lines = ["pub proc main in slab result ok result:word err -", f"  owner.new slab {n + 1} else failed"]
    lines.append("  set result 0")
    indices = [0] * n if kind == "same" else range(n)
    lines.extend(f"  owner.store slab {i} {i + 1} else discard" for i in indices)

    if kind in ("join", "distinct-join"):
        for i in range(n - 1):
            lines.extend([f"  branch arm{i} tail{i}", f"tail{i}:"])
        lines.append(f"  jump arm{n - 1}")
        for i in range(n):
            lines.append(f"arm{i}:")
            if kind == "distinct-join":
                lines.append(f"  owner.store slab {n + i} {i} else discard")
            lines.extend([f"  add result result {i}", "  jump joined"])
        lines.append("joined:")

    lines.append("  owner.load result slab 0 else discard")
    if not exported:
        lines.append("  release slab")
    lines.extend(["  return ok", "discard:"])
    if not exported:
        lines.extend(["  cleanup", "failed:"])
    lines.extend(["  return err", "end"])
    source = work / f"{kind}-{n}.vive"
    source.write_text("\n".join(lines) + "\n")
    return ["export", source, "sweep", "vive_sweep"] if exported else [source]


def measure(cmd, output=subprocess.DEVNULL):
    start = time.perf_counter()
    with subprocess.Popen(cmd, stdout=output) as process:
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        wall = time.perf_counter() - start
    return [process.returncode, round(1000 * wall, 3),
            round(1000 * (usage.ru_utime + usage.ru_stime), 3), usage.ru_maxrss / 1024]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", action="append", type=Path, help="nativeC binary; repeat to compare")
    parser.add_argument("--cases", nargs="+", choices=[*GENERATED, *OPTIONAL, *ORDINARY], default=[*GENERATED, *ORDINARY])
    parser.add_argument("--sizes", nargs="+", type=int)
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--cpu", type=int, help="pin all compiler runs to this logical CPU")
    parser.add_argument("--timeout", type=int, default=30, help="seconds per compiler invocation")
    args = parser.parse_args()
    if any(n < 1 for n in (args.sizes or [])) or args.samples < 1:
        parser.error("sizes and samples must be positive")
    compilers = [p.resolve() for p in (args.compiler or [CORE / ".lake/build/bin/nativeC"])]
    rng = random.Random(719)
    csvout = csv.writer(sys.stdout)
    capture = "borrowed-rows" in args.cases
    fields = ["case", "size", "compiler", "sample", "exit", "wall_ms", "cpu_ms", "peak_mib"]
    csvout.writerow(fields + (["c_bytes"] if capture else []))
    failed = False
    with tempfile.TemporaryDirectory(prefix="vive-scaling-") as tmp:
        work = Path(tmp)
        for kind in args.cases:
            sizes = args.sizes or ([4, 8, 16] if kind == "borrowed-rows" else [128, 256, 512, 1024])
            for n in ([1] if kind in ORDINARY else sizes):
                cli = ORDINARY[kind] if kind in ORDINARY else generate(kind, n, work)
                for sample in range(args.samples):
                    order = compilers.copy()
                    rng.shuffle(order)
                    for binary in order:
                        cmd = ["timeout", "--kill-after=2", str(args.timeout)]
                        if args.cpu is not None:
                            cmd.extend(["taskset", "-c", str(args.cpu)])
                        with open(work / "out.c" if capture else os.devnull, "wb") as stream:
                            row = measure([*cmd, binary, *cli], stream)
                            if capture:
                                row.append(stream.tell() if row[0] == 0 else "")
                        csvout.writerow([kind, n, binary, sample, *row])
                        sys.stdout.flush()
                        failed |= row[0] != 0
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
