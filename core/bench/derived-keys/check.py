"""Check derived keys through public reference/native tools; optionally compare a baseline."""

import argparse
from functools import reduce
import json
from operator import xor
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = (1 << 64) - 1


def digest(words):
    value = 14695981039346656037
    for word in words:
        value = ((value ^ word) * 1099511628211) & MASK
    value = ((value ^ (value >> 30)) * 13787848793156543929) & MASK
    value = ((value ^ (value >> 27)) * 10723151780598845931) & MASK
    return value ^ (value >> 31)


# procedure, arguments, independent result, physical allocations, null frees
CASES = [
    ("empty_record", (), 0xF52A15E9A9B5E89B, 0, 0),
    ("signed_view", (), digest([-(1 << 31)]), 0, 0),
    ("triple", (), 0x31FC6BC997EBBCCE, 0, 0),
    *(("word_alias", (word,), digest([word]), 0, 0) for word in (0, 1, MASK)),
    ("repeated_word_hash", (3500,), reduce(xor, (digest([i]) for i in range(3500)), 0), 0, 0),
    *(("packet_hash", (tag,), digest([2, 5, 8, tag]), 1, 0) for tag in (0, 13, MASK)),
    ("same_words", (MASK, MASK), 1, 0, 0),
    ("same_words", (MASK, MASK >> 1), 0, 0, 0),
    ("packet_equal", (8, 13), 1088, 2, 0),
    ("packet_equal", (9, 13), 89, 2, 0),
    ("packet_equal", (8, 14), 88, 2, 0),
    *(("self_equal", (word,), word, 1, 0) for word in (0, 8, MASK)),
    *(("word_order", (a, b), 1 + (a > b) - (a < b) + 1, 0, 0)
      for a, b in [(0, MASK), (MASK, 0), (MASK, MASK)]),
    *(("packet_order", (word, tag), (1 + ((8, 13) > (word, tag)) - ((8, 13) < (word, tag))) * 100 + 8 + word, 2, 0)
      for word, tag in [(7, 99), (9, 0), (8, 13), (8, 14)]),
    ("owner_prefix", (0,), 2, 2, 0),
    ("pending_order", (MASK, 0), 19, 0, 0),
    ("phantom", (), digest([17]), 0, 0),
    ("empty_owners", (0,), (digest([0]) * 2 + 1) & MASK, 0, 2),
    ("empty_owners", (1,), (digest([0]) + digest([1, 0])) & MASK, 1, 1),
]


def run(*args):
    result = subprocess.run([str(arg) for arg in args], cwd=CORE, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f"{args}\n{result.stdout}{result.stderr}")
    return result.stdout


def driver(generated, argc):
    arguments = ", ".join(f"strtoull(argv[{i + 1}], NULL, 10)" for i in range(argc))
    call = (arguments + ", " if arguments else "") + "&result"
    return f'''#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static void *live[8];
static size_t allocations, frees, null_frees;
static void *track(void *p) {{ assert(p && allocations < 8); live[allocations++] = p; return p; }}
static void *alloc(size_t n) {{ return track(malloc(n)); }}
static void *zero(size_t n, size_t width) {{ return track(calloc(n, width)); }}
static void release(void *p) {{
  if (!p) {{ ++null_frees; return; }}
  size_t i = 0;
  while (i < allocations && live[i] != p) ++i;
  assert(i < allocations);
  live[i] = NULL; ++frees; free(p);
}}
#define VV_MALLOC alloc
#define VV_CALLOC zero
#define VV_FREE release
#include "{generated.name}"
int main(int argc, char **argv) {{
  assert(argc == {argc + 1});
  uint64_t result = 0;
  assert(vive_probe({call}));
  assert(allocations == frees);
  printf("%" PRIu64 " %zu %zu\\n", result, allocations, null_frees);
}}
'''


def check(bin_dir, runtime, source, sanitize):
    run(bin_dir / "vive", "check", source)
    with tempfile.TemporaryDirectory(prefix="vive-derived-keys-") as temp:
        temp = Path(temp)
        binaries = {}
        for name, inputs, expected, allocations, null_frees in CASES:
            limits = ("--fuel", 500_000) if name == "repeated_word_hash" else ()
            reference = json.loads(run(bin_dir / "vive", "run", source, name, *inputs, *limits))
            assert reference == {"status": "ok", "result": expected}, (name, inputs, reference)
            if name not in binaries:
                generated = temp / f"{name}.c"
                generated.write_text(run(bin_dir / "nativeC", "export", source, name, "vive_probe"))
                main = temp / f"{name}_main.c"
                main.write_text(driver(generated, len(inputs)))
                binary = temp / name
                flags = ["-std=c11", "-O2", "-I", runtime]
                if sanitize:
                    flags += ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
                run(os.environ.get("CC", "clang"), *flags, main, "-o", binary)
                binaries[name] = binary
            actual = tuple(map(int, run(binaries[name], *inputs).split()))
            assert actual == (expected, allocations, null_frees), (name, inputs, actual)
    print(f"{bin_dir}: {len(CASES)} reference/native key cases passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--runtime-dir", type=Path)
    parser.add_argument("--baseline-bin-dir", type=Path)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    binary = args.bin_dir.resolve()
    runtime = args.runtime_dir.resolve() if args.runtime_dir else binary.parents[2] / "runtime"
    check(binary, runtime, HERE / 'keys.vive', args.sanitize)
    if args.baseline_bin_dir:
        baseline = args.baseline_bin_dir.resolve()
        core = baseline.parents[2]
        check(baseline, core / "runtime", core / "bench/derived-keys/keys.vive", args.sanitize)


if __name__ == "__main__":
    main()
