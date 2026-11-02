"""Measure the native size of one ordinary generic reached through multiple empty policy types."""
import csv
import argparse
import ctypes
import json
import os
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", required=True, type=Path)
parser.add_argument("--out", required=True, type=Path)
parser.add_argument("--nominal", type=int, choices=(1, 8, 32), nargs="+", default=(1, 8, 32))
parser.add_argument("--unified", action="store_true", help="omit the retired storage import")
parser.add_argument("--issuer-revision", help="revision of an explicitly supplied compiler SDK")
args = parser.parse_args()
core = args.core.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
compiler = core / ".lake/build/bin/nativeC"
env = dict(os.environ, VIVE_STDLIB=str(core / "std"))
word = ctypes.c_uint64
mask = 2**64 - 1


def run(argv):
    return subprocess.check_output(list(map(str, argv)), text=True, env=env)


def program(count, direct):
    records = [f"record Policy{i}" for i in range(1, count + 1)]
    default = """  mul out x 5
  add out out 11
  xor out out 91
  return ok
end"""
    parts = [*records,
             "private proc generic<T> in x:word out?:word ok = out err =\n" + default,
             "private proc explicit in x:word out?:word ok = out err =\n" + default,
             """private proc special in x:word out?:word ok = out err =
  eq x 0 -> refused ready
ready:
  xor out x 17
  return ok
refused:
  return err
end
bind generic<word> special

private proc forward<T> in x:word out?:word ok = out err =
  call generic<T> x out ?
  return ok
end
proc dispatch in tag:word x:word out?:word ok = out err ="""]
    if not args.unified:
        parts.insert(0, "import storage")
    for i in range(count + 1):
        if i:
            parts.append(f"test_{i}:")
        dest = f"test_{i+1}" if i < count else "missing"
        parts.append(f"  eq tag {i} -> arm_{i} {dest}")
    parts.extend(["missing:", "  return err"])
    for i in range(count + 1):
        typ = "word" if i == 0 else f"Policy{i}"
        target = ("special" if i == 0 else "explicit") if direct else f"forward<{typ}>"
        parts.extend([f"arm_{i}:", f"  call {target} x out ?", f"  add out out {i}", "  return ok"])
    parts.append("end")
    return "\n".join(parts) + "\n"


rows = []
checks = []
controls = [(1, "clang-18", "-O3"), (2, "clang-18", "-Oz"), (3, "gcc", "-O3"), (4, "gcc", "-Os")]
for n in args.nominal:
    for mode in ("ordinary", "explicit"):
        stem = f"{mode}-{n}"
        src = out / f"{stem}.vive"
        src.write_text(program(n, mode == "explicit"))
        unit = out / f"{stem}.c"
        unit.write_text(run([compiler, "export", src, "dispatch", "vive_dispatch"]))
        for profile, cc, opt in controls:
            obj = out / f"{stem}-{profile}.o"
            shared = out / f"{stem}-{profile}.so"
            run([cc, opt, "-std=c11", "-fPIC", "-I", core / "runtime", "-c", unit, "-o", obj])
            run([cc, "-shared", obj, "-o", shared])
            run(["strip", "--strip-unneeded", shared])
            sizes = run(["size", "-A", "-d", obj])
            (out / f"{stem}-{profile}.sections").write_text(sizes)
            sections = {line.split()[0]: int(line.split()[1]) for line in sizes.splitlines()
                        if line.lstrip().startswith(".")}
            loadable = sum(v for k, v in sections.items() if k.startswith((".text", ".rodata", ".data", ".bss")))
            lib = ctypes.CDLL(str(shared))
            call = lib.vive_dispatch
            call.restype, call.argtypes = ctypes.c_bool, [word, word, ctypes.POINTER(word)]
            inputs = [(tag, x) for tag in [*range(n+2), mask] for x in [0, 1, 42, mask]]
            for tag, x in inputs:
                value = None if tag > n or (tag == 0 and x == 0) else (
                    x ^ 17 if tag == 0 else ((((x * 5 + 11) & mask) ^ 91) + tag) & mask)
                actual = word(0xfeed)
                assert call(tag, x, ctypes.byref(actual)) == (value is not None)
                assert actual.value == (0xfeed if value is None else value)
                if profile == 1:
                    expected = {"status": "err" if value is None else "ok", "result": value}
                    ref = json.loads(run([compiler, "reference", src, "dispatch", tag, x]))
                    assert ref == expected, (stem, tag, x, ref)
                    checks.append([stem, tag, x, value, ref['status']])
            rows.append([n, mode, cc, opt, len(inputs), unit.stat().st_size, sections.get(".text", 0),
                         loadable, obj.stat().st_size, shared.stat().st_size])
with (out / "measurements.tsv").open("w") as file:
    tsv = csv.writer(file, delimiter="\t", lineterminator="\n")
    tsv.writerow(["nominal_fallbacks", "call", "cc", "level", "histories", "generated_c", "text", "code_and_data",
                  "object_file", "stripped_so"])
    tsv.writerows(rows)
(out / "references.json").write_text(json.dumps(checks) + "\n")
images = []
for n in args.nominal:
    for profile, _, _ in controls:
        libs = [out / f"{mode}-{n}-{profile}.so" for mode in ("ordinary", "explicit")]
        texts = []
        for lib in libs:
            text_file = Path(str(lib) + ".text")
            run(["objcopy", "-O", "binary", "--only-section=.text", lib, text_file])
            texts.append(text_file.read_bytes())
        images.append({"nominal": n, "profile": profile,
                       "stripped_images_equal": libs[0].read_bytes() == libs[1].read_bytes(),
                       "linked_text_equal": texts[0] == texts[1]})
(out / "image-pairs.json").write_text(json.dumps(images, indent=2) + "\n")
revision = args.issuer_revision or run(["git", "-C", core, "rev-parse", "HEAD"]).strip()
(out / "tools.txt").write_text(run(["clang-18", "--version"]) + run(["gcc", "--version"]) +
                              run(["ld", "--version"]) + revision + "\n")
print(f"{len(rows)} products, {sum(r[4] for r in rows)} native calls, {len(checks)} reference inputs")
