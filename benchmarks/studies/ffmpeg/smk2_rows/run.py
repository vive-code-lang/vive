"""Replay the measured Smacker row offsets and their full-width boundary cases."""
import argparse
import ctypes
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, build_issuer, prepare_core

INPUT = json.loads((HERE / "inputs.json").read_bytes())
OLD = json.loads((HERE / "original.json").read_bytes())
STRIDE = "0f9425dfa4e6fbedddcb8b187cd37babd28ad976"
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
MASK = (1 << 64) - 1
SENTINEL = 0x1122334455667788
FIELDS = ("origin", "capacity", "pitch", "y", "x", "width")


def frame(row, form):
    fields = FIELDS if form == "generic" else FIELDS[:-1]
    return [row[key] & MASK for key in fields]


def answer(row, form):
    origin, capacity, pitch, y, x, width = (row[k] for k in FIELDS)
    if form != "generic":
        if not 0 <= y < 1 << 31 or not 0 <= x < 1 << 31 or not -(1 << 31) <= pitch < 1 << 31:
            return None
        width = 4
    offset = origin + pitch * y + x
    return offset if origin <= capacity and offset >= 0 and offset + width <= capacity else None


def cases(form):
    visits = INPUT["visits"]
    return INPUT["boundaries"] + visits + [INPUT["invalid_origin"]] if form == "generic" else visits


def check_native(library, entry, form):
    word = ctypes.c_uint64
    function = getattr(ctypes.CDLL(str(library)), entry)
    function.argtypes = [word] * (6 if form == "generic" else 5) + [ctypes.POINTER(word)]
    function.restype = ctypes.c_bool
    answers = []
    for row in cases(form):
        expected = answer(row, form)
        if expected != row["expected_offset"]:
            raise RuntimeError(("captured mathematical witness", row))
        out = word(SENTINEL)
        ok = function(*frame(row, form), ctypes.byref(out))
        if ok != (expected is not None) or out.value != (SENTINEL if expected is None else expected):
            raise RuntimeError((entry, row, ok, out.value))
        answers.append([bool(ok), out.value])
    return answers


def profile_source(entry, form):
    rows = [frame(row, form) for row in INPUT["visits"]]
    arity = len(rows[0])
    table = ",\n".join("{" + ", ".join(f"UINT64_C({x})" for x in row) + "}" for row in rows)
    source = (HERE / "profile.c.in").read_text().replace("vive_row_offset", entry)
    return (source.replace("ARITY", str(arity)).replace("INITIALIZERS", table)
            .replace("PARAMETERS", ", ".join(["uint64_t"] * arity))
            .replace("ARGUMENTS", ", ".join(f"rows[i][{j}]" for j in range(arity)))
            .replace("EXPECTED", str(128 * sum(answer(r, form) + 1 for r in INPUT["visits"]))))


def trace(text, entry):
    lines = text.splitlines()
    names = {}
    for line in lines:
        match = re.match(r"c?fn=(\(\d+\)) (.+)$", line)
        if match:
            names[match[1]] = match[2]
    owner = called = ""
    calls = body = 0
    call_cost = False
    for line in lines:
        if line.startswith(("fn=", "cfn=")):
            key = line.partition("=")[2].partition(" ")[0]
            if line.startswith("fn="):
                owner = names.get(key, key)
            else:
                called = names.get(key, key)
        elif line.startswith("calls="):
            call_cost = True
            if called == entry:
                calls += int(line.partition("=")[2].split()[0])
        elif line[:1] in ("0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "+", "-", "*"):
            if owner == entry and not call_cost:
                body += int(line.split()[-1])
            call_cost = False
    pid = int(next(line.split()[1] for line in lines if line.startswith("pid: ")))
    total = int(next(line.split()[1] for line in lines if line.startswith("totals: ")))
    if calls != 6656 or not body or "events: Ir" not in lines:
        raise RuntimeError((entry, calls, body, total))
    return dict(pid=pid, calls=calls, body_Ir=body, driver_inclusive_Ir=total)


def sources(args, role):
    tree = args.cache / "smk2-row-offsets/sources" / role
    stride = tree / "core/std/strided_range.vive"
    if not stride.is_file():
        tree.mkdir(parents=True, exist_ok=True)
        archive(args.repo, STRIDE, ["core/std/strided_range.vive"], tree)
        if role == "after":
            stride.write_bytes(stride.read_bytes().replace(b"import storage\n", b""))
    fixed = tree / "ports/ffmpeg/smacker/full/full.vive"
    fixed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "fixed-full.vive", fixed)
    old = tree / "old-full.vive"
    shutil.copyfile(HERE / "old-full.vive", old)
    return {"old": old, "fixed": fixed, "generic": stride}


def core(args, role, build):
    if role in args.cores:
        return args.cores[role]
    pin = FROZEN.get(role, OLD["issuer"])
    base = args.cache / "compilers"
    return build_issuer(args.repo, base, pin, args.lake) if build else prepare_core(args.repo, base, pin)


def product(args, role, form, tool, entry):
    out = args.cache / "smk2-row-offsets/products" / (role + "-" + form + "-" + Path(tool).name)
    out.mkdir(parents=True, exist_ok=True)
    obj, so, exe = out / "row.o", out / "row.so", out / "probe"
    if exe.is_file() and so.is_file() and args.profile in ("quick", "original"):
        return obj, so, exe
    driver = out / "profile.c"
    driver.write_text(profile_source(entry, form))
    if role == "cpp":
        command = [args.cxx, "-std=c++20", "-O2", "-fPIC", "-c", HERE / "row.cpp", "-o", obj]
    elif role == "rust":
        command = [args.rustc, "--edition=2021", "--crate-type=lib", "--emit=obj", "-Copt-level=2",
                   "-Crelocation-model=pic", "-Cpanic=abort", HERE / "row.rs", "-o", obj]
    else:
        reissue = args.profile == "reissue" or role in FROZEN
        compiler = core(args, role if role in FROZEN else "original", reissue)
        unit = out / "row.c"
        if reissue:
            source = sources(args, role)[role if role == "old" else form]
            unit.write_bytes(subprocess.check_output([compiler / ".lake/build/bin/nativeC", "export", source,
                                                       entry.removeprefix("vive_"), entry]))
            if role in OLD["roles"] and unit.read_bytes() != (HERE / "original" / (role + ".c")).read_bytes():
                raise RuntimeError(("changed original emission", role))
        else:
            shutil.copyfile(HERE / "original" / (role + ".c"), unit)
        command = [tool, "-std=c11", "-O2", "-I", compiler / "runtime", "-fPIC", "-c", unit, "-o", obj]
    commands = [command, [tool, "-shared", obj, "-o", so], [tool, "-std=c11", "-O2", driver, obj, "-o", exe]]
    for command in commands:
        subprocess.run(command, check=True)
    (out / "commands.json").write_text(json.dumps([[str(v) for v in c] for c in commands], indent=2) + "\n")
    return obj, so, exe


def reference(args, role, form, entry, out):
    compiler = core(args, "original", True)
    source = sources(args, role)[role if role == "old" else form]
    rows = cases(form)
    tape = out / (role + "-reference-inputs.tsv")
    tape.write_text("".join("\t".join([entry, *map(str, frame(row, form))]) + "\n" for row in rows))
    env = os.environ | {"LEAN_PATH": str(compiler / ".lake/build/lib/lean")}
    data = subprocess.check_output([args.lean, "--run", HERE / "Reference.lean", source, tape], env=env)
    (out / (role + "-reference.tsv")).write_bytes(data)
    fuel = []
    for row, line in zip(rows, data.decode().splitlines(), strict=True):
        name, words, steps, ok, *values = line.split("\t")
        expected = answer(row, form)
        actual = int(values[0].split("=")[1]) if values else None
        if (name != entry or words != ",".join(map(str, frame(row, form)))
                or (ok == "true", actual) != (expected is not None, expected)):
            raise RuntimeError((role, row, line))
        fuel.append(int(steps))
    if fuel != OLD["roles"][role]["reference_fuel"]:
        raise RuntimeError(("changed minimum reference fuel", role))
    return fuel


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--profile", choices=("quick", "original", "reissue", "recorded", "controls"), default="quick")
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--gcc", default="gcc-13")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--lake", default="lake")
    p.add_argument("--lean", default="lean")
    p.add_argument("--core", action="append", default=[], metavar="ROLE=DIR")
    args = p.parse_args()
    args.cache = args.cache.resolve()
    args.cores = {k: Path(v).resolve() for k, v in (s.split("=", 1) for s in args.core)}
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix="vive-smk2-offsets-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.cpu is not None and args.profile != "recorded":
        os.sched_setaffinity(0, {args.cpu})
    runs = []
    fuel = {}
    saved = (json.loads(gzip.decompress((HERE / "original-frames.json.gz").read_bytes()))
             if args.profile == "recorded" else {})
    if args.profile == "controls":
        actors = [(role, form, args.cc) for form in ("fixed", "generic") for role in ("before", "after", "cpp", "rust")]
    else:
        cc = [args.cc] if args.profile == "quick" else [args.gcc, args.cc]
        actors = [(role, "generic" if role == "generic" else "fixed", tool) for role in OLD["roles"] for tool in cc]
    for role, form, tool in actors:
        entry = "vive_" + OLD["roles"][form]["entry"]
        compiler = Path(tool).name
        if args.profile == "recorded":
            with tarfile.open(HERE / "original-profiles.tar.gz") as packet:
                score = trace(packet.extractfile(role + "/" + compiler + ".callgrind").read().decode(), entry)
            expected = OLD["roles"][role]["compilers"][compiler]
            if any(score[k] != expected[k] for k in ("calls", "body_Ir", "driver_inclusive_Ir")):
                raise RuntimeError((role, compiler, score, expected))
            answers = saved[role]["native"][compiler]
            fuel[role] = []
            for row, native, ref in zip(cases(form), answers, saved[role]["reference"], strict=True):
                value = answer(row, form)
                if (native != [value is not None, SENTINEL if value is None else value]
                        or (ref[1] == "true", ref[2]) != (value is not None, value)):
                    raise RuntimeError((role, compiler, row, native, ref))
                fuel[role].append(ref[0])
            runs.append(dict(role=role, form=form, compiler=compiler, outcomes=answers, **score))
            continue
        obj, library, exe = product(args, role, form, tool, entry)
        checked = check_native(library, entry, form)
        raw = out / (role + "-" + form + "-" + compiler + ".callgrind")
        argv = ["valgrind", "-q", "--tool=callgrind", "--collect-atstart=no", "--toggle-collect=probe_offsets",
                "--callgrind-out-file=" + str(raw), str(exe)]
        child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        stdout, stderr = child.communicate()
        score = trace(raw.read_text(), entry)
        if child.returncode or int(stdout) != OLD["checksum"] or child.pid != score["pid"]:
            raise RuntimeError((role, compiler, stdout, stderr))
        symbol = next(l.split() for l in subprocess.check_output(["nm", "-S", obj], text=True).splitlines()
                      if l.split()[-1] == entry)
        asm = subprocess.check_output(["objdump", "-d", "--disassemble=" + entry, obj], text=True)
        (out / (role + "-" + form + "-" + compiler + ".asm")).write_text(asm)
        runs.append(dict(role=role, form=form, compiler=compiler, argv=argv, checksum=int(stdout),
                         symbol_size=int(symbol[1], 16), divides=len(re.findall(r"\b(?:i?div)[bwlq]?\s", asm)),
                         outcomes=checked, **score))
        if args.profile == "reissue" and role not in fuel:
            fuel[role] = reference(args, role, form, entry.removeprefix("vive_"), out)
    result = dict(profile=args.profile, visits=52, repeats=128, generic_frames=75, runs=runs, reference_fuel=fuel)
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
