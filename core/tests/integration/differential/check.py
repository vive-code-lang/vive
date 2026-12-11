"""Fuzz checked word/byte programs against Reference, native C and a foreign provider."""
import argparse
import json
import operator
import os
from pathlib import Path
import random
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import positional_calls

NATIVE = CORE / ".lake/build/bin/nativeC"
WORD = (1 << 64) - 1
EDGES = [0, 1, 13, 31, 32, 63, 64, 65, 255, 256, 1 << 32, 1 << 63, WORD - 1, WORD]
OPS = {
    "+": operator.add, "-": operator.sub, "*": operator.mul,
    "/": operator.floordiv, "%": operator.mod,
    "&": operator.and_, "|": operator.or_, "^": operator.xor,
    "<<": operator.lshift, ">>": operator.rshift,
}
WRAP = ["+%", "-%", "*%", "<<%", ">>%"]


def arithmetic(op, lhs, rhs):
    wrapping = op in WRAP
    base = op[:-1] if wrapping else op
    if base in ("<<", ">>"):
        if wrapping:
            rhs &= 63
        elif rhs >= 64:
            return None
    if base in ("/", "%") and rhs == 0:
        return None
    value = OPS[base](lhs, rhs)
    if wrapping:
        return value & WORD
    return value if 0 <= value <= WORD else None


def body(rng, program):
    def arm():
        return [(rng.choice([*OPS, *WRAP]), rng.choice(["seed", "i", "byte", "state", *EDGES, rng.getrandbits(64)]))
                for _ in range(rng.randint(1, 5))]
    # The first program reaches a known refusal after a visible write.
    if program == 0:
        return [("^", 0)], [("+%", 0)]
    if program == 1:
        return [("<<%", "seed"), ("|", "byte")], [("*%", "byte"), ("+", "i")]
    return arm(), arm()


def source(arms, window):
    def render(ops):
        return "\n".join(f"      tmp = tmp {op} {arg};" for op, arg in ops)
    actuals = "data[i,width], bias" if window else "data, i"
    return f'''frame module experiment;
import "put.vive";
proc transform(data:mutbytes, val steps:word, val seed:word, output?:word) ok(=,output) err(=) {{
  let i:word, state:word, byte:word, tmp:word, next:word, width:word, bias:word;
  i = 0;
  state = seed;
  width = ((seed >> 1) & 3) +% 1;
  bias = seed & 1;
  while i < steps {{
    bytes.load(byte, data, i) ?;
    tmp = state ^ byte;
    if tmp < seed {{
{render(arms[0])}
    }} else {{
{render(arms[1])}
    }}
    invoke put({actuals}, tmp, next) ?;
    state = next;
    drop(next);
    i = i +% 1;
  }}
  return ok(output = state);
}}
'''


def model(arms, window, data, steps, seed):
    data = list(data)
    state = seed
    refused = dict(status="err", result=None, mutableBytes=[data])
    for i in range(steps):
        start, size, index = (i, 1 + ((seed >> 1) & 3), seed & 1) if window else (0, len(data), i)
        if i >= len(data) or start + size > len(data) or index >= size:
            break
        byte = data[i]
        env = dict(seed=seed, i=i, byte=byte, state=state)
        word = state ^ byte
        for op, arg in arms[0] if word < seed else arms[1]:
            word = arithmetic(op, word, env.get(arg, arg))
            if word is None:
                return refused
        data[start + index] = word & 255
        if word & 15 == 13:
            break
        state = (word + index) & WORD
    else:
        return dict(status="ok", result=state, mutableBytes=[data])
    return refused


def inputs(rng, count):
    yield b"", 0, WORD
    yield b"", 1, 0
    yield b"\x08", 1, 5
    yield b"\x01\x0c", 2, 0
    for seed in EDGES:
        yield bytes(range(8)), 8, seed
    for _ in range(count):
        length = rng.choice([0, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, rng.randrange(256)])
        steps = rng.choice([0, 1, length, length + 1, WORD, rng.randrange(length + 1)])
        yield rng.randbytes(length), steps, rng.choice([rng.getrandbits(64), *EDGES])


def generate(folder, number, args):
    rng = random.Random(f"{args.seed}/{number}")
    arms = body(rng, number)
    window = bool(number % 2)
    (folder / "run.vive").write_text(source(arms, window))
    shutil.copy(HERE / "put.vive", folder)
    cases = [dict(inputs=["hex:" + data.hex(), str(steps), str(seed)],
                  expected=model(arms, window, data, steps, seed))
             for data, steps, seed in inputs(rng, args.cases)]
    (folder / "cases.json").write_text(json.dumps(cases))


def native_row(line):
    ok, result, data = line.split(" ")
    if ok == "0" and int(result) != WORD:
        return dict(status="clobbered", outputs=[int(result)])
    return dict(status="ok" if ok == "1" else "err", result=int(result) if ok == "1" else None,
                mutableBytes=[list(bytes.fromhex(data))])


def run(folder, command, data=b""):
    line = shlex.join(map(str, command))
    with (folder / "commands.txt").open("a") as log:
        print(line, file=log)
    proc = subprocess.run(command, cwd=CORE, input=data, capture_output=True)
    if proc.returncode:
        (folder / "stdout").write_bytes(proc.stdout)
        (folder / "stderr").write_bytes(proc.stderr)
        raise RuntimeError(f"{line} exited {proc.returncode}\n{proc.stderr.decode(errors='replace')}")
    return proc.stdout.decode().splitlines()


def compare(folder, args):
    path = folder / "run.vive"
    cases = json.loads((folder / "cases.json").read_text())

    def check(stage, rows):
        for i, (case, observed) in enumerate(zip(cases, rows, strict=True)):
            if observed != case["expected"]:
                failure = dict(stage=stage, case=i, **case, observed=observed)
                (folder / "failure.json").write_text(json.dumps(failure, indent=2))
                raise AssertionError(json.dumps(failure))

    command, data = positional_calls(path, (("transform", case["inputs"]) for case in cases))
    reference = run(folder, command, data)
    check("reference", map(json.loads, reference))

    payload = bytearray()
    for case in cases:
        region, steps, seed = case["inputs"]
        data = bytes.fromhex(region.removeprefix("hex:"))
        payload.extend(struct.pack("=QQQ", len(data), int(steps), int(seed)))
        payload.extend(data)
    instrumentation = ["-g", "-fno-omit-frame-pointer", "-fsanitize=" + args.sanitize,
                       "-fno-sanitize-recover=all"] if args.sanitize else []
    flags = ["--debug-info"] if args.sanitize else []
    # Only the repository's noescape declaration receives a foreign grant.
    ffi = ["--use-module", folder / "put.vive", HERE / "foreign.vive",
           "--trust-foreign-module", HERE / "foreign.vive"]
    for stage, providers in [("native", []), ("foreign", ffi)]:
        out = folder / stage
        out.mkdir()
        run(folder, [NATIVE, "export-many", "--interface", out / "interface.json",
                     path, out, "transform", "vive_run", *flags, *providers])
        exe = out / "test"
        run(folder, [args.cc, "-std=c11", "-O3", *instrumentation, "-I", CORE / "runtime", "-I", out,
                     out / "vive_run.c", HERE / "driver.c", "-o", exe])
        check(stage, map(native_row, run(folder, [exe], payload)))
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--programs", type=int, default=4)
    parser.add_argument("--cases", type=int, default=64, help="random inputs per program in addition to fixed edges")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--sanitize", metavar="NAMES", help="instrument native and foreign runs, e.g. address,undefined")
    parser.add_argument("--replay", type=Path, help="recheck a saved program and its independent expectations")
    args = parser.parse_args()
    total = 0
    programs = 1 if args.replay else args.programs
    for number in range(programs):
        folder = Path(tempfile.mkdtemp(prefix="vive-differential-")).resolve()
        try:
            if args.replay:
                for f in ("run.vive", "put.vive", "cases.json"):
                    shutil.copy(args.replay / f, folder)
            else:
                generate(folder, number, args)
            total += compare(folder, args)
        except Exception:
            print(f"Failed program {number}. Source, inputs and commands retained in {folder}", flush=True)
            raise
        shutil.rmtree(folder)
    print(f"{programs} programs, {total} inputs, {total} Reference + {total} optimized + {total} foreign observations")


if __name__ == "__main__":
    main()
