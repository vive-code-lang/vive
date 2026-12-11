"""Check actual slice operations against Rust's slice implementations and the Core interpreter."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
src = here / "words.vive"
bins = issuer / ".lake/build/bin"

def run(argv, tape=None):
    proc = subprocess.run(argv, input=tape, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str, argv)), proc.returncode, proc.stderr[-1800:]))
    return proc.stdout

def encode(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)

rust = run([os.environ["RUSTC"], "--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
checked = run([bins/"vive", "check", src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC", "export", src, "word_trace", "vive_words"]))
run([os.environ["RUSTC"], "--edition=2021", "-O", here/"stock.rs", "-o", out/"stock"])
for name, flags in (("release", ["-O3"]), ("sanitized", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
    run([os.environ["CC"], *flags, "-std=c11", "-I", issuer/"runtime", "-I", out, here/"native.c", "-o", out/name])

def native(name, cases):
    tape = encode(cases)
    rows = run([out/"release"], tape)
    assert rows == run([out/"sanitized"], tape)
    (out/(name+".tsv")).write_text(rows)
    return [list(map(int, line.split())) for line in rows.splitlines()]

unlimited = (1 << 64) - 1
cases = []
for n in range(5):
    shapes = range(4**n) if n <= 2 else (0, 1, 3, 12, 48, 51, 108, 147, 195, 255)
    for shape, start, count in product(shapes, range(n+2), range(n+2)):
        cases.extend((0,shape,n,start,count,0,limit) for limit in (0,1,3,unlimited))
        cases.extend((1,shape,n,start,count,gap,unlimited) for gap in range(4))
cases.extend((mode,147,4,start,count,2,unlimited)
             for mode,start,count in product(range(2),(0,1,unlimited),(1,unlimited)))
stock = run([out/"stock"], encode(cases))
(out/"stock.tsv").write_text(stock)
refs, denials = [], []
valid = empty = 0
for i, (case, oracle, actual) in enumerate(zip(cases, stock.splitlines(), native("native", [(*row,-1) for row in cases]), strict=True)):
    expected = list(map(int, oracle.split()))
    assert actual[1:] == expected, (case, actual, oracle)
    valid += expected[0]
    empty += expected[0] and expected[1] == 0
    if i % 119 == 0 or (case[1:6] == (147,4,0,4,2)):
        dst, image = word_view(expected[2:], 24)
        result = expected[1] if expected[0] else None
        call = Call("word_trace", (dst, *case), result, after=image, fuel=200_000)
        refs.append(((*case, *expected), call))
    if i % 613 == 0 or case in ((1,147,4,0,4,2,unlimited),(0,147,4,0,4,0,3)):
        denials.extend((*case,d) for d in range(actual[0]))
for row, actual in zip(denials, native("denied", denials), strict=True):
    assert actual == [row[-1]+1,0], (row, actual)
count = check_history(issuer, src, out, refs)
reference = f"{count} slice concat/join histories"
summary = dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),
               issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
               rust=rust,checked=checked,cases=len(cases),accepted=valid,refused=len(cases)-valid,
               empty=empty,denials=len(denials),reference=reference)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary)
