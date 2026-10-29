"""Compare native interior entries and live words with the original shift operations."""
import ctypes as C
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
WORD = (1 << 64) - 1


def fixture(width, first, second):
    return f"""import storage
proc exercise in x:word n:word mode:word a?:word count?:word b?:word merged?:word result?:word ok = a count b merged result err =
  eq mode 0 else alternate
  {first} a x n
complement:
  sub count {width} n
  {second} b x count
  or merged b a
  and result {2**width-1} merged
  return ok
alternate:
  set a x
  jump complement
end

proc known in x:word far:word mode:word a?:word count?:word b?:word merged?:word result?:word ok = a count b merged result err =
  locals source:word
  and source x {2**width-1}
  or source source {2**width}
  eq far 0 else wide
  call exercise source 7 mode a count b merged result ?
  return ok
wide:
  call exercise source {width+3} mode a count b merged result ?
  return ok
end

proc ranged in x:word n:word far:word mode:word a?:word count?:word b?:word merged?:word result?:word ok = a count b merged result err =
  locals source:word amount:word
  eq far 0 else outside
  and source x {2**width-1}
  and amount n {width-1}
  call exercise source amount mode a count b merged result ?
  return ok
outside:
  and amount n {width//2-1}
  add amount amount {width+1}
  call exercise x amount mode a count b merged result ?
  return ok
end

proc reused in x:word n:word result?:word ok = result err =
  locals a:word b:word
  {first} a x n
  sub a {width} n
  {second} b x a
  or a b a
  and result a {2**width-1}
  return ok
end
"""


def shift(x, n, op):
    return (x << (n & 63)) & WORD if op == "shl" else x >> (n & 63)


def check(work, width, first, second):
    source = work / "input.vive"
    source.write_text(fixture(width, first, second))
    units = []
    for name in ("exercise", "known", "ranged", "reused"):
        unit = work / (name + ".c")
        with unit.open("w") as output:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", source, name, "vive_" + name],
                           cwd=CORE, stdout=output, check=True)
        units.append(unit)
    library = work / f"{first}-{width}.so"
    subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", "-shared", "-fPIC",
                    "-I", CORE / "runtime", *units, "-o", library], check=True)
    native = C.CDLL(str(library))
    word = C.c_uint64
    native.vive_exercise.argtypes = [word] * 3 + [C.POINTER(word)] * 5
    native.vive_known.argtypes = native.vive_exercise.argtypes
    native.vive_ranged.argtypes = [word] * 4 + [C.POINTER(word)] * 5
    native.vive_ranged.restype = C.c_bool
    native.vive_reused.argtypes = [word, word, C.POINTER(word)]
    native.vive_known.restype = native.vive_exercise.restype = native.vive_reused.restype = C.c_bool
    def observe(fn, args, x, n):
        count = (width - n) & WORD
        b = shift(x, count, second)
        for alternate in (0, 1):
            a = x if alternate else shift(x, n, first)
            outputs = [word() for _ in range(5)]
            assert fn(*args, alternate, *(C.byref(v) for v in outputs))
            assert [v.value for v in outputs] == [a, count, b, a | b, (a | b) & (2**width-1)]

    for x in (0, WORD, 1 << 63, 1 << width, 0xFEDCBA9876543210):
        for far, n in enumerate((7, width+3)):
            source = (x & (2**width-1)) | (1 << width)
            observe(native.vive_known, (x, far), source, n)
        for n in (*range(65), WORD-1, WORD):
            count = (width - n) & WORD
            b = shift(x, count, second)
            observe(native.vive_exercise, (x, n), x, n)
            observe(native.vive_ranged, (x, n, 0), x & (2**width-1), n & (width-1))
            observe(native.vive_ranged, (x, n, 1), x, width+1+(n & (width//2-1)))
            out = word()
            assert native.vive_reused(x, n, C.byref(out)) and out.value == (count | b) & (2**width-1)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        for width in (8, 16, 32):
            for first, second in (("shr", "shl"), ("shl", "shr")):
                check(Path(tmp), width, first, second)
