"""Check partial writes and caller-visible words across normal and refused operations."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MAX = 2**64 - 1

RESET = """private proc reset in value:word replacement:word ok = err =
  locals odd:word
  set value replacement
  and odd replacement 1
  eq odd 0 -> done failed
done:
  return ok
failed:
  return err
end

"""

TABLE = """private table weave_lookup u8
  0 3 1 5
end

"""

FRAME = """  move middle carried
  set middle 7
  set remainder 5
  divmod middle remainder carried poison -> lookup lookup
lookup:
  call weave_lookup middle -> combine combine
combine:
  add middle middle remainder
  drop carried
"""


def model(change, n, capacity, first, middle, stop, poison):
    if change == "frame":
        quotient, remainder = divmod(middle, poison) if poison else (7, 5)
        table = (0, 3, 1, 5)
        middle = ((table[quotient] if quotient < len(table) else quotient) + remainder) & MAX
    left, right, out = first, middle, first
    dst = [0] * capacity
    result = 0
    while left < middle or right < stop:
        take_left = left < middle and (right >= stop or (left ^ right) & 1 == 0)
        index = left if take_left else right
        if index >= n:
            break
        if take_left and change == "out":
            out = poison
        if take_left and change == "middle":
            middle = poison
        if out >= capacity:
            break
        dst[out] = index + 17
        out += 1
        left += take_left
        right += not take_left
    else:
        result = 1
    result = (result * 33 + middle) & MAX
    for word in dst:
        result = (result * 33 + word) & MAX
    return result


def cases():
    rng = random.Random(61461)
    for n in (0, 1, 2, 3, 7, 17):
        for cap in sorted({0, 1, n // 2, n, n + 1}):
            for first, mid, stop in ((0, n // 2, n), (0, n, n + 1), (1, n // 2, n),
                                     (0, n + 1, n), (n, 0, n), (MAX, 1, MAX), (0, MAX, MAX)):
                for poison in (0, 1, MAX):
                    yield n, cap, first, mid, stop, poison
    for _ in range(800):
        yield (*[rng.randrange(20) for _ in range(5)], rng.choice((0, 1, 9, MAX)))


def check(compiler):
    base = (HERE / "interleave.vive").read_text()
    native = raw = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for change in (None, "out", "middle", "frame"):
            text = base
            if change == "frame":
                text = text.replace("private proc weave", TABLE + "private proc weave")
                text = text.replace("choice:word", "choice:word carried:word remainder:word")
                text = text.replace("  set right middle", FRAME + "  set right middle")
            elif change:
                text = text.replace("private proc weave", RESET + "private proc weave")
                text = text.replace("put_left:", f"  call reset {change} poison -> put_left put_left\nput_left:")
            stem = change or "weave"
            source, unit, lib = (root / (stem + ext) for ext in (".vive", ".c", ".so"))
            source.write_text(text)
            unit.write_bytes(subprocess.check_output([compiler, "export", source, "run", "vive_weave"]))
            subprocess.run([os.environ.get("CC", "cc"), "-O3", "-shared", "-fPIC", "-I", CORE / "runtime", unit, "-o", lib],
                           check=True)
            word = ctypes.c_uint64
            run = ctypes.CDLL(str(lib)).vive_weave
            run.argtypes = [word] * 6 + [ctypes.POINTER(word)]
            run.restype = ctypes.c_bool
            for i, args in enumerate(cases()):
                result = word(MAX)
                want = model(change, *args)
                assert run(*args, ctypes.byref(result)) and result.value == want, (change, args, result.value, want)
                native += 1
                if i % 19 == 0:
                    actual = json.loads(subprocess.check_output([compiler, "reference", source, "run", *map(str, args)]))
                    assert actual == {"status": "ok", "result": want}, (change, args, actual, want)
                    raw += 1
    print(f"{native} native calls and {raw} interpreter calls match the partial-write model")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    check(p.parse_args().compiler.resolve())
