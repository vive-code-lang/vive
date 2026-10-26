"""Exercise gated, measured and invalidated owner ranges at the native and reference ABIs."""
import argparse
import ctypes
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MAX = 2**64 - 1


def programs():
    source = (HERE / "walk.vive").read_text()
    unused = "call write_word scratch bad refuse -> access access"
    once = "eq scratch 0 -> change access\nchange:\n  set scratch 1\n  "
    yield "unchanged", source
    yield "measured", source.replace("  set scratch 0", "  owner.len limit cells\n  set scratch 0")
    for name, target in (("cursor", "i"), ("limit", "limit")):
        yield name, source.replace(unused, once + unused.replace("word scratch", "word " + target))
    swap = """private proc replace in cells:owner spare:owner refuse:word ok = err =
  locals tmp:owner
  move cells tmp
  move spare cells
  move tmp spare
  eq refuse 0 -> done failed
done:
  return ok
failed:
  return err
end

"""
    changed = source.replace("private proc update", swap + "private proc update")
    changed = changed.replace("value:word scratch:word", "value:word scratch:word spare:owner")
    changed = changed.replace("  set scratch 0", "  set scratch 0\n  owner.new spare bad else no_spare")
    changed = changed.replace(unused, once + "call replace cells spare refuse -> access access")
    start = changed.index("private proc update")
    changed = changed[:start] + changed[start:].replace("done:\n  return ok\nfailed:\n  return err",
                    "done:\n  drop spare\n  return ok\nfailed:\n  drop spare\nno_spare:\n  return err", 1)
    yield "storage", changed.replace("inspect:\n  set i 0", "inspect:\n  owner.len n cells\n  set i 0")


def expected(name, n, limit, bad):
    cells = list(range(1, n + 1))
    if name == "measured":
        limit = n
    changed, i, ok = False, 0, 1
    if name == "storage" and bad == MAX:
        ok = 0
    while ok and i < limit:
        if not changed:
            if name == "cursor":
                i = bad
            elif name == "limit":
                limit = bad
            elif name == "storage":
                cells = [0] * bad
            changed = True
        if i >= len(cells):
            ok = 0
            break
        cells[i] += 3
        i += 1
    result = ok
    for v in cells:
        result = (result * 33 + v) & MAX
    return result


def main(compiler):
    word = ctypes.c_uint64
    native, raw = 0, 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for name, program in programs():
            source, obj, lib = (tmp / (name + ext) for ext in (".vive", ".c", ".so"))
            source.write_text(program)
            obj.write_bytes(subprocess.check_output([compiler, "export", source, "run", "vive_walk"]))
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-fPIC", "-shared",
                            "-I", CORE / "runtime", obj, "-o", lib], check=True)
            run = ctypes.CDLL(str(lib)).vive_walk
            run.argtypes = [word, word, word, word, ctypes.POINTER(word)]
            run.restype = ctypes.c_bool
            for n in (0, 1, 2, 7, 16):
                for limit, bad, refuse in product(sorted({0, 1, n, n + 1, MAX}), (0, 1, 4, MAX), (0, 1)):
                    args = (n, limit, bad, refuse)
                    value = expected(name, n, limit, bad)
                    out = word(MAX)
                    assert run(*args, ctypes.byref(out)) and out.value == value, (name, args, value, out.value)
                    native += 1
                    if n in (1, 7) and bad in (0, MAX):
                        got = json.loads(subprocess.check_output([compiler, "reference", source, "run", *map(str, args)]))
                        assert got == {"status": "ok", "result": value}, (name, args, value, got)
                        raw += 1
    print(f"{native} native calls and {raw} interpreter calls agree with the independent model")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    main(parser.parse_args().compiler.resolve())
