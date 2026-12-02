"""Compare checked source-level table construction with native allocation and release traces."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "fresh-suffix.vive"
TRACE = HERE.parent / "owned-vector/owner_trace.h"
MASK = (1 << 64) - 1
SENTINEL = 0xdecafbad87654321


def cases():
    yield "empty", [], 0, 0, 0, []
    for a, b in ((0, 0), (1, 7), (7, 1), (17, 17), (MASK, 0), (MASK, MASK)):
        result = ((a * 257 + b) * 3) & MASK
        for denied in (-1, 0, 1, 2):
            owners = min(denied, 2) if denied >= 0 else 2
            events = [(i, 8, [a, b][i]) for i in range(owners)]
            observed = (result + (2 if denied == 2 else 1)) & MASK if owners == 2 else None
            yield "owners", [a, b], denied, observed, owners + 1, events
        for denied in (-1, 0):
            yield "resource_pair", [a, b], denied, (result + (2 if denied == 0 else 1)) & MASK, 1, []
            yield "singleton", [a], denied, a if denied < 0 else None, 1, []
            scattered = (a * 257 + b) & MASK if denied < 0 else None
            yield "scatter", [a, b, a % 7], denied, scattered, 1, []
            yield "occupied", [a, b], denied, scattered, 1, []
            total = (((a * 257 + b) * 257 + 1) * 257 + MASK) & MASK
            yield "four", [a, b, 1, MASK], denied, total if denied < 0 else None, 1, []


def admission(work):
    header = "resource Ticket n:word\nresource Other n:word\n"
    # Each refusal below leaves a different ownership state from the claimed
    # constructor result. A stale or overly broad vacancy proof admits it.
    header += """proc occupy in cells:slots<word> item:word ok cells err cells item
  slots.put cells 0 item ?
  return ok
end
"""
    prefix = """proc bad in a:word b:word i:word cells?:slots<word> ok a i cells err a b i
  slots.init cells 2 ?
"""

    def check(name, source, reason=None):
        path = work / (name + ".vive")
        path.write_text(header + source)
        run = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
        if reason is None:
            assert run.returncode == 0, (name, run.stderr)
        else:
            assert run.returncode == 1 and reason in run.stderr, (name, reason, run.stderr)

    for name, body in [
        ("duplicate-index", "slots.put cells 0 a ?\n  set a 9\n  slots.put cells 0 b ?"),
        ("past-end", "slots.put cells 2 b ?"),
        ("dynamic-index", "slots.put cells i b ?"),
        ("earlier-hole", "slots.put cells 1 a ?\n  set a 9\n  slots.put cells 0 b ?"),
        ("backedge", "again: slots.put cells 0 b ?\n  set b a\n  eq i 0 -> done again\ndone: drop b"),
        ("join", "eq i 0 -> test fill\nfill: slots.put cells 0 a ?\n  set a 9\n  jump test\ntest: slots.put cells 0 b ?"),
        ("join-reversed", "eq i 0 -> fill test\nfill: slots.put cells 0 a ?\n  set a 9\n  jump test\ntest: slots.put cells 0 b ?"),
    ]:
        check(name, prefix + "  " + body + "\n  return ok\nend\n", "must be vacant")
    check("call", prefix + """  call occupy cells a else called_err
  set a 9
  slots.put cells 0 b ?
  return ok
called_err:
  drop cells
  return err
end
""", "must be vacant")
    check("move", """proc bad in existing:slots<word> a:word cells?:slots<word> ok existing cells err existing a
  locals saved:slots<word>
  slots.init cells 2 ?
  move cells saved
  move existing cells
  move saved existing
  slots.put cells 0 a ?
  return ok
end
""", "must be vacant")
    # A call on another place preserves vacancy, even if its window preflight refuses.
    check("window-refusal", """private proc view in bytes:bytes ok = err =
  return ok
end
proc fill in src:bytes a:Ticket cells?:slots<Ticket> ok src cells err src a
  slots.init cells 1 ?
  call view src[0,4] -> put put
put:
  slots.put cells 0 a ?
  return ok
end
""")
    check("nominal", """proc bad in a:Other cells?:slots<Ticket> ok cells err a
  slots.init cells 1 ?
  slots.put cells 0 a ?
  return ok
end
""", "expected Ticket")
    check("loan", """proc bad in a:Ticket cells?:slots<Ticket> ok cells err a
  locals v:ref<Ticket>
  slots.init cells 1 ?
  ref.local v a
  slots.put cells 0 a ?
  drop v
  return ok
end
""", "has a live read span or reference")
    check("disposal", """proc bad in a:Ticket cells?:slots<Ticket> ok - err a
  slots.init cells 1 ?
  slots.put cells 0 a ?
  drop cells
  return ok
end
""", "no implicit disposer")



def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        admission(work)
        expected = list(cases())
        subprocess.run([BIN / "vive", "check", SOURCE], check=True)
        for name, args, denied, result, _, _ in expected:
            flags = [] if denied < 0 else ["--deny-allocation", str(denied)]
            raw = subprocess.check_output([BIN / "nativeC", "reference", SOURCE, name, *map(str, args), *flags])
            assert json.loads(raw) == {"status": "err" if result is None else "ok", "result": result}
        profiles = [("gcc", ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-no-pie"]),
                    ("clang", ["-O3", "-flto", "-fuse-ld=gold"])]
        for name, arity in (("empty", 0), ("singleton", 1), ("four", 4), ("scatter", 3), ("occupied", 2), ("owners", 2), ("resource_pair", 2)):
            code = subprocess.check_output([BIN / "nativeC", "export", SOURCE, name, "vive_probe"]).decode()
            args = [f"strtoull(argv[{i+2}], NULL, 10)" for i in range(arity)]
            driver = work / (name + ".c")
            driver.write_text(f'#include "{TRACE}"\n' + code +
                              f'\nint main(int argc, char **argv) {{\n  uint64_t out = UINT64_C({SENTINEL});\n'
                              f'  trace_begin(atoi(argv[1]));\n  bool ok = vive_probe({", ".join([*args, "&out"])});\n'
                              '  trace_print(ok, out);\n}\n')
            for cc, flags in profiles:
                exe = work / f"{cc}-{name}"
                subprocess.run([cc, "-std=c11", *flags, "-I", CORE / "runtime", driver, "-o", exe], check=True)
                for entry, inputs, deny, output, attempts, events in expected:
                    if entry != name:
                        continue
                    run = subprocess.check_output([exe, str(deny), *map(str, inputs)], text=True,
                                                  env={**os.environ, "ASAN_OPTIONS": "detect_leaks=1"})
                    fields = run.split()
                    assert list(map(int, fields[:3])) == [output is not None, SENTINEL if output is None else output, attempts], (entry, inputs, deny, run)
                    assert [tuple(map(int, s.split(","))) for s in fields[3:]] == events, (entry, inputs, deny, run)
        print(f"{len(expected)} reference cases, {len(expected) * len(profiles)} native allocation traces")


if __name__ == "__main__":
    main()
