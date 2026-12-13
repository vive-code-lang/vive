"""Check the generic collections in the reference machine and in generated C."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from textwrap import dedent

from result_fields import check_results

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SOURCE = HERE / "conformance.vive"
EXAMPLE = CORE / "examples/owned-collections.vive"
PROBES = {"forwarded_owner": 587, "identity": 73, "replacement": 4129, "full_collision": 1, "ring": 1034, "cluster": 7006, "set_probe": 577,
          "set_reuse": 148, "small_rows": 2, "map_growth": 7056, "abandon": 83, "example": 42}


def source_proc(name):
    if name in {"set_probe", "set_reuse"}:
        return HERE / "set_probe.vive", name
    return (EXAMPLE, "main") if name == "example" else (SOURCE, name)


def run(*args):
    p = subprocess.run(args, cwd=CORE, capture_output=True, text=True)
    if p.returncode:
        raise AssertionError(f"{args}\n{p.stderr}{p.stdout}")
    return p.stdout


REJECTED = {
    "duplicate_use": ("'item' is not definitely live", """
        proc bad in s:HashSet<Ticket> item:Ticket ok s err s item
          locals added:word
          call set_insert_if_absent<Ticket> s item added else refused
          drop item
          return ok
        refused:
          return err
        end"""),
    "wrong_query": ("expected ref<Ticket>, found ref<Parcel>", """
        proc bad in s:HashSet<Ticket> query:Parcel ok s query err s query
          locals present:word
          call set_contains<Ticket> s query present else failed
          return ok
        failed:
          return err
        end"""),
    "take_overwrites_owner": ("'out' must be vacant", """
        proc bad in s:HashSet<Ticket> q:Ticket out:Ticket ok s q out err s q out
          call set_take<Ticket> s q out else miss
          return ok
        miss:
          return err
        end"""),
    "lost_refused_item": ("'item' must be vacant", """
        proc bad in s:HashSet<Ticket> item:Ticket ok s err s
          locals added:word
          call set_insert_if_absent<Ticket> s item added else refused
          return ok
        refused:
          return err
        end"""),
    "read_missing_key": ("'out' is not definitely live", """
        proc bad in s:HashSet<Ticket> q:Ticket out?:Ticket ok s q out err s q
          call set_take<Ticket> s q out else miss
          return ok
        miss:
          drop out
          return err
        end"""),
    "private_table": ("'HashSet' is private", """
        proc bad in s:HashSet<Ticket> ok - err -
          unpack s
          return ok
        end"""),
    "deque_use_after_push": ("'item' is not definitely live", """
        proc bad in d:Deque<Ticket> item:Ticket ok d err d item
          call deque_push_back<Ticket> d item else refused
          call deque_push_front<Ticket> d item else refused
          return ok
        refused:
          return err
        end"""),
    "deque_while_open": ("'q' is not definitely live", """
        proc bad in q:Deque<Ticket> i:word ok q i err q i
          locals held:DequeEntry<Ticket> item:Ticket n:word
          call deque_open<Ticket> q i held item else miss
          call deque_len<Ticket> q n else miss
          return ok
        miss:
          return err
        end"""),
    "close_map_twice": ("'held' is not definitely live", """
        proc bad in held:MapEntry<word,Ticket> item:Ticket map?:HashMap<word,Ticket> ok map err held item
          call map_close<word,Ticket> held item map else refused
          call map_close<word,Ticket> held item map else refused
          return ok
        refused:
          return err
        end"""),
    "owner_from_nonword": ("expected word, found owner", """
        proc bad in src:owner dst?:owner ok src dst err src
          owner.from dst src else refused
          return ok
        refused:
          return err
        end"""),
    "fault_after_invalid_move": ("'old' is not definitely live", """
        proc bad in old:Ticket new?:Ticket ok new err -
          move old new
          drop old
          fault
        end"""),
}


def check_rejections(vive, tmp):
    prelude = (f'import "{os.path.relpath(SOURCE, tmp)}" (Ticket, Parcel)\n'
               "import std.owned_hash_set (HashSet, set_contains, set_insert_if_absent, set_take)\n"
               "import std.owned_deque (Deque, DequeEntry, deque_push_back, deque_push_front, deque_open, deque_len)\n"
               "import std.owned_map_storage (HashMap, MapEntry, map_close)\n")
    for name, (reason, body) in REJECTED.items():
        src = tmp / f"{name}.vive"
        src.write_text(prelude + dedent(body).strip() + "\n")
        p = subprocess.run([vive, "check", src], cwd=CORE, capture_output=True, text=True)
        if p.returncode != 1 or reason not in p.stderr:
            raise AssertionError(f"{name}: expected {reason!r}, got {p.stdout}{p.stderr}")
    print(f"checker: {len(REJECTED)} invalid collection programs rejected")


def reference(vive, name, expected, denied=-1):
    flags = ["--deny-allocation", str(denied)] if denied >= 0 else []
    if name == "set_probe":
        flags += ["--fuel", "1000000"]
    observed = json.loads(run(vive, "run", *source_proc(name), *flags))
    assert observed == {"status": "ok", "result": expected}, (name, denied, observed)


def check_fault(vive):
    p = subprocess.run([vive, "run", SOURCE, "fault_probe"], cwd=CORE, capture_output=True, text=True)
    assert p.returncode == 1 and not p.stdout, (p.stdout, p.stderr)
    loc = re.search(r"conformance\.vive:(\d+)", p.stderr)
    assert loc and "fault" in p.stderr.lower(), p.stderr
    assert SOURCE.read_text().splitlines()[int(loc.group(1)) - 1].strip() == "fault()", p.stderr
    # Denying the helper's third allocation takes its ordinary error edge,
    # which the caller handles. Executing fault must never return that sentinel.
    reference(vive, "fault_probe", 999, denied=2)


def check_native(vive, native, tmp, sanitize):
    hooks = tmp / "allocators.h"
    hooks.write_text("#include <stddef.h>\nvoid *cc_malloc(size_t);\nvoid *cc_calloc(size_t, size_t);\n"
                     "void *cc_realloc(void *, size_t);\nvoid cc_free(void *);\n"
                     "#define VV_MALLOC cc_malloc\n#define VV_CALLOC cc_calloc\n"
                     "#define VV_REALLOC cc_realloc\n#define VV_FREE cc_free\n")
    cc = os.environ.get("CC", "clang")
    flags = ["-std=c11", "-O2", "-I", CORE / "runtime"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
    check_results(native, cc, flags, tmp, run)
    units = []
    for name in [*PROBES, "fault_probe"]:
        unit = tmp / f"{name}.c"
        unit.write_text(run(native, "export", *source_proc(name), "vive_cc_" + name))
        units.append(unit)
    binary = tmp / "collections"
    run(cc, *flags, "-include", hooks, *units, HERE / "conformance_driver.c", "-o", binary)
    faults = []
    for row in run(binary).splitlines():
        name, value, denied = row.split()
        if int(denied) >= 0:
            faults.append((name, int(denied)))
            reference(vive, name, int(value), int(denied))
        else:
            assert int(value) == PROBES[name], row
    required = {"small_rows", "ring", "map_growth", "set_probe"}
    observed = {name for name, _ in faults}
    assert len(set(faults)) == len(faults) and required <= observed <= required | {"cluster"}, faults
    denials = ", ".join(f"{name}@{attempt}" for name, attempt in faults)
    print("native/reference: original allocation addresses, full hash collision, wrapped ring, table growth, "
          f"entry tickets and nested fault cleanup agree; denied every observed growth allocation: {denials}")
    for fixture in ("slots_runtime", "slot_intervals"):
        runtime = tmp / fixture
        run(cc, *flags, HERE / (fixture + ".c"), "-o", runtime)
        run(runtime)
    print("runtime: sparse layout, relocation and ownership checks passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    vive, native = (args.bin_dir.resolve() / exe for exe in ("vive", "nativeC"))
    run(vive, "check", SOURCE)
    for name, expected in PROBES.items():
        reference(vive, name, expected)
    check_fault(vive)
    print("reference: ordinary refusal returns to its handler; fault reports its source and bypasses it")
    with tempfile.TemporaryDirectory(prefix="vive-owned-collections-") as temp:
        tmp = Path(temp).resolve()
        check_rejections(vive, tmp)
        check_native(vive, native, tmp, args.sanitize)


if __name__ == "__main__":
    main()
