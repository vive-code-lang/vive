"""Check owned generic vector programs through the public Core tools."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
from textwrap import dedent

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
FIXTURE = HERE / "ownership.vive"
PROBES = {"entry": 14, "pair": 78, "pair_drop": 1, "empty": 23, "mixed": 92}


def run(*args):
    result = subprocess.run(args, cwd=CORE, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f"{args}\n{result.stderr}{result.stdout}")
    return result.stdout


REJECTED = {
    "inline_recursive_layout": ("cyclic record layout through Invalid.child -> Invalid", """
        record Inline<T> item:T
        record Invalid child:Inline<Invalid>
        proc bad in - ok - err -
          return ok
        end"""),
    "mutual_inline_layout": ("cyclic record layout through Right.payload -> Left.next -> Right", """
        record Wrapper item:Right
        record Left next:Right
        record Right payload:Left
        proc bad in - ok - err -
          return ok
        end"""),
    "expanding_indirection": ("First.T grows through Second.T in field 'First.peers'", """
        record First<T> peers:slots<Second<buffer<T>>>
        record Second<T> peers:slots<First<T>>
        proc bad in - ok - err -
          return ok
        end"""),
    "recursive_resource_drop": ("has no implicit disposer", """
        resource Lease id:word
        record Node<T> children:slots<Node<T>> item:T
        proc bad in tree:Node<Lease> ok - err -
          drop tree
          return ok
        end"""),
    "unknown_alias_argument": ("unknown record 'MisspelledRecord'", """
        type SelectWord<T> = word
        proc bad in x:SelectWord<MisspelledRecord> ok x err x
          return ok
        end"""),
    "duplicate_field": ("duplicate slot in record transfer: 'source'", """
        proc bad in source:owner out?:Pair ok out err -
          pack out source source
          return ok
        end"""),
    "push_twice": ("'item' is not definitely live", """
        proc bad in vec:buffer<Entry> item:Entry ok vec err vec item
          call vector_push<Entry> vec item else refused
          call vector_push<Entry> vec item else refused
          return ok
        refused:
          return err
        end"""),
    "drop_moved": ("'item' is not definitely live", """
        proc bad in item:Pair dest?:Pair ok dest err -
          move item dest
          drop item
          return ok
        end"""),
    "double_drop": ("'item' is not definitely live", """
        proc bad in item:Pair ok - err -
          drop item
          drop item
          return ok
        end"""),
    "same_layout_different_type": ("expected Entry, found Lookalike", """
        proc bad in vec:buffer<Entry> item:Lookalike ok vec err vec item
          call vector_push<Entry> vec item else refused
          return ok
        refused:
          return err
        end"""),
    "wrong_vector": ("expected buffer<Lookalike>, found buffer<Entry>", """
        proc bad in vec:buffer<Entry> item:Lookalike ok vec err vec item
          call vector_push<Lookalike> vec item else refused
          return ok
        refused:
          return err
        end"""),
    "leak_failed_push": ("'item' must be vacant", """
        proc bad in vec:buffer<Entry> item:Entry ok vec err vec
          call vector_push<Entry> vec item else refused
          return ok
        refused:
          return err
        end"""),
    "overwrite_on_pop": ("'item' must be vacant", """
        proc bad in vec:buffer<Pair> item:Pair ok vec item err vec item
          call vector_pop<Pair> vec item else empty
          return ok
        empty:
          return err
        end"""),
    "leak_local": ("'child' must be vacant", """
        proc bad in - ok - err -
          locals child:owner
          owner.new child 1 else refused
          return ok
        refused:
          return err
        end"""),
    "assume_generic_word": ("expected word, found T", """
        proc bad<T> in item:T ok item err item
          locals w:word
          set w item
          return ok
        end"""),
}


def check_rejections(vive, temp):
    library = os.path.relpath(CORE / "std/owned_vector.vive", temp)
    header = (f"import {library}\n"
              "record Entry tag:word payload:owner\n"
              "record Lookalike tag:word payload:owner\n"
              "record Pair left:owner right:owner\n")
    for name, (reason, body) in REJECTED.items():
        path = temp / (name + ".vive")
        path.write_text(header + dedent(body).strip() + "\n")
        p = subprocess.run([vive, "check", path], cwd=CORE, text=True, capture_output=True)
        if p.returncode != 1 or reason not in p.stderr:
            raise AssertionError(f"{name}: expected rejection for {reason!r}; got {p.stdout}{p.stderr}")
    print(f"checker: rejected {len(REJECTED)} invalid programs for their ownership or type errors")


def check_native(backend, temp, sanitize):
    cc = os.environ.get("CC", "clang")
    hooks = temp / "allocators.h"
    hooks.write_text("#include <stddef.h>\nvoid *audit_calloc(size_t, size_t);\n"
                     "void *audit_realloc(void *, size_t);\nvoid audit_free(void *);\n"
                     "#define VV_CALLOC audit_calloc\n#define VV_REALLOC audit_realloc\n"
                     "#define VV_FREE audit_free\n")
    flags = ["-std=c11", "-O2"]
    if sanitize:
        flags.extend(["-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    units = []
    for name in PROBES:
        unit = temp / (name + ".c")
        unit.write_text(run(backend, "export", FIXTURE, "probe_" + name, "vive_" + name))
        units.append(unit)
    binary = temp / "owned"
    run(cc, *flags, "-I", CORE / "runtime", "-include", hooks, *units,
        HERE / "ownership_driver.c", "-o", binary)
    print(run(binary).strip())
    runtime = temp / "runtime-check"
    run(cc, *flags, "-I", CORE / "runtime", HERE / "runtime_check.c", "-o", runtime)
    run(runtime)
    print("runtime: zero-size allocation, overflow, refused growth and relocation passed")
    units = []
    for name in ("detach", "wrapped", "dispose_depth", "drain_depth", "dispose_forest"):
        unit = temp / (name + ".c")
        unit.write_text(run(backend, "export", HERE / "recursive.vive", name, "vive_" + name))
        units.append(unit)
    binary = temp / "recursive"
    run(cc, *flags, "-pthread", "-I", CORE / "runtime", *units, HERE / "recursive_driver.c", "-o", binary)
    run(binary)
    print("native: recursive transfers, nested stores and deep automatic/explicit disposal passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true", help="run AddressSanitizer and UBSan")
    args = parser.parse_args()
    vive, native = (args.bin_dir.resolve() / n for n in ("vive", "nativeC"))
    run(vive, "check", FIXTURE)
    for name, expected in PROBES.items():
        value = json.loads(run(vive, "run", FIXTURE, "probe_" + name))
        assert value == {"status": "ok", "result": expected}, (name, value)
    refused = json.loads(run(vive, "run", FIXTURE, "probe_entry", "--deny-allocation", "3"))
    assert refused == {"status": "ok", "result": 1020}, refused
    print("reference: record transfers, refused growth, empty pop and mixed specializations passed")
    with tempfile.TemporaryDirectory(prefix="vive-owned-check-") as tmp:
        temp = Path(tmp).resolve()
        check_rejections(vive, temp)
        check_native(native, temp, args.sanitize)


if __name__ == "__main__":
    main()
