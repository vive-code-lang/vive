"""Compare checked resource programs with their native scalar exports."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
LIBRARY = CORE / "examples/resource/transaction.vive"
MAX = 2**64 - 1


def check_refusals(temp):
    header = f'import "{os.path.relpath(LIBRARY, temp)}" (Pending, Receipt)\n'
    reflexive = temp / "same.vive"
    reflexive.write_text(header + """proc same in p:Pending key:word ok p key err p key
  value.eq key key -> yes impossible
yes: return ok
impossible: fault
end
""")
    subprocess.run([BIN / "vive", "check", reflexive], capture_output=True, check=True)
    reflexive.write_text(header + """proc same in p:Pending key?:word ok p err p
  value.eq key key -> yes impossible
yes: return ok
impossible: fault
end
""")
    vacant = subprocess.run([BIN / "vive", "check", reflexive], capture_output=True, text=True)
    assert vacant.returncode == 1 and "not definitely live" in vacant.stderr, vacant.stderr
    cases = [
        "proc lose in p:Pending ok - err -\n  drop p\n  return ok\nend",
        """record Envelope<T> value:T
proc erase<T> in x:T ok - err -
  drop x
  return ok
end
proc relay<T> in x:T ok - err -
  call erase<T> x -> done done
done: return ok
end
proc lose in x:Envelope<Pending> ok - err -
  call relay<Envelope<Pending>> x -> done done
done: return ok
end""",
        """proc crash in - ok - err -
  fault
end
proc propagate in - ok - err -
  call crash -> done done
done: return ok
end
proc lose in x:Pending ok x err x
  call propagate -> done done
done: return ok
end""",
    ]
    for i, case in enumerate(cases):
        path = temp / f"reject{i}.vive"
        path.write_text(header + case + "\n")
        p = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
        assert p.returncode == 1 and "no implicit disposer" in p.stderr, (path, p.stdout, p.stderr)

    forge = temp / "forge.vive"
    forge.write_text(header + """proc forge in id:word req:word receipt?:Receipt ok receipt err id req
  pack receipt id req
  return ok
end
""")
    p = subprocess.run([BIN / "vive", "check", forge], capture_output=True, text=True)
    assert p.returncode == 1 and "record 'Receipt' is private to its module" in p.stderr, p.stderr


def check_native(temp, source, proc, cases):
    generated = temp / f"{proc}.c"
    generated.write_bytes(subprocess.check_output([BIN / "nativeC", "export", source, proc, "vive_entry"]))
    library = temp / f"{proc}.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-flto", "-fPIC", "-shared",
                    "-I", CORE / "runtime", generated, "-o", library], check=True)
    call = ctypes.CDLL(str(library)).vive_entry
    word = ctypes.c_uint64
    call.argtypes = [word] * len(cases[0][0]) + [ctypes.POINTER(word)]
    call.restype = ctypes.c_bool
    for args, expected in cases:
        result = subprocess.check_output([BIN / "nativeC", "reference", source, proc, *map(str, args)])
        ok = expected is not None
        assert json.loads(result) == {"status": "ok" if ok else "err", "result": expected}, args
        out = word(MAX)
        assert call(*args, ctypes.byref(out)) == ok and out.value == (expected if ok else MAX), args
    return len(cases)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        check_refusals(temp)
        total = check_native(temp, LIBRARY.with_name("client.vive"), "query", [
            ((17, 9, 17, 9, 1), 1), ((17, 9, 18, 9, 1), 2), ((17, 9, 17, 10, 1), 2),
            ((17, 9, 17, 9, 0), 2), ((MAX, MAX, MAX, MAX, 1), 1)])
        total += check_native(temp, LIBRARY.with_name("client.vive"), "projected", [
            ((17, 9, 1, 0), 9), ((17, 73, 0, 1), 73), ((17, 73, 0, 0), None),
            ((MAX, 0, 0, 1), 0), ((0, MAX, 1, 1), MAX)])
        # Denying acquisition fails. Retrying the response never acquires a second time.
        command = [BIN / "nativeC", "reference", LIBRARY.with_name("client.vive"),
                   "projected", "17", "73", "0", "1", "--deny-allocation"]
        for attempt, expected in [("0", None), ("1", 73)]:
            result = json.loads(subprocess.check_output([*command, attempt]))
            assert result == {"status": "err" if expected is None else "ok", "result": expected}
        for store in ("vector_case", "slots_case"):
            total += check_native(temp, HERE / "containers.vive", store,
                                  [((marker,), marker) for marker in (0, 73, MAX)])
        print(f"Unsafe disposal and receipt forgery rejected. {total} reference/native outcomes matched.")
