"""Run a live fork with a dead FIFO call, and exercise both BufferExport admission paths."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, compile_native, run, verify


def check_callable(native, cc, work):
    def worker(name, argument, value):
        return f"""pub proc {name} in {argument}result?:word ok = result err =
  set result 7
  eq {value} 7 -> done peer
peer:
  channel.peer-closed -> done open
open:
  set result 11
done:
  return ok
end
"""

    source = work / "gate.vive"
    source.write_text("import std.channel\n" + worker("main", "", "result") + worker("query", "x:word ", "x"))
    exe = work / "callable"
    compile_native(native, cc, source, exe, observe=False)
    assert run([exe]).strip() == "7"
    assert json.loads(run([native, "reference", source])) == {"status": "ok", "result": 7}

    for call in (["reference", source, "query", "6"], ["export", source, "query", "vive_query"]):
        rejected = subprocess.run([native, *call], capture_output=True, text=True)
        assert rejected.returncode and "cannot supply protocol grants" in rejected.stderr, rejected


def main():
    run(["lake", "build", "nativeC"])
    native = CORE / ".lake/build/bin/nativeC"
    cc = os.environ.get("CC", "clang")
    with tempfile.TemporaryDirectory(prefix="vive-reach-") as tmp:
        work = Path(tmp)
        check_callable(native, cc, work)
        shim = (CORE / "bench/native/pthread-create-failure.c", "-Wl,--wrap=pthread_create")
        fork = HERE / "fork.vive"
        exe = work / "starved"
        compile_native(native, cc, fork, exe, *shim)
        result = subprocess.run([exe], capture_output=True, text=True, timeout=10)
        assert (result.returncode, result.stderr) == (0, "pthread_create: EAGAIN\n"), result
        reference = json.loads(run([native, "reference", fork]))
        verify(Case(fork, (), "ok", {0: 10, 1: 22}, {}), json.loads(result.stdout), reference)

        leaf = HERE / "export.vive"
        (work / "leaf.c").write_text(run([native, "export", leaf, "constant", "vive_leaf"]))
        (work / "saved.c").write_text(run([native, "export", leaf, "saved", "vive_saved"]))
        (work / "driver.c").write_text(
            '#include "runtime.h"\n'
            'bool vive_leaf(const uint64_t *, size_t, uint64_t *);\n'
            'bool vive_saved(const uint64_t *, size_t, uint64_t *);\n'
            'int main(void) { uint64_t x=395, y=0; return !vive_leaf(&x,1,&y) || y!=395'
            ' || vive_leaf(NULL,0,&y) || y!=395 || !vive_saved(NULL,0,&y) || y!=73; }\n')
        run([cc, "-std=c11", "-O3", "-pthread", f"-I{CORE / 'runtime'}", work / "driver.c",
             work / "leaf.c", work / "saved.c", CORE / "runtime/runtime.c", "-o", work / "check"])
        run([work / "check"])
        for procedure in ("runtime", "shared_restore"):
            rejected = subprocess.run([native, "export", leaf, procedure, "vive_leaf"],
                                      capture_output=True, text=True)
            assert rejected.returncode and "library operations (channel)" in rejected.stderr, rejected
        print("EAGAIN fallback matched Core; export preserved load failure and refused a live channel path.")


if __name__ == "__main__":
    main()
